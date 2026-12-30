From Candidate Require Import ProofBatch0024 ProofBatch0012 ProofBatch0001 ProofBatch0007 ProofBatch0008 ProofBatch0000 ProofBatch0004 ProofBatch0002 ProofBatch0003 ProofBatch0006 ProofBatch0010 ProofBatch0014 ProofBatch0005 ProofBatch0041 ProofBatch0039 ProofBatch0044 ProofBatch0028 ProofBatch0030 ProofBatch0048 ProofBatch0154 ProofBatch0170 ProofBatch0073 ProofBatch0042 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0026 ProofBatch0043 ProofBatch0019 ProofBatch0029 ProofBatch0119 ProofBatch0120 ProofBatch0155 ProofBatch0059 ProofBatch0034 ProofBatch0159 ProofBatch0015 ProofBatch0017 ProofBatch0018 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0020 ProofBatch0021 ProofBatch0156 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0150 ProofBatch0160 ProofBatch0161 ProofBatch0162 ProofBatch0068 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0076 ProofBatch0040 ProofBatch0025 ProofBatch0070 ProofBatch0047 ProofBatch0163 ProofBatch0064 ProofBatch0093 ProofBatch0051 ProofBatch0037 ProofBatch0046 ProofBatch0054 ProofBatch0055 ProofBatch0036 ProofBatch0067 ProofBatch0071 ProofBatch0082 ProofBatch0074 ProofBatch0087 ProofBatch0148 ProofBatch0151 ProofBatch0057 ProofBatch0056 ProofBatch0128 ProofBatch0078 ProofBatch0075 ProofBatch0053 ProofBatch0157 ProofBatch0090 ProofBatch0060 ProofBatch0137 ProofBatch0098 ProofBatch0147 ProofBatch0166 ProofBatch0069 ProofBatch0049 ProofBatch0061 ProofBatch0077 ProofBatch0085 ProofBatch0125 ProofBatch0095 ProofBatch0126 ProofBatch0091 ProofBatch0062 ProofBatch0158 ProofBatch0129 ProofBatch0139 ProofBatch0031 ProofBatch0033 ProofBatch0058 ProofBatch0080 ProofBatch0066 ProofBatch0072 ProofBatch0079 ProofBatch0081 ProofBatch0164 ProofBatch0106 ProofBatch0146 ProofBatch0132 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0134 ProofBatch0089 ProofBatch0105 ProofBatch0112.
From Stdlib Require Arith Lia List Classical FunctionalExtensionality ZArith.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters SourceAllocation.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Stdlib.Sorting Require Permutation.
Module QdnY.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Lemma Ylha {A}(l r:list A):NoDup l ->NoDup r ->
(forall x,In x l ->~In x r) ->NoDup(l++r).
Proof.
intros D E;induction D as[|a l F D IH];intro Apart;[exact E|].
constructor.
- rewrite in_app_iff;intros[Bad|Bad];[contradiction|exact(Apart a(or_introl eq_refl)Bad)].
- apply IH;intros x H;apply Apart;right;exact H.
Qed.
Lemma two_cells {A} (cells:list A) (x:nat->A) (child:A->A)a c:length cells<2*(c+1) ->
(forall i,i<=c ->In(x(a+i))cells/\ In(child(x(a+i)))cells) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) ->
(forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply Ylha;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(I:incl(nodes++map child nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(Live i Hi)). }
pose proof(NoDup_incl_length E I)as L;unfold nodes in L;rewrite length_app,!length_map,length_seq in L;lia.
Qed.
End QdnY.
Module QdnZ.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdnY.
Lemma three_cells {A} (cells:list A) (x:nat->A) (mid child:A->A)a c:length cells<3*(c+1) ->
(forall i,i<=c ->In(x(a+i))cells/\ In(mid(x(a+i)))cells/\ In(child(x(a+i)))cells) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>mid(x(a+j))) ->
(forall y z,mid y=mid z ->y=z) ->
(forall y,mid(mid y)=child y) ->
(forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Gap Mono Twice Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply Ylha;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(T:NoDup((nodes++map child nodes)++map mid nodes)).
{ apply Ylha;[exact E|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Mono u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ B)as(j&Hj& ->).
apply in_app_iff in G as[G|G].
- destruct(R _ G)as(i&Hi&Eq);exact(Gap i j Hi Hj(eq_sym Eq)).
- apply in_map_iff in G as(z&Eq&G);destruct(R _ G)as(i&Hi& ->).
rewrite<-Twice in Eq;apply Mono in Eq;exact(Gap j i Hj Hi(eq_sym Eq)). }
assert(I:incl((nodes++map child nodes)++map mid nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H];[apply in_app_iff in H as[H|H]|].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(proj2(Live i Hi))).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj1(proj2(Live i Hi))). }
pose proof(NoDup_incl_length T I)as L;unfold nodes in L;rewrite !length_app,!length_map,length_seq in L;lia.
Qed.
End QdnZ.
Module Qdna.
Import Arith Lia List Stdlib.Logic.Classical.
Import QdnY.
Section Pack.
Context {A:Type} (step:A->A) (cells:list A) (xs:list A).
Hypothesis mono:forall x y,step x=step y ->x=y.
Fixpoint lanes(n:nat):list A:=match n with|0=>nil|S m=>xs++map step(lanes m)end.
Lemma Ylhb n z:In z(lanes n) ->exists j x,j<n/\ In x xs/\ z=Nat.iter j step x.
Proof.
revert z;induction n as[|n IH];intros z H;[contradiction|].
cbn[lanes]in H;apply in_app_iff in H as[H|H].
- exists 0,z;split;[lia|auto].
- apply in_map_iff in H as(w& <- &H);destruct(IH w H)as(j&x&J&X& ->).
exists(S j),x;split;[lia|split;[exact X|reflexivity]].
Qed.
Lemma Ylhc n:length(lanes n)=n*length xs.
Proof. induction n;[reflexivity|cbn[lanes];rewrite length_app,length_map,IHn;reflexivity]. Qed.
Lemma Ylhd n:NoDup xs ->
(forall x y,In x xs ->In y xs ->forall j,j<n ->x<>step(Nat.iter j step y)) ->NoDup(lanes n).
Proof.
intros D;induction n as[|n IH];intro Apart;[constructor|].
cbn[lanes];apply Ylha;[exact D| |].
- apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply IH;intros x y X Y j J;exact(Apart x y X Y j ltac:(lia)).
- intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(Ylhb n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
Qed.
Lemma Ylhe n:NoDup xs ->
(forall x y,In x xs ->In y xs ->forall j,S j<n ->x<>step(Nat.iter j step y)) ->
(forall y,In y xs ->forall j,j<n ->In(Nat.iter j step y)cells) ->n*length xs<=length cells.
Proof.
intros D Apart Live;rewrite<-Ylhc;destruct n as[|n];[cbn;lia|].
apply NoDup_incl_length.
- cbn[lanes];apply Ylha;[exact D| |].
+apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply Ylhd;[exact D|intros x y X Y j J;apply Apart;auto;lia].
+intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(Ylhb n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
- intros z H;destruct(Ylhb _ _ H)as(j&x&J&X& ->);exact(Live x X j J).
Qed.
End Pack.
Lemma Ylhf {W:Type} (x:nat->W)c:
(exists i j,i<j<=c/\x i=x j) ->exists i j,i<j<=c/\x i=x j/\forall u v,u<v<j ->x u<>x v.
Proof.
induction c as[|c IH];intros(i&j&L&E);[lia|].
destruct(classic(exists u v,u<v<=c/\x u=x v))as[H|H].
- destruct(IH H)as(u&v&B&Eq&D);exists u,v;split;[lia|auto].
- exists i,j;split;[exact L|split;[exact E|]];intros u v B Eq;apply H;exists u,v;split;[lia|exact Eq].
Qed.
End Qdna.
Module Qdnb.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdnZ Qdna QdnY.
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
Theorem Ylhg:cmax+qmax+2<=n ->exists i p,0<p/\i+p<=n/\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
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
destruct(Ylhf(fun i=>x(a+i))cmax Repeat)as(i&j&Ord&Same&Dist).
set(p:=j-i);replace j with(i+p)in*by lia.
assert(P:0<p)by lia.
assert(Short:p<=qmax).
{ destruct(Nat.le_gt_cases p qmax)as[H|H];[exact H|exfalso].
set(ys:=map(fun u=>x(a+(i+S u)))(seq 0 qmax)).
assert(Which:forall y,In y ys ->exists u,u<qmax/\ y=x(a+(i+S u))).
{ intros y Y;apply in_map_iff in Y as(u& <- &U);apply in_seq in U;exists u;split;[lia|reflexivity]. }
assert(B:4*length ys<=length nodes).
{ apply(Ylhe step nodes ys inj_step).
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
End Qdnb.
Module Qdnc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QbJ QaQr QaK7 QaK5 QaFr QaK3 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcS QdJ9 QdnR QdJD QbM.
Local Opaque source_work.
Import QdnS QdnT.
Theorem Ylhh {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yta,s)=(None,t) ->Y56 t \/(empty_step s t/\ bill s Yta<=208/\ forall a,Ya s(strlit "node")a ->memory s a=panSem.Word(n2w 2)).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybi(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yta in change(evaluate(p,s)=(None,t))in E.
destruct(YcC4 s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yr8 _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(YnW _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(YpV _ _ _ _ Run)as(u&Check&Tail).
pose proof(YMP _ _ entry u Code Check)as ->;destruct(YpV _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybi3 entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YQ _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y56 fin \/(empty_step z fin/\ bill z actions<=134/\ memory s node=panSem.Word(n2w 2))).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(YlhW z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
split.
2:{ pose proof(QAf.YeVO s _ _ _ _ N Read)as V.
change(val=Val(memory s(node+(n2w 0+n2w 0))%w))in V.
assert(E0:(node+(n2w 0+n2w 0))%w=node)by(rewrite<-(n2w_w2n node),!word_add_n2w,N.add_0_r;reflexivity).
rewrite E0 in V.
destruct(memory s node)as[tag]eqn:Kind;subst val.
- assert(Key:Ya z(strlit "k")tag).
{ unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(QtW.eq_guard z _ _ _ _ Key G2)as Eq.
destruct(bool_decide _)eqn:B in Eq;[apply bool_decide_spec in B;subst tag;reflexivity|subst w2;vm_compute in B2;discriminate].
}
unfold actions;rewrite(YlhR _ _ _ _ _ G1),B1,(YlhR _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1C z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns) [Price Kind]]].
+left;exact(Yb18(strlit "k")s fin eq_refl P).
+right;split.
2:{ split;[|intros a Ha;change(Ya s(strlit "node")node)in N;unfold Ya in Ha,N;rewrite N in Ha;injection Ha as<-;exact Kind]. let p:=eval hnf in Yta in change(bill s p<=208).
rewrite(YlhR _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlhQ;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YlhP _ _ _ _ Check),(YlhP _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YlhU;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YlhU;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcI;[discriminate|assumption])]].
Qed.
End Qdnc.
Module Qdnd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QbJ QaQr QaK7 QaK5 QaFr QaK3 QaFt.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcS QdJ9 QdnR QdJD QbM.
Local Opaque source_work.
Import QdnS QdnU Qdnc.
Theorem Ylhi {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Yec,s)=(None,t) ->~inactive(strlit "go")t ->
(Yqu t "level"<Yqu s "level" \/
(bill s Yec<=268/\ exists node,Ya s(strlit "node")node/\memory s node=panSem.Word(n2w 2) /\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\
(forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdV _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdV _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdV _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdV _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YpV _ _ _ _ Run4)as(v&Reset&Rest).
destruct(YpV _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcY _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcQ s(YcQ(set_var(strlit "r")x1 s)(YcQ(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcQ(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb0c by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(Ylhh mid z level M Lm Om Choose)as Step.
change(evaluate(YZF,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(YpV _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns) [Price Kind]]].
+destruct(Yb1H z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yqu z "level"=Yqu s "level").
{ apply remaining_frame;[rewrite(Ybi(strlit "klen")Yta eq_refl mid z None Choose I)|rewrite(Ybi(strlit "level")Yta eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply YlhQ;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlhQ;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlhQ;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlhQ;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YlhP _ _ _ _ Reset0);fold mid;rewrite(YlhP _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite Ya7;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YQ _ mid _ _ Choose M).
eapply N.le_trans;[eapply YlhU;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
split;[exact(Kind node Nm)|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybi(strlit "next_level")Y4J eq_refl z w None Parent I),(Ybi(strlit "next_slot")Y4J eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(YpV _ _ _ _ Rotate)as(a&A&Ra);destruct(YpV _ _ _ _ Ra)as(b&B&C).
destruct(YcY _ _ _ _ A)as(va&Va& ->);destruct(YcY _ _ _ _ B)as(vb&Vb& ->);destruct(YcY _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybi(strlit "result")Ybtk eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybi(strlit "slot")Yta eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybi(strlit "result")Yta eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y4J in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(YnW _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybi(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End Qdnd.
Module Qdne.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QaQr QaK7 QaK5 QaFr QaK3 QaFt QdJC QdJD QdJE.
Import SourceSemantics.
Import QbJ Qh0 Qg5 QaFq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QdJF Qdnb QdnX Qdnd.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdJF.walking entry extra).
Theorem triple_rounds f m r t:rounds Ye3 Yec walking f m r t ->r<>Some TimeOut ->Yqu(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y4f entry(f i) /\evaluate(Yec,dec_clock(f i))=(None,f(S i)) /\Y4f entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkVc _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yqu(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yqu(f(S i))"level"<Yqu(f i)"level" \/
(Yqu(f(S i))"level"=Yqu(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\
exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybi(strlit "klen")Yec eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(YkVM level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yqu(f(Datatypes.S(b+i)))"level"=Yqu(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCH(f i)"node");set(sl:=fun i=>YcCH(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YJu _ _ _ N);exact D. }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YJu _ _ _ N),(YJu _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(YbuA(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YJu _ _ _ N),(YJu _ _ _ S);exact(Data c). }
destruct(Ylhg(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybu4 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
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
destruct(Ylhi(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yqu(f(Datatypes.S(b+i)))"level"<Yqu(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YJu _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkVX _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkVX _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkVX _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YJu _ _ _ N')in*;rewrite(YJu _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkVX _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;apply Dom;lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\
Ybuh(f(b+(i+q))%nat)=Ybuh(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YJu _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkVX _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(YkVS Ye3 Yec walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCS entry _ _ R1 R2).
*apply YkVb;intros k K;cbn[YcCQ List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YJu _ _ _ U),(YJu _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YJu _ _ _ U),(YJu _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold YbvC;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End Qdne.
Module Qdnf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaG4 Qa7w Qa7x QG QbR QaQr QaK7 QaK5 QaFr QaK3 QaFt QdJC QdJD QdJE.
Import SourceSemantics.
Import QbJ Qh0 Qg5 QaFq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Import QdJF QdnS QdnV QdnW QdnX Qdne.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Ye3 Yec.
Local Abbreviation walking:=(QdJF.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Yec,dec_clock s)=(None,u) ->Y4f entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Yec,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YI Yec(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Yec,dec_clock s)=(None,u) ->walking u ->source_work YI Yec(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yqu s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlhZ Ye3 Yec walking last 268(fun z=>Yqu z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkVc _ _ _ Run Rep);subst res.
destruct(YkVd entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkVc _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(YlhY(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yqu u "level"<Yqu a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yqu u "level"=Yqu a "level").
{ apply remaining_frame;[exact(Ybi(strlit "klen")Yec eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top f m r t Rounds NT Top)as M.
change(YI(While Ye3 Yec))with 4 in Cost;nia.
Qed.
End Count.
End Qdnf.
Module Qdng.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK5 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaK3 QaK7 QaG4 Qa7w Qa7x QG QbR QdJF QdJ9 QdJA QdJ8 QaQs QaK8 Qv8 QDv QhI QbM QbJ QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yec.
 
Import Qdnf QdnX.
Definition capped_loop:=4+(4+YkUo)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y4f s u ->exists w,eval u Ye3=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Ye3 Yyf eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While Ye3 Yec)s ->mapped s ->Y4f s s ->QcT.YbM s(While Ye3 Yec)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While Ye3 Yec)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Yec(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Ye3 Yec u w G Nz ltac:(lia))). }
refine(Qdnf.priced_descent s extra 64 YkUo next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Ye3 Yec a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YQ _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(YkUu start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(YcZp start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkUD start s(proj1 M0)At)as(len&L&Small).
unfold YML at 1 in Rest;unfold YuD in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->QcT.YbM(set_var key v s)q n) ->QcT.YbM s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPc;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Ye3 Yec)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QcT.YbM s(While Ye3 Yec) (8+YkUo).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YI(While Ye3 Yec)+(YI(While Ye3 Yec)+YkUo)*1).
{ eapply(Ynt YI Ye3 Yec(fun st j=>st=s/\j=1)YkUo);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(YkUu start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Ye3 Yec s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvG _ _ Rn)|exact(Bad(YcC6(dec_clock s)u Rn))]. }
change(YI(While Ye3 Yec))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yi guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0))
(Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Ye3 Yec) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:Yb2 root start(Yi guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(QcT.YbM s(Yi guestFn__mpt_insert_node)capped_insertion).
destruct(YbGV start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Ye3 Yec)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIW(While Ye3 Yec) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:YbuV YbuU entry).
{ intros key In;cbn[YbuU List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybu9 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End Qdng.
Module Qdnh.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8 Qek Qel Qni Qke QdJI QdJG QdJK QDi QdJP QdJQ Qmx Qaea QCt QjJ Qqd Qav Qaj Qe4.
Open Scope N_scope.
Import QEl QdRN.
Theorem deletion_covered:Yjx(Yi guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ YkVh)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Yl4q start M B Descent).
Qed.
Local Transparent over walk_row YbFh.
Import Qdng.
Theorem insert_covered:Yjx(Yi guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(YbT _ _ _(Yav _ _ YgS YcZ));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yae _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",Qdmq.fill_price)].
Definition leaf_cost(m:list(mlstring*N))p:=match YmC(over m)2 p with Some k=>k|None=>0 end.
Definition Ylhj:=(strlit "_mpt_delete_node",deletion_literal+33)::trie_layers.
Definition Ylhk:N:=Eval vm_compute in leaf_cost Ylhj(Yi guestFn_node_rlp).
Definition Ylhl:=(strlit "node_rlp",Ylhk)::Ylhj.
Definition Ylhm:N:=Eval vm_compute in leaf_cost Ylhl(Yi guestFn_node_hash).
Definition set_price:N:=Eval vm_compute in match YmC(over([(strlit "node_hash",Ylhm);(strlit "node_rlp",Ylhk);(strlit "_mpt_delete_node",deletion_literal+33)]++trie_layers))2(Yi guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Print deletion_literal.
Definition root_price:N:=Eval vm_compute in leaf_cost((strlit "mpt_set",set_price)::(strlit "node_hash",Ylhm)::Ylhl) (Yi guestFn_mpt_root).
Print root_price.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",root_price);(strlit "mpt_set",set_price);(strlit "node_hash",Ylhm);(strlit "node_rlp",Ylhk);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y2Z trie_layers.
Proof.
refine(YNC _ _ _ _ _ _ _ Yb1Y insert_covered).
refine(YNC _ _ _ _ _ _ _ Yb1Z deletion_covered).
exact(YNC _ _ _ _ _ _ YkXs Yb1a Qdmq.fill_covered).
Qed.
Theorem trie_env_covered:Y2Z(trie_tops++trie_layers).
Proof. exact(YkXx _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjx YkSm set_price.
Proof. refine(YbT _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1b(proj1 tops_named)). Qed.
Theorem sharp_root:Yjx YkSn root_price.
Proof. refine(YbT _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1c(proj2 tops_named)). Qed.
End Qdnh.
Module Qdni.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QDi QLj QAG QxQ QJ Qaa QKq QdnJ QdnG QMl QLQ Qe4 QjZ QEl QL0 QdnO QeO QTN Qdmu QdnP Qdmr Qdn6 QdnA QdnB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qav Qc8 Qch Qe4 QdnC QdnM.
Theorem Ylhn:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en,reached QG.entry_call start replay en ->1<=clock en ->Y4b replay en QdnQ.YlhN).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ Ykob YkOE)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(QdnQ.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.
Definition sharper:=(strlit "htab_set",QdVx.YlCk)::(strlit "mpt_set",Qdnh.set_price)::(strlit "mpt_root",Qdnh.root_price)::cached.
Lemma Ylho:Y2Z sharper.
Proof.
refine(YNC _ _ _ _ _ _ _ QdVy.set_declared _).
2:{ unfold Yjx,covered_starts;intros;apply Ye1,QdVx.YlCl. }
refine(YNC _ _ _ _ _ _ _ _ Qdnh.sharp_set).
2:{ vm_compute;reflexivity. }
refine(YNC _ _ _ _ _ _ cached_prices_ok _ Qdnh.sharp_root).
vm_compute;reflexivity.
Qed.
Definition frost_witness:=QdnI.from_base.
Definition state_at n:=low_root_calc n QdnQ.YlhN rate root_paid(over sharper)frost_witness.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdni.
Module Qdnj.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
 
Definition depth:N:=2000000.
 
 
Definition lift(c:N):N:=c+(if w2n Yz<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yz)a),(N.ltb_spec(w2n Yz)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(Ysq(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->YbM s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Ysq gs<=n.
Lemma fits_other n gs key v:YaD4 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Ysq;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YsC(fits n)F allow) ->arena_check allow p=true ->mapped s ->YbM s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(YpQ(fits(Ysq(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaL YI q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?Ya7 in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaL YI q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaL YI p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
 
Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbM(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbM(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
 
Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YI(While g body)+(YI(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaL YI body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(YaL YI(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
 
Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yh f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(YjY[]p)(andb(Yhm p)(excludes_site Yl1 Ymb p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:YjY[]p=true ->Yhm p=true ->excludes_site Yl1 Ymb p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yz) \/Ysq(globals s)=1+w2n Yz).
{ unfold Ysq;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yz));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yhw p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Ysq in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yz));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yz));lia.
- pose proof(Yb6S(globals t))as Cap;rewrite Full in Fit;change(w2n Yz)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YsC(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6T _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
 
Definition below_heap {F} (s t:state 64 F):=Ysq(globals t)<=Ysq(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(YpQ(fits(Ysq(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yh ->lookup_code Yh(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdU _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,Ysq;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yz));[|lia].
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n(Yab p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yz))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n p));lia|].
destruct(N.ltb_spec(w2n Yz)(1+w2n Yz));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yi guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yi guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yi guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yi guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yi guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YQ _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(YpV _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Definition set_rest:=match Yi guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yh(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YQ _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Ysq(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
 
Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:YiD root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yh f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b)
|Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>Yji(YI p)(heap_quote b)
|DecCall _ _ f args b=>match bodies f with Some u=>Yji(YI p)(YoM(Some u)(heap_quote b))|None=>if grows f then Yji(YI p)(YoM(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>Yji 1(YoM(heap_quote a)(heap_quote b))
|If _ a b=>Yji(YI p)(YzA N.max(heap_quote a)(heap_quote b))
|panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YI p)else None|None=>None end else match bodies f with Some u=>Some(YI p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->YbM(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YRt root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc;
[|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;match type of L0 with context[FLOOKUP Yh ?g]=>destruct(FLOOKUP Yh g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yh ?g]=>destruct(FLOOKUP Yh g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
 
Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->paid C root start b row ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkOO st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(Yarx _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YQ _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qdnj.
Module Qdnk.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import alignment.
Import Qdnj Qjn.
Definition blocks {F} (s:state 64 F):=(lift(Ysq(globals s))+7)/8.
Lemma Ylhp {F} (s t:state 64 F):below_heap s t->blocks t<=blocks s.
Proof. intro L;unfold blocks;apply N.div_le_mono;[lia|];apply N.add_le_mono_r,lift_mono,L. Qed.
Lemma Ylhq {F} n pc ls rt(s t:state 64 F)v:code s=Yh ->lookup_code Yh(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros C L E Pos;pose proof(alloc_room _ _ _ _ _ _ _ C L E)as Lt.
unfold room in Lt.
unfold lookup_code in L;rewrite Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdU _ _ n v)in E;[|exact C|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
assert(A:=Ylx p n);apply aligned_w2n in A;change(w2n(Yab p n)mod 8=0)in A.
assert(B:lift(Ysq(globals t))mod 8=0).
{ unfold lift,Ysq;rewrite Writes,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yz));[|lia].
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n(Yab p n)));[lia|].
pose proof(N.div_mod(w2n(Yab p n))8 ltac:(lia)).
change(w2n Yz)with 2952790016 in*.
apply N.mod_divide;[lia|exists(369098752-w2n(Yab p n)/8);lia]. }
unfold blocks;set(a:=lift(Ysq(globals t)))in*;set(b:=lift(Ysq(globals s)))in*.
pose proof(N.div_mod a 8 ltac:(lia));pose proof(N.div_mod(a+7)8 ltac:(lia));pose proof(N.div_mod(b+7)8 ltac:(lia)).
pose proof(N.mod_lt(b+7)8 ltac:(lia));lia.
Qed.
Lemma Ylhr {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros Chk M Ev E Pos;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(Ylhq _ _ _ _(dec_clock s)z rv(proj1 M)L B Pos)as Drop;change(blocks(dec_clock s))with(blocks s)in Drop.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
refine(N.le_lt_trans _ _ _ _ Drop);apply Ylhp;unfold below_heap;rewrite G;exact Le.
Qed.
End Qdnk.
Module Qdnl.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
 
Import QBz Qdnj Qdnk.
Definition ridge:=While(fst Yamo)Yiu.
Definition Ylhs(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Theorem Ylht {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start ridge u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkO Ylhs start u ridge lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdnl.
Module Qdnm.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import alignment.
Import Qdnj Qjn Qdnk.
Lemma Ylhu {F} (len:N)(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w len) ->1<=len<=9 ->evaluate(Yi guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->blocks t<blocks s.
Proof.
intros M K Len E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yi guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yi guestFn_mpt_nibble_key body]in E.
refine(Ylhr _ _ _ _ s t v(n2w(2*len))_ M _ E _);[vm_compute;reflexivity| |rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;rewrite<-word_mul_n2w;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YQ _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:blocks u<blocks u1).
{ refine(Ylhr _ _ _ _ u1 u v(n2w 64)_ M1 _ A _);vm_compute;reflexivity. }
exact(N.lt_le_trans _ _ _ Lt(Ylhp s u1 Le)).
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(YpV _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Lemma Ylhv {F}(s:state 64 F)a b e c d(len:N):mapped s ->eval s e=Some(ValWord(n2w len))->1<=len<=9 ->forall body ls rt v z,QJ.entry_call s(strlit "mpt_set")[a;b;e;c;d]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->blocks z<blocks s.
Proof.
intros M Arg Len body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yh(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w len)))by reflexivity.
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:blocks u<blocks e2)by(refine(Ylhu len e2 u rv Me _ Len B2);reflexivity);change(blocks e2)with(blocks s)in Lt end.
assert(Mu:mapped u)by exact(YQ _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;refine(N.le_lt_trans _ _ _ _ Lt);apply Ylhp;unfold below_heap;rewrite G;exact Le.
Qed.
End Qdnm.
Module Qdnn.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import alignment.
Import Qdnj Qjn.
Import Qgt QlK Qzi.
Lemma Ylhw {F}(s t:state 64 F)vs pc ls sh v:mapped s->lookup_code Yh(strlit "rlp_encode_word")vs=Some(pc,(ls,sh))->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t)->exists n:N,v=ValWord(n2w n) /\ 1<=n<=9.
Proof.
intros M L E;unfold lookup_code in L;destruct(FLOOKUP Yh _)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
set(x:=set_locals _(dec_clock s))in E.
assert(W:YNn x {|wm:=memory x;wg:=fun a=>FLOOKUP(globals x)a|})by(split;auto).
destruct(YaL YI b x)as[k K].
assert(A:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
destruct(YkRu F ps b ret D x _ vs(fun _=>True) (fun u _ _=>YF0 1 9 u)M W eq_refl A(conj(fun _ _=>I)(fun _ _ _ _ P=>proj2 P))_ _ _ E ltac:(discriminate)K)as[w[_ V]].
destruct v as[[a]| |];try contradiction;exists(w2n a);rewrite n2w_w2n;split;[reflexivity|exact V].
Qed.
End Qdnn.
Module Qdno.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import alignment.
Import Qdnj Qjn Qdnk Qdnm Qdnn QBz QaC Qa0.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->exists b ls rt v z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as<-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.
Lemma Ylhx {F}(s t:state 64 F):mapped s->evaluate(Yiu,s)=(None,t)->blocks t<blocks s.
Proof.
intros M E;destruct(Yhf _ _ _ _ _ s t E)as(vs&p&ls&sh&val&z&u&Args&Look&Run&Tail& ->).
destruct(Ya3 _ _ _ _ Tail)as(v&Call&Last).
rewrite(proj1 M)in Look.
destruct(Ylhw s z vs p ls sh val M Look Run)as[n[->Len]].
assert(B:blocks z<=blocks s).
{ apply Ylhp;unfold below_heap.
unfold lookup_code in Look.
assert(D:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yi guestFn_rlp_encode_word,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look as<- <- <-|discriminate Look].
match type of Run with evaluate(_,?st)=_=>refine(body_fits(Ysq(globals s))_ st z _ _ _ _ M(N.le_refl _)Run)end;vm_compute;reflexivity. }
set(mid:=set_var(strlit "klen") (ValWord(n2w n)) (set_locals(locals s)z))in*.
assert(Map:mapped mid)by exact(YQ _ _ _ _ Run M).
destruct(call_none _ _ mid v Call)as(pc&ls1&rt&rv&out&Enter&Back&->).
assert(K:eval mid(Var Local(strlit "klen"))=Some(ValWord(n2w n))).
{ unfold mid;cbn[eval set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "klen"=strlit "klen"));congruence. }
pose proof(Ylhv mid _ _ _ _ _ n Map K Len _ _ _ _ _ Enter Back)as Drop.
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
repeat match type of Last with context[match ?x with _=>_ end]=>destruct x eqn:?|context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate Last;injection Last as<-.
exact(N.lt_le_trans _ _ _ Drop B).
Qed.
End Qdno.
Module Qdnp.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad.
Theorem ridge_budget {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->blocks s<=limit)->Yb2 root start Yiu b ->let g:=fst Yamo in let c:=YI(While g Yiu)in
Yb2 root start(While g Yiu) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yiu(fun st k=>mapped st/\ reached root start(While g Yiu)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yiu(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEu Yiu eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(Ylhx(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
End Qdnp.
Module Qdnq.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QaJC QF1 QEj Qdnp Qdnl Qdnk.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y0z update digest)(Yi guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yi;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yji YoM YzA option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->blocks s<=limit)->Yb2 root start Yiu b ->reached_loops root start(ridge_extra b)(Yi guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yi;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start limit b Lim Row).
Qed.
Local Opaque Yiu Y0z ridge_extra Yamr guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->blocks s<=limit)->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->Yb2 root start(Yi guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9b _ _ _ _ U R)as Env.
apply(YVu root start(ridge_extra(340+update))(Y0z update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YN6 root start _ _ Env Yiu _(YTu _) (Yc9e update digest))|exact(ridge_reflects update digest)].
Qed.
End VariableRoom.
End Qdnq.
Module Qdnr.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qfl Qrh Qmd Qc4 Qdx Qax Qdnl.
Fixpoint rest_after(n:nat)(p:prog 64):prog 64:=match n,p with|Datatypes.S j,Seq _ q=>rest_after j q|_,_=>p end.
Definition YGh:=rest_after 5%nat Yfu.
Example tail_checks:YjY[]YGh=true/\ Yhm YGh=true/\
excludes_site Yl1 YEi YGh=true/\
forallb(YaG Ylhs writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylhy {F}(s t:state 64 F)low:code s=Yh ->YjJ(Yky low)s ->reached YGh s ridge t ->YjJ(Yky low)t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks&Pure&NoMem&Table).
destruct output_floor_checks as(_&Closed&_).
refine(Ynf YGh s low C _ Ylhs Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(YaU _ _ Closed _ _ _ _ C NoMem Site)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import QeM Qdnk Qdnj QeO Qfg Qdnq.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->reached YGh s ridge t ->blocks t<=(room s+6)/8.
Proof.
intros M(l&h&P&_&Hi)At.
destruct(Ylhy s t(w2n h) (proj1 M) (ex_intro _ h(conj P(conj(N.le_refl _)Hi)))At)as(g&Q&Low&High).
rewrite(YAd s h P Hi).
unfold blocks,lift,Ysq;rewrite Q;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n g)(w2n Yz))High).
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n g));[lia|].
apply N.Div0.div_le_mono;lia.
Qed.
End Qdnr.
Module Qdns.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qfl Qrh Qmd Qc4 Qdx Qax Qdnl Qdnr QdnC Qqx.
Example tail_checks:YjY[]YGh=true/\ Yhm YGh=true/\
excludes_site Yl1 YEi YGh=true/\
forallb(YaG cap_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylhz {F}(s t:state 64 F)low:code s=Yh ->YjJ(Yky low)s ->reached YGh s YJq t ->YjJ(Yky low)t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks&Pure&NoMem&Table).
destruct output_floor_checks as(_&Closed&_).
refine(Ynf YGh s low C _ cap_mark Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(YaU _ _ Closed _ _ _ _ C NoMem Site)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import QeM Qdnk Qdmr QeO Qfg Qdnq.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->reached YGh s YJq t ->room t<=room s.
Proof.
intros M(l&h&P&_&Hi)At.
destruct(Ylhz s t(w2n h) (proj1 M) (ex_intro _ h(conj P(conj(N.le_refl _)Hi)))At)as(g&Q&Low&High).
rewrite(YAd s h P Hi),(YAd t g Q High);lia.
Qed.
End Qdns.
Module Qdnt.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import Qdmr.
 
Definition Yli0(r:option(panSem.result 64)) (extra:N):N:=match r with None|Some panSem.Continue=>0|_=>extra end.
Definition row_bound {F} C root(start:state 64 F)body price extra:=forall s,reached root start body s ->mapped s ->forall r u,evaluate(body,s)=(r,u) ->r<>Some TimeOut ->pays C s body(price+Yli0 r extra).
Section Exit.
Context {F:Type}.
Variable C:N.
Theorem Yli1 g body(inv:state 64 F ->N ->Prop)price extra(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays C(dec_clock s)body(price+Yli0 r extra) /\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays C s(While g body) (YI(While g body)+(YI(While g body)+price)*n+extra).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaL YI body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;cbn[left Yli0]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(YaL YI(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Exit.
Lemma Yli2 {F} C root(start s:state 64 F)i e b pos row extra L:framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->row_bound C root start b row extra ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L+extra).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(Yli1 C(below i e)b inv row extra _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkOO st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map _ _ Run Ok)|].
pose proof(Yarx _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YQ _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qdnt.
Module Qdnu.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdmr QdnK Qa6R.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn6.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qdnt.
Lemma exit_seq {F} root(start s:state 64 F)i e b q pos row extra last L:framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->row_bound 0 root start b row extra ->reached root start(Seq(While(below i e)b)q)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
(forall u:state 64 F,evaluate(While(below i e)b,s)=(None,u) ->reached root start q u ->mapped u ->YbM u q last) ->YbM s(Seq(While(below i e)b)q) (1+(scan_cost(below i e)b row L+extra+last)).
Proof.
intros Step Small Keep Tick Body Site M Zero Upper Fit Tail;apply Yzq.
- pose proof(pays_work 0 _ _ _(Yli2 0 root start s i e b pos row extra L Step Small Keep Tick Step Body(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Zero Upper Fit))as H.
rewrite N.mul_0_l,N.add_0_r in H;exact H.
- intros u Run;exact(Tail u Run(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Run)) (YQ _ _ _ _ Run M)).
Qed.
Definition exit_tail x r3 r4 w e L:=YI YkOT+(w+(1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "cap"))YGM r3 L+x+YTr(count_word "aw") (1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "acap"))account_row r4 L+x+e))))))))).
Definition exit_cost x y available r1 r3 r4 w e L c:=YTr(count_word "sw") (YTr zero(1+((scan_cost(below(strlit "i") (var "cap"))YuV r1 L+x+c*(available))+exit_tail y r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Wit:paid C root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YJq s ->room s<=available.
Lemma exit_paid x1 y1 r1 r3 r4 e:row_bound C root start YuV r1 x1 ->row_bound 0 root start YGM r3 y1 ->row_bound 0 root start account_row r4 y1 ->Yb2 root start YTx e ->Yb2 root start YJq(exit_cost x1 y1 available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbM s YJq(exit_cost x1 y1 available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold exit_cost;apply(YTs root start);[exact R|];intros v V R1.
pose proof(YN8 _ _ _ _ _ Tab Slot V)as ->.
apply(YTs root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YOt;[discriminate|apply YBF]).
rewrite E2 in R2|-*.
apply(Ylh0 C available);[exact Initial| |].
{ refine(Yli2 C root start s2(strlit "i")(var "cap")YuV pos r1 x1 L _ small _ _ _ Row1 _ M(YBF _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0M "cap" YuV pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkOP(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold exit_tail;rewrite E3 at 1.
match goal with|- YbM _ _(?d+(w+?h)+C*room s3) =>replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YkOQ;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yi guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yh(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yi guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(pays_work C _ _ _(Wit _ Rb M3)a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YOt;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2G;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(exit_seq root start _(strlit "i") (var "cap")YGM YkOV pos r3 y1 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y0M "cap" YGM pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBF|apply YOt;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YTs root start);[exact R6|];intros av AV R7.
pose proof(YN8 _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2G;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(exit_seq root start _(strlit "i") (var "acap")account_row YTx apos r4 y1 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y0M "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBF|apply YOt;[discriminate|apply YBF]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End Qdnu.
Module Qdnv.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import Qdmr.
Import Qdnt.
Section Price.
Context {F:Type}.
Variable C extra:N.
Definition split_cost(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k+left C r t<=a+Yli0 r extra+C*room s.
Lemma Yli3 s p a:pays C s p a ->split_cost s p a.
Proof. intros P r t k E H W;pose proof(P _ _ _ E H W);lia. Qed.
Lemma split_row root start p a:
(forall s:state 64 F,reached root start p s ->mapped s ->split_cost s p a) ->row_bound C root start p a extra.
Proof. intros P s R M r u E H r' t k E' H' W;rewrite E in E';injection E' as<- <-;exact(P _ R M _ _ _ E H W). Qed.
Lemma Yli4(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->split_cost(set_var key v s)q n) ->split_cost s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left C o ?u]=>assert(Lf:left C o u=left C o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma Yli5(s:state 64 F)p q a b:split_cost s p a ->(forall u,evaluate(p,s)=(None,u) ->split_cost u q b) ->split_cost s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left C(Some z)u<=1+(a+b)+Yli0(Some z)extra+C*room s);lia.
- destruct(YaL YI q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left Yli0]in X.
injection W as<-;change(1+(j+h)+left C r t<=1+(a+b)+Yli0 r extra+C*room s);lia.
Qed.
Lemma Yli6(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->split_cost s p a) ->(eval s e=Some(ValWord(n2w 0)) ->split_cost s q b) ->split_cost s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?Ya7 in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaL YI q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaL YI p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
Lemma Yli7 key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end) ->(C<>0 ->takes s f args d) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->split_cost u q b) ->mapped s ->split_cost s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left Yli0];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left Yli0];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left Yli0];lia].
assert(Up:C*(room z+d)<=C*room s).
{ destruct(N.eq_dec C 0)as[->|nz];[lia|apply N.mul_le_mono_l;exact(Grow nz _ _ _ _ _ En B)]. }
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left Yli0];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left C ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma Yli8 dst f args(s:state 64 F)a:
(forall body ls rt,QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end) ->C=0 ->split_cost s(panLang.Call(Some(dst,None))f args) (YI(panLang.Call(Some(dst,None))f args)+a).
Proof.
intros Cost Cz r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left Yli0];try lia;try nia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left Yli0];try lia;try nia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W;injection W as<-;try(injection E as<- <-);unfold left;rewrite Cz;cbn[Yli0];try lia.
all:destruct r as[[]|];cbn[Yli0];lia.
Qed.
End Price.
End Qdnv.
Module Qdnw.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import Qdmr.
Import Qdnt Qdnv.
Section Quote.
Variable base:prog 64 ->option N.
Variable price:mlstring ->option N.
Variable target:mlstring.
Variable C:N.
Fixpoint contains_target(p:prog 64):bool:=match p with|Dec _ _ _ q=>contains_target q|DecCall _ _ f _ q=>orb(bool_decide(f=target))(contains_target q)
|Seq a b|If _ a b=>orb(contains_target a)(contains_target b)
|panLang.Call _ f _=>bool_decide(f=target)
|_=>false end.
Fixpoint split_quote(p:prog 64):option N:=if contains_target p then match p with|Dec _ _ _ b=>Yji(YI p)(split_quote b)
|DecCall _ _ f _ b=>if(C=?0)||grows f then Yji(YI p)(YoM(price f)(split_quote b))else None|Seq a b=>Yji 1(YoM(split_quote a)(split_quote b))
|If _ a b=>Yji(YI p)(YzA N.max(split_quote a)(split_quote b))
|panLang.Call(Some(_,None))f _=>if C=?0 then Yji(YI p)(price f)else None|_=>None end else base p.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Variable listed:prog 64 ->list(prog 64*N).
Variable valid:prog 64 ->N ->Prop.
Fixpoint obligations(p:prog 64):list(prog 64*N):=if contains_target p then match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>obligations q|Seq a b|If _ a b=>List.app(obligations a) (obligations b)
|_=>[]end else listed p.
Definition checked p:=forall q m,List.In(q,m) (obligations p) ->valid q m.
Hypothesis Plain:forall p a,(forall q m,List.In(q,m)(listed p) ->valid q m) ->base p=Some a ->paid C root start p a.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma split_sound p n:checked p ->split_quote p=Some n ->forall s,reached root start p s ->mapped s ->split_cost C extra s p n.
Proof.
revert p n;fix rec 1;intros p n Guard Q s R M;unfold checked in Guard.
destruct p;cbn[split_quote obligations]in Q,Guard;destruct(contains_target _)eqn:T in Q,Guard;try exact(Yli3 C extra _ _ _(Plain _ _ Guard Q s R M));try discriminate Q.
- destruct(split_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply Yli4;intros v V Sh;refine(rec p k Guard B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply Yli5.
+exact(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply Yli6.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(N.eqb_spec C 0)as[Z|];[|discriminate Q].
destruct(price _)as[u|]eqn:Pr;[|discriminate Q];injection Q as<-.
apply Yli8;[|exact Z];intros body ls rt En.
exact(Calls _ _ _ _ _ _ _ _ R M Pr(called_run _ _ _ _ _ _ _ En)En).
- destruct(orb _ _)eqn:Gr;[|discriminate Q];destruct(price _)as[u|]eqn:Pr;[|discriminate Q].
destruct(split_quote p)as[b|]eqn:B;[|discriminate Q];injection Q as<-.
replace(u+b)with(u+(b-C*0))by lia.
eapply Yli7;[|intros Nz;apply orb_true_iff in Gr as[Gr|Gr];[apply N.eqb_eq in Gr;contradiction|exact(grows_takes s _ _ M Gr)]| |exact M].
+intros body ls rt En;exact(Calls _ _ _ _ _ _ _ _ R M Pr(bound_run _ _ _ _ _ _ _ _ _ En)En).
+intros u' z v Eq Step Mz;refine(rec p b Guard B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
End Qdnw.
Module Qdnx.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdmr Qdn6 QeO QdnJ QdnI QKq QSz Qdn9.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QdnA QdnL QdnM Qdnt Qdnu Qdnv Qdnw.
Lemma top_sites h:obligations(strlit "ws_storage_root_of") (marked_regions(at_mpt h))YuV=[(funding_site,h)].
Proof. vm_compute;reflexivity. Qed.
Definition storage_quote c callee za h price:=split_quote(heap_quote c callee(at_mpt h) (paying za))price(strlit "ws_storage_root_of")c YuV.
Definition touched_quote callee price:=split_quote(region_quote no_marks no_loops callee)price(strlit "ws_get_account_optional")0 YGM.
Definition account_quote callee price:=split_quote(region_quote no_marks no_loops callee)price(strlit "cache_get_root")0 account_row.
Definition split_calc price extra available L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOZ) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(storage_quote c callee za(fee b)price) (fun r1=>bind(touched_quote callee price) (fun r3=>bind(account_quote callee price) (fun r4=>bind(region_quote no_marks no_loops callee YTx) (fun e=>region_quote(mark_at "cap" (exit_cost extra extra available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YJq s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma split_root_paid n:split_calc price extra available L C za callee from_base=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold split_calc in Q.
pose proof(fun p m=>YRt root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YYk(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:row_bound C root start YuV r1 extra).
{ apply split_row;refine(split_sound _ price _ C root start extra(marked_regions(at_mpt(fee b))) (paid C root start)_ Calls _ _ _ Q1).
- intros p a Mk H;exact(quote_marks C root start callee Env _(paying za)Paying _ _ Mk H).
- unfold checked;rewrite top_sites;intros q m In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
assert(Row3:row_bound 0 root start YGM r3 extra).
{ apply split_row;refine(split_sound _ price _ 0 root start extra(fun _=>[]) (fun _ _=>True)_ Calls _ _(fun _ _ _=>I)Q3).
intros p a _ H s R M o fin k E Nt W;pose proof(Plain _ _ H s o fin k R M E Nt W).
destruct o as[[]|];cbn[left];lia. }
assert(Row4:row_bound 0 root start account_row r4 extra).
{ apply split_row;refine(split_sound _ price _ 0 root start extra(fun _=>[]) (fun _ _=>True)_ Calls _ _(fun _ _ _=>I)Q4).
intros p a _ H s R M o fin k E Nt W;pose proof(Plain _ _ H s o fin k R M E Nt W).
destruct o as[[]|];cbn[left];lia. }
pose proof(exit_paid root start L C from_base available small Counts Fund Space extra extra r1 r3 r4 e Row1 Row3 Row4(Plain _ _ Qe))as Cap.
refine(YRt root start _ _ replay n Env _ Q);apply YTQ;intros q m In.
rewrite(proj2(heap_root_marks 0(exit_cost extra extra available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdnx.
Module Qdny.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import Qdmr.
Definition Yli9(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0%N|_=>extra end.
Section Step.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Definition YliA(price:mlstring->option N):=forall f ps p sh a,FLOOKUP Yh f=Some(ps,(p,sh)) ->price f=Some a ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=a+Yli9 r extra.
Lemma YliB price:YiD root start price ->YliA price.
Proof.
intros P f ps p sh a D A s r t k R M E Nt W.
exact(N.le_trans _ _ _(P _ _ _ _ _ D A _ _ _ _ R M E Nt W)(N.le_add_r _ _)).
Qed.
Definition fast_price(name:mlstring)(n:N)(price:mlstring->option N)(f:mlstring):=if bool_decide(f=name)then Some n else price f.
Lemma YliC price:YliA price ->forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Proof.
intros Env p s f args body ls rt a R M Cu Step(vs&_&L&_).
rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh a D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
End Step.
End Qdny.
Module Qdnz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import QbM QJ.
 
Definition ends(r:option(panSem.result 64)):bool:=match r with None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Definition pair_price:=(option N*N)%type.
Definition within(v:pair_price)(r:option(panSem.result 64))k:Prop:=if ends r then match fst v with Some n=>k<=n|None=>False end else k<=snd v.
Definition pair_at {F}(s:state 64 F)p v:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->within v r k.
 
Definition pair_budget {F}(valid:prog 64 ->state 64 F ->Prop)p v:=forall s:state 64 F,valid p s ->mapped s ->pair_at s p v.
Definition YliD {F}(valid:prog 64 ->state 64 F ->Prop):=forall p s q u,mapped s ->valid p s ->child_run p s q u ->valid q u.
Definition pay n(v:pair_price):pair_price:=(option_map(N.add n)(fst v),n+snd v).
Definition follow(v w:pair_price):pair_price:=match fst v with|Some n=>(option_map(N.add n)(fst w),N.max(snd v)(n+snd w))|None=>(None,snd v)end.
 
Fixpoint no_exit(p:prog 64):bool:=match p with|Seq a b|If _ a b=>no_exit a&&no_exit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_exit b|panLang.Return _|panLang.Break|panLang.Continue|While _ _|panLang.Call None _ _=>false|_=>true end.
Definition after(quiet:bool)(v w:pair_price):pair_price:=let o:=follow v w in(match fst o with Some n=>Some n|None=>if quiet then None else fst v end,snd o).
Definition choose(v w:pair_price):pair_price:=(match fst v,fst w with Some a,Some b=>Some(N.max a b)|Some a,None=>Some a|None,o=>o end,N.max(snd v)(snd w)).
 
Definition settle(v:pair_price):pair_price:=(fst v,N.max(snd v)(match fst v with Some n=>n|None=>0 end)).
Definition caught(v w:pair_price):pair_price:=choose(settle v)(option_map(N.add(snd v))(fst w),snd v+snd w).
Definition YliE {A B D}(f:A ->B ->D)(a:option A)(b:option B):option D:=match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.
Section Quote.
Variable marks:prog 64 ->option pair_price.
Variable callee:mlstring ->option pair_price.
Fixpoint pair_quote(p:prog 64):option pair_price:=match marks p with Some v=>Some v|None=>option_map(pay(YI p))(match p with|Dec _ _ _ b=>pair_quote b|Seq a b=>YliE(after(no_exit a))(pair_quote a)(pair_quote b)
|If _ a b=>YliE choose(pair_quote a)(pair_quote b)
|DecCall _ _ f _ b=>YliE(fun v w=>follow(settle v)w)(callee f)(pair_quote b)
|panLang.Call(Some(_,Some(_,(_,b))))f _=>YliE caught(callee f)(pair_quote b)
|panLang.Call _ f _=>option_map settle(callee f)
|While _ _=>None|Raise _ _=>Some(None,0)
|_=>Some(Some 0,0)end)end.
Fixpoint pair_checks {F}(valid:prog 64 ->state 64 F ->Prop)(p:prog 64):Prop:=match marks p with Some v=>pair_budget valid p v|None=>match p with|Seq a b|If _ a b=>pair_checks valid a/\pair_checks valid b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>pair_checks valid b|_=>True end end.
End Quote.
Definition pair_env {F}(valid:prog 64 ->state 64 F ->Prop)(callee:mlstring ->option pair_price):=forall name args p sh v,FLOOKUP Yh name=Some(args,(p,sh)) ->callee name=Some v ->pair_budget valid p v.
Lemma YliF n v r k:within v r k ->within(pay n v)r(n+k).
Proof. unfold within,pay;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YliG v w r k:ends r=false ->within v r k ->within(follow v w)r k.
Proof. unfold within,follow;intros ->;destruct(fst v);cbn;lia. Qed.
Lemma YliH v w r0 r j h:ends r0=true ->within v r0 j ->within w r h ->within(follow v w)r(j+h).
Proof. unfold within,follow;intros ->;destruct(fst v);[|intros[]];destruct(ends r),(fst w);cbn;lia. Qed.
Lemma YliI q v w r k:within(follow v w)r k ->within(after q v w)r k.
Proof. unfold within,after;destruct(ends r),(fst(follow v w));cbn;tauto. Qed.
Lemma YliJ v w r k:ends r=true ->within v r k ->within(after false v w)r k.
Proof. unfold within,after,follow;intros ->;destruct(fst v),(fst w);cbn;try lia;tauto. Qed.
Lemma YliK v w r k:within v r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YliL v w r k:within w r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YliM v r k:within v r k ->within(settle v)r k.
Proof. unfold within,settle;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YliN v r0 r k:within v r0 k ->ends r=false ->within(settle v)r k.
Proof. unfold within,settle;intros H ->;revert H;destruct(ends r0),(fst v);cbn;lia. Qed.
Lemma YliO v r0 r k:within v r0 k ->ends r0=true ->ends r=true ->within(settle v)r k.
Proof. unfold within,settle;intros H E1 E2;rewrite E1 in H;rewrite E2;exact H. Qed.
Lemma YliP v w r k:within(settle v)r k ->within(caught v w)r k.
Proof. exact(YliK _ _ r k). Qed.
Lemma YliQ v w r0 r j h:ends r0=false ->within v r0 j ->within w r h ->within(caught v w)r(j+h).
Proof.
intros E V W;unfold caught;apply YliL;unfold within in*;rewrite E in V;destruct(ends r);cbn[fst snd];[destruct(fst w);cbn;[lia|contradiction]|lia].
Qed.
Lemma YliR n v r:ends r=false ->within(pay n v)r(n+0).
Proof. unfold within,pay;intros ->;cbn;lia. Qed.
Lemma pay_eq n v r h k:within v r h ->Some(n+h)=Some k ->within(pay n v)r k.
Proof. intros V[= <-];exact(YliF n v r h V). Qed.
Lemma YliS n v r h k:within v r h ->Some(n+(h+0))=Some k ->within(pay n v)r k.
Proof. rewrite N.add_0_r;exact(pay_eq n v r h k). Qed.
Lemma YliT n v r k:ends r=false ->Some(n+0)=Some k ->within(pay n v)r k.
Proof. intros B[= <-];exact(YliR n v r B). Qed.
Ltac fail_case W E:=injection E as<- _;refine(YliT _ _ _ _ _ W);reflexivity.
Ltac paid_by W:=first[refine(pay_eq _ _ _ _ _ _ W)|refine(YliS _ _ _ _ _ _ W)].
Local Opaque Yh evaluate source_work.
Lemma YliU {F} p:no_exit p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(Some r,t) ->ends(Some r)=false.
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
Ltac call_done E W X:=injection E as<- _;paid_by W;rewrite ?N.add_0_r;first[apply YliP|idtac];first[apply YliM;exact X|refine(YliN _ _ _ _ X _);reflexivity|refine(YliO _ _ _ _ X _ _);reflexivity].
Theorem YliV {F}(valid:prog 64 ->state 64 F ->Prop)marks callee:YliD valid ->pair_env valid callee ->forall p v,pair_checks marks valid p ->pair_quote marks callee p=Some v ->pair_budget valid p v.
Proof.
intros down prices;fix IH 1;intros p v checked Q s V M r t k E good W.
destruct(marks p)as[m0|]eqn:Mk.
{ assert(m0=v)by(destruct p;cbn[pair_quote]in Q;rewrite Mk in Q;congruence);subst m0.
assert(B:pair_budget valid p v)by(destruct p;cbn[pair_checks]in checked;rewrite Mk in checked;exact checked).
exact(B s V M r t k E good W). }
assert(step:forall q u,child_run p s q u ->valid q u)by(intros q u;exact(down p s q u M V)).
pose proof W as full;rewrite Ya7 in W.
destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[pair_quote]in Q;rewrite Mk in Q;cbn[pair_checks]in checked;rewrite Mk in checked;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection Q as<-;cbn in W;injection W as<-;unfold within,pay;cbn;destruct(ends r);lia].
- destruct(pair_quote marks callee p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
destruct(eval s e)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[fail_case W E].
rewrite<-?Ya7 in W.
match type of W with context[source_work _ _ ?entry]=>destruct(YaL YI p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry(step _ _(dec_run _ _ _ _ _ _ Val(proj1(bool_decide_spec _)Sh)))M _ _ j B good J)as X end.
exact(pay_eq _ _ _ _ _ X W).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L good J)as X;paid_by W.
destruct(ends(Some z))eqn:N;[|exact(YliI _ _ _ _ _(YliG _ _ _ _ N X))].
destruct(no_exit p1)eqn:Ne;[pose proof(YliU _ Ne _ _ _ L);congruence|exact(YliJ _ _ _ _ N X)].
+destruct(YaL YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L ltac:(discriminate)J)as X.
pose proof(IH _ _ right B u(step _ _(seq_right_run _ _ _ _ L))(YQ _ _ _ _ L M)_ _ _ E good H)as Y.
paid_by W;exact(YliI _ _ _ _ _(YliH _ _ None _ _ _ eq_refl X Y)).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(eval s e)as[[[w]|fs|nm fs]|]eqn:Val;try solve[fail_case W E].
pose proof(step _ _(branch_run _ p1 p2 s w Val))as Branch.
destruct(negb _);rewrite<-?Ya7 in W;match type of E with evaluate(?q,_)=_=>destruct(YaL YI q s)as[j J];rewrite J in W end;paid_by W;
[exact(YliK _ _ _ _(IH _ _ left A s Branch M _ _ _ E good J))|exact(YliL _ _ _ _(IH _ _ right B s Branch M _ _ _ E good J))].
- discriminate Q.
- unfold YhX in W;destruct(callee f)as[a|]eqn:A;destruct kind as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(pair_quote marks callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yh f)as[[ps[body ret]]|]eqn:L;[|fail_case W E];destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[call_done E W X].
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x end end;call_done E W X].
destruct(bool_decide(m=tag))eqn:Tag;[destruct(FLOOKUP(eshapes s)m)as[sx|]eqn:Shape;[destruct(bool_decide(shape_of v=sx)&&is_valid_value s Local var v)eqn:Valid|]|];try solve[call_done E W X].
apply bool_decide_spec in Tag;subst m;apply Bool.andb_true_iff in Valid as(Sh&Valid);apply bool_decide_spec in Sh.
match type of W with context[source_work _ h ?entry]=>destruct(YaL YI h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply handler_run;eassumption)mid _ _ _ E good H)as Y end.
paid_by W;exact(YliQ _ _(Some(Exception tag v))_ _ _ eq_refl X Y).
- unfold YhX in W;destruct(callee f)as[a|]eqn:A,(pair_quote marks callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yh f)as[[ps[body ret]]|]eqn:L;[|fail_case W E].
destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YliG;[reflexivity|first[apply YliM;exact X|refine(YliN _ _ _ _ X _);reflexivity]]].
match type of E with context[if ?c then _ else _]=>destruct c eqn:Fit end;[|injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YliG;[reflexivity|refine(YliN _ _ _ _ X _);reflexivity]].
apply Bool.andb_true_iff in Fit as(Fit1&Fit2);apply bool_decide_spec in Fit1,Fit2.
match type of W with context[source_work _ p ?entry]=>destruct(YaL YI p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[r1 u1]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply continuation_run;eassumption)mid _ _ _ T good H)as Y end.
paid_by W;exact(YliH _ _(Some(panSem.Return v))_ _ _ eq_refl(YliM _ _ _ X)Y).
- injection Q as<-;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;fail_case W E.
Qed.
Lemma YliW {F}root(start:state 64 F):YliD(reached root start).
Proof. intros p s q u _;exact(reached_child root start p s q u). Qed.
 
Lemma YliX {F}root(start:state 64 F)p n:Yb2 root start p n ->pair_budget(reached root start)p(Some n,n).
Proof. intros B s At M r t k E Nt W;pose proof(B s r t k At M E Nt W);unfold within;destruct(ends r);exact H. Qed.
End Qdnz.
Module Qdo0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRx QdRw QdRy QeO Qfg.
Import panProps.
Import QdRz QcS QkE QdIv QGg QdS4 QdYV.
Import QdP QcA QbR QdYW.
Import extra.
Import list.
Import Qw9 QoQ QQ QaN QaB QbSk QZ QbSi QbSj QbSl QdnN.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Lemma YliY:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)).
Proof. Local Transparent Yh. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Definition clear_cost:N:=Eval vm_compute in YI YlhA+scan_steps 36 65 32.
Lemma YliZ g n k:Yji g(Some n)=Some k ->k=g+n.
Proof. intros[= <-];reflexivity. Qed.
Lemma Ylia {F}(s:state 64 F):mapped s ->upto s YlhA clear_cost.
Proof.
intros M r t k E Nt W;change clear_cost with(YI YlhA+scan_steps 36 65 32).
rewrite Ya7 in W;unfold YlhA in W,E;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of W with Yji ?g _=_=>change g with(YI YlhA)in W end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|apply YliZ in W;subst k;lia].
rewrite(proj1 M)in W,E;unfold lookup_code in W,E;rewrite YliY in W,E.
destruct(andb _ _)eqn:OK;[|apply YliZ in W;subst k;lia].
destruct(clock s=?0);[apply YliZ in W;subst k;lia|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?b,?entry)]=>destruct(evaluate(b,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI b entry)as[j J];rewrite J in W;assert(N0:Ya entry(strlit "n")(n2w 32))end.
{ apply andb_true_iff in OK as(_&OK);unfold YlhA in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Op _ _))as[a|]in Args;[|discriminate Args].
change(Some[a;ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "dst",a) |+ (strlit "n",ValWord(n2w 32)))(strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of N0 with Ya ?entry _ _=>pose proof(YkPg entry(n2w 32)(M:mapped entry)N0 ltac:(vm_compute;reflexivity)_ _ _ R ok J)as X end;change(w2n(n2w 32:word 64))with 32 in X.
destruct res as[[]|];cbn beta iota in W;first[apply(YliZ _(j+0))in W|apply YliZ in W];subst k;lia.
Qed.
Definition Ylib:N:=Eval vm_compute in 1+(plain(Ylh5 "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlhB "f1" Yl5b 32+plain balance_rest))))))).
Definition Ylic:N:=Eval vm_compute in worth(Qtb.region_quote(Ylh8 None(Some Ylib))no_loops(YaW capped_prices)nonce_rest).
Definition Ylid:N:=Eval vm_compute in 1+(plain(Ylh5 "f0" 8[panLang.Const(n2w 21)])+(YI(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YI(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlhB "f0" nonce_step 8+Ylic))))).
Lemma Ylie:Ylib=1+(plain(Ylh5 "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlhB "f1" Yl5b 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl Ylib). Qed.
Lemma Ylif:Ylid=1+(plain(Ylh5 "f0" 8[panLang.Const(n2w 21)])+(YI(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YI(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlhB "f0" nonce_step 8+Ylic))))).
Proof. vm_cast_no_check(eq_refl Ylid). Qed.
Local Opaque quote plain.
Theorem Ylig {F}:@Yci F YI(part "f1")Ylib.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite Ylie;fold(upto s(Seq(Ylh5 "f1" 32[panLang.Const(n2w 22)])(Seq YlhA(Seq restart(Seq(length_loop "f1" Yl5b)balance_rest))))(1+(plain(Ylh5 "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlhB "f1" Yl5b 32+plain balance_rest))))))))).
apply Ylh3;[apply Ylh1;[apply quoted,YP0;vm_compute;discriminate|exact M]|intros u E;destruct(Ykcq "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply Ylh3;[exact(Ylia s M)|intros u Z].
pose proof(YQ _ _ _ _ Z M)as Mu.
pose proof(Ylh6 "f1" 32 s u(YeJ(strlit "f1")(YlhA,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply Ylh3;[apply Ylh1;[apply quoted,YP0;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcY _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply Ylh3.
- refine(Ylh7 "f1" Yl5b 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(Ylh6 "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply Ylh1;[apply quoted,YP0;vm_compute;discriminate|exact(YQ _ _ _ _ L Mu)].
Qed.
Lemma Ylih {F}:@Yci F YI nonce_rest Ylic.
Proof.
refine(YlhI None(Some Ylib)nonce_rest Ylic _ _ _).
- assert(R:Qtb.marked_regions(Ylh8 None(Some Ylib))nonce_rest=[(part "f1",Ylib)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact Ylig.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem Ylii {F}:@Yci F YI(part "f0")Ylid.
Proof.
intros s r t k M;revert r t k;rewrite Y50.
rewrite Ylif;refine(_:upto s _ _).
apply Ylh3;[apply Ylh1;[apply quoted,YP0;vm_compute;discriminate|exact M]|intros u E;destruct(Ykcq "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply Ylh2;intros v V;cbn[eval]in V;injection V as<-.
apply Ylh2;intros v V;cbn[eval]in V;injection V as<-.
apply Ylh3.
- refine(Ylh7 "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(Ylh6 "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply Ylh1;[exact Ylih|exact(YQ _ _ _ _ L M)].
Qed.
 
Definition Ylij:prog 64:=match YgHl with Seq g _=>g|_=>panLang.Skip end.
Example rest_shape:YgHl=Seq Ylij(part "f0").
Proof. vm_compute;reflexivity. Qed.
Definition Ylik:N:=Eval vm_compute in 1+(worth(quote Ylij)+Ylid).
Print Ylik.
Theorem rest_price {F}(s:state 64 F):mapped s ->upto s YgHl Ylik.
Proof.
intro M;rewrite rest_shape;assert(P:Ylik=1+(plain Ylij+Ylid))by(vm_compute;reflexivity).
rewrite P.
apply Ylh3;[apply Ylh1;[apply quoted,YP0;vm_compute;discriminate|exact M]|intros u E].
apply Ylh1;[exact Ylii|exact(YQ _ _ _ _ E M)].
Qed.
End Qdo0.
Module Qdo1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qa0X Q78 Qa0Z QZ QaG QaL QfT QbJ Qa0K Qa5.
Import option.
Import QwB Qah QcD Qa0M Q4d QVZ Qa0e Qa0g QfN.
Local Opaque Yh evaluate YaAd.
Open Scope N_scope.
 
Inductive laid {F}(original t:state 64 F)arr(p:word 64)(size:N):N ->N ->nat ->Prop:=
|laid_end i:laid original t arr p size i size O|laid_item i off len enc n:descriptor t arr(n2w i)(p+n2w off)%w len ->YaBI original(p+n2w off)%w enc len ->off+YaBK enc<=size ->0<w2n len ->off+w2n len<=size ->laid original t arr p size(i+1)(off+w2n len)n ->laid original t arr p size i off(Datatypes.S n).
Lemma Ylil(arr:word 64)i:w2n arr+(i+1)*16<=dimword 64 ->w2n(Yng arr(n2w i))=w2n arr+i*16/\w2n(Yng arr(n2w i)+n2w 8)%w=w2n arr+i*16+8.
Proof.
intro Space;split.
- rewrite(proj1(YzD arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity.
- rewrite(proj2(YzD arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem Ylim {F} (s t:state 64 F)arr i p off len:code s=Yh ->YaAj s(p+off)%w len ->Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "p")p ->Ya s(strlit "off")off ->evaluate(YaAg,s)=(None,t) ->descriptor t arr(n2w i) (p+off)%w len/\ Ya t(strlit "off") (off+len)%w/\
Ya t(strlit "i") (n2w i+n2w 1)%w/\ globals t=globals s/\
(forall a,a<>Yng arr(n2w i) ->a<>(Yng arr(n2w i)+n2w 8)%w ->memory t a=memory s a).
Proof.
intros C Read A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked")
[Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YaAd,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ya7p _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(YaAi _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(YaAd,?u)]=>set(entry:=u)in*end.
destruct(evaluate(YaAd,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yy in MG;injection MG as Mem Glob.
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
Theorem Ylin {F} (original:state 64 F)p size off n:item_layout original p size off n ->forall(s:state 64 F)arr i count hi,code s=Yh ->YPh original s hi ->w2n p+size<=hi ->hi<dimword 64 ->hi<=w2n arr ->w2n arr+count*16<=dimword 64 ->i+N.of_nat n=count ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w count) ->checks s YaBd(fun t=>laid original t arr p size i off n/\ YPh original t hi/\ globals t=globals s/\
forall j a l,j<i ->descriptor s arr(n2w j)a l ->descriptor t arr(n2w j)a l) (fun _=>False).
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
destruct(Ylim(dec_clock s)u arr i p(n2w off)len C Ready A I P O Step)as(Next&O' &I' &Globals&Other).
assert(Keep:YPh original u hi)by(apply(YaBf original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key YaAg=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Fm;exact(Ybi key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Rows&Final&Gl&Held);split;[|split;[exact Final|split;[exact(eq_trans Gl Globals)|]]].
+exact(laid_item original t arr p size i off len enc n(Held i _ _ ltac:(lia)Next)Seen Head Pos Fit Rows).
+intros j a l Lt Row;apply(Held j a l ltac:(lia));destruct Row as(R1&R2).
destruct(Ylil arr i ltac:(lia))as(V1&V2),(Ylil arr j ltac:(lia))as(V3&V4).
split;(rewrite Other;[first[exact R1|exact R2]|intro Eq;apply(f_equal w2n)in Eq;rewrite ?V1,?V2,?V3,?V4 in Eq;lia..]).
Qed.
End Qdo1.
Module Qdo2.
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
Import QaWH Qhi Qa7e QfN QwB Q4d QrU Qay QJO QVZ Qau Qad QQ QU Qaw QaY QaO QN QT QdU QEi Qdo1.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").
Lemma Ylio {F}(original t u:state 64 F)arr p size i off n:laid original t arr p size i off n ->memory u=memory t ->laid original u arr p size i off n.
Proof.
induction 1 as[|i off len enc n D O H P B L IH];intro E;[constructor|].
refine(laid_item original u arr p size i off len enc n _ O H P B(IH E)).
unfold descriptor in*;rewrite E;exact D.
Qed.
Theorem Ylip {F}(s t:state 64 F)hp fp sp p rem out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->evaluate(Yi guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count n,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count=N.of_nat n/\
laid(dec_clock s)t hp p(w2n rem)0 0 n/\YPh(dec_clock s)t(w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YbBF s t hp fp sp out Map Arena Ord Run)as(count&Result&CountBound&_).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yi in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&number&counted&u&Args&Look&Check&Allocate& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as<-.
rewrite(proj1 Map)in Look.
destruct(Ycnk(dec_clock s)counted hp fp sp p rem pc ls sh number
Map Arena Ord Bound Look Check)as(n& -> &Layout&Small).
set(size:=n2w(N.of_nat n):word 64)in*.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QrU.framed s e hp fp sp)by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YaFD _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)as(Mapped&_&Pointer&Below&_).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ybb _ _ _ _ _ _ _ _ Allocate)as(ws&b&l&rt&val&allocated&y&Bytes&Lookup&Alloc&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as<-.
assert(C:code start=Yh)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YzZ _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)as(-> &Room&_&_&Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&finish& [= <-] &End& ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq YaBd(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)=
(Some(panSem.Return out),finish))in End.
destruct(Ydv _ _ _ _ _(YaCo _ YaAg eq_refl)End)as(last&Loop&Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybi array_key YaBd eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybi count_key YaBd eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(Yt3 _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YPh(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
destruct Below as(D&B&Low).
pose proof Ord as(_&Up&Floor&_).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room
by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yab hp(n2w(w2n size*16))));lia. }
pose proof(Ylin(dec_clock s)p(w2n rem)0 n Layout
entry hp 0(N.of_nat n) (w2n p+w2n rem)Code Mem(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own&Kept&_).
exists size,n;split;[exact Result|split;[exact Size|]].
pose proof(YbVT _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
pose proof(f_equal(@memaddrs _ _)Same:memaddrs finish=memaddrs last)as LastDomain.
pose proof(f_equal(@be _ _)Same:be finish=be last)as LastBe.
split;[refine(Ylio _ last _ hp p _ _ _ _ Own _);exact LastMemory|].
destruct Kept as(K1&K2&K3);split;[exact(eq_trans LastDomain K1)|split;[exact(eq_trans LastBe K2)|]].
intros a In;change(memory finish a=memory(dec_clock s)a);rewrite LastMemory;exact(K3 a In).
Qed.
End Qdo2.
Module Qdo3.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qoe Qwx QcB QbM Qw9 QdIs QdYP QdYS QdYU.
Import IRBackCapDecoderItems(YkRb).
Open Scope N_scope.
Local Opaque evaluate Yh source_work affine_prices.
 
Lemma Yliq p b:Ypd p 0 b<=b.
Proof. unfold Ypd,YkRN,YPB,Yje,YcR,wrap in*;lia. Qed.
Lemma Ylir(p n:word 64)k:k<=count_steps(Ypd(w2n p)0(w2n n)) ->k<=count_steps(w2n n).
Proof. pose proof(Yliq(w2n p)(w2n n));unfold count_steps,count_rate;lia. Qed.
Definition Ylis(f n:word 64):N:=if decide(f=n2w 0)then 0 else count_steps(w2n n).
Definition item_paid:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\
forall f a n t w' k,k<=1000+Ylis f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition Ylit:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\
forall f a n t w' k,k<=1100+Ylis f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition Yliu:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\
forall a n w' k,k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygf,priced,item_paid].
Lemma Yliv n:Ylis(n2w 0)n=0.
Proof. unfold Ylis;destruct(decide _);congruence. Qed.
Lemma Yliw n:Ylis(n2w 1)n=count_steps(w2n n).
Proof. unfold Ylis;destruct(decide _)as[E|];[apply(f_equal w2n)in E;vm_compute in E;discriminate E|reflexivity]. Qed.
Section Spans.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_known:FLOOKUP Yh(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem Ylix:spec_ok(strlit "rlp_item")item_paid.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_known eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try solve[apply Hx].
all:try solve[tests;numbers;lia].
all:try solve[apply Hr;first[rewrite Yliv|rewrite Yliw];try match goal with K:_<=count_steps _|-_=>apply Ylir in K end;lia].
Qed.
Lemma Yliy:FLOOKUP Yh(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YeQE:specs:=[(strlit "rlp_item",item_paid);(strlit "rlp_fail",fails 10)].
Lemma Yliz:@specs_ok F YeQE.
Proof. apply specs_cons;[exact Ylix|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Theorem Ylj0:spec_ok(strlit "rlp_decode_fully")Ylit.
Proof.
apply(body_ok F YeQE 60 _ _ _ _ _ Yliz Yliy eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_decode_fully;open_step;unfold YeQE;look;unfold after in*;try solve[apply Hx].
all:match goal with|-context[EL ?i ?l]=>match l with context[_::_::_::?x::_]=>replace(EL i l)with x by reflexivity end end;cbn beta iota.
all:repeat split;intros;try solve[apply Hx].
all:apply Hr;lia.
Qed.
Lemma Ylj1:FLOOKUP Yh(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition going(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n i<=w2n count/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem Ylj2:spec_ok(strlit "rlp_list_to_slices")Yliu.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)Ylj1 eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=Ypd _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>apply Ylir in K;apply(Yfm(going n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|lia]. }
intros l u c(o&i&arr&q& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;lia].
all:match goal with|-context[going ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YkRY;pose proof(Ymh n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
 
Lemma run_paid f Sp ps body sh(s t:state 64 F)vs v k(Q:panSem.v 64 ->N ->Prop):spec_ok f Sp ->FLOOKUP Yh f=Some(ps,(body,sh)) ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->(forall w,Sp vs w(fun _=>True)(fun v _ k=>Q v k)) ->evaluate(body,s)=(Some(panSem.Return v),t) ->source_work YI body s=Some k ->Q v k.
Proof.
intros Ok D M L Sh H E W.
destruct(Ok _ _ _ D s{|wm:=memory s;wg:=FLOOKUP(globals s)|}vs _ _ M(YJf _ s)L Sh(H _)_ _ _ E ltac:(discriminate)W)as(w' &_&R);exact R.
Qed.
End Spans.
End Qdo3.
Module Qdo4.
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
Import QT QN QU Qwx Qa0N Qa0K Qa0J Qa0M Qpb.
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
Import QT QN QU Qwx Qa0N Qa0K Qa0J Qa0M Qpb Q4d Qa0b Qa0a.
Import Qa0a Qa0e Qa0c QVZ Qa0L.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Ltac descend:=cbv beta;lazymatch goal with| |- checks _(panLang.Seq _ _)_ _=>apply Ya7y;descend| |- checks _(panLang.If _ _ _)_ _=>apply Ya7z;[intros ? ? ?|intro];descend| |- checks _(panLang.Dec _ _ _ _)_ _=>apply Ya83;intros ? ?;descend| |- checks _(panLang.DecCall _ _ _ _ _)_ _=>apply Ya84;intros ? ? ?;descend| |- checks _(panLang.Call _ _ _)_ _=>first[apply Ya81;cbn[set_var set_locals code]in*;congruence|apply YaAl;intros ? ?;descend]
| |- checks _ panLang.Skip _ _=>apply Ya80;descend| |- checks _(panLang.Return _)_ _=>apply Ya82;intros result Val end.
Lemma Ylj3 {F}(s:state 64 F)c es f r:eval s(panLang.RStruct(panLang.Const c::es))=Some(panSem.RStruct(ValWord f::r)) ->c=f.
Proof. cbn[eval extra.OPT_MMAP];destruct(extra.OPT_MMAP _ _);[|discriminate];intros[= ->_];reflexivity. Qed.
Lemma Ylj4 {F}(s:state 64 F)e0 e1 e2 e3 f a n t:eval s(panLang.RStruct[e0;e1;e2;e3])=Some(panSem.RStruct[f;a;n;t]) ->eval s e2=Some n.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e0),(eval s e1),(eval s e2),(eval s e3);cbn;try discriminate;intros[= -> -> -> ->];reflexivity.
Qed.
Lemma one_nonzero:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.
Lemma Ylj5 {F}(s:state 64 F)e n:eval s e=Some(ValWord n) ->eval s(panLang.Cmp asm.NotLower(panLang.Const(n2w 55))e)=Some(ValWord(n2w 0)) ->w2n n<=55 ->False.
Proof.
intros V G Le;cbn[eval]in G;rewrite V in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 55:word 64))with 55 in G.
destruct(55<?w2n n)eqn:Q;[apply N.ltb_lt in Q;lia|change(Some(ValWord(n2w 1:word 64))=Some(ValWord(n2w 0)))in G;exact(one_nonzero(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 1 end)G))].
Qed.
Definition Ylj6 b(v:panSem.v 64):Prop:=forall f a n t,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->exists len,YaAu b=Some len/\w2n len<=1+w2n n.
Lemma Ylj7 {F}(s:state 64 F)p b:code s=Yh ->Ya s(strlit "p")p ->prefix_byte s p b ->checks s(Yi guestFn_rlp_item)(fun _=>False)(Ylj6 b).
Proof.
intros C P Pre;pose proof(YaAy _ _ _ P Pre)as B.
unfold Yi;cbn[guestFn_rlp_item body];descend.
all:intros f a n t ->Tag Small.
all:pose proof(Ylj3 _ _ _ _ _ Val)as Hf;rewrite Tag in Hf;try(destruct(one_nonzero Hf)).
all:clear Hf;pose proof(Ylj4 _ _ _ _ _ _ _ _ _ Val)as Vn;clear Val.
all:short_guards B;unfold YaAu.
all:cbn[word_cmp]in*;repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y)|-_=>injection G as G end;repeat match goal with G:(if _ then n2w 1 else n2w 0) = ?w|- _=>is_var w;subst w end.
all:destruct(b<+n2w 128)%w eqn:C1;try congruence;try destruct(n2w 183<+b)%w eqn:C2;cbn[negb]in*;try congruence.
all:try solve[cbn in Vn;injection Vn as<-;exists(n2w 1);split;[reflexivity|vm_compute;discriminate]].
all:try solve[exfalso;match goal with G:eval ?u(panLang.Cmp _(panLang.Const(n2w 55))_)=_|-_=>exact(Ylj5 u _ _ Vn G Small)end].
all:eexists;split;[reflexivity|].
all:match goal with G:eval _(Op Sub _)=Some ?v|-_=>cbn[eval extra.OPT_MMAP set_var set_locals locals]in G,Vn;rewrite !FLOOKUP_UPDATE in G,Vn;change(Some(ValWord(b-n2w 128)%w)=Some v)in G;injection G as<-;change(Some(ValWord(b-n2w 128)%w)=Some(ValWord n))in Vn;injection Vn as<- end.
all:unfold word_add;rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|];change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Local Transparent Yh.
Lemma item_known:FLOOKUP Yh(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
 
Theorem Ylj8 {F}(s u:state 64 F)p enc len f a n t v:code s=Yh ->Ya s(strlit "p")p ->YaBI s p enc len ->evaluate(Yi guestFn_rlp_item,s)=(Some(panSem.Return v),u) ->v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n.
Proof.
intros C P Obs E V Tag Small.
destruct enc as[b|b width bs];cbn[YaBI]in Obs.
- destruct Obs as(Pre&Sh);destruct(Ylj7 s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&Le);rewrite Sh in S1;injection S1 as<-;exact Le.
- destruct Obs as(Pre&Wd&_);exfalso;destruct(Ylj7 s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&_).
unfold YaAu,YaBB in*;repeat match type of S1 with context[if ?c then _ else _]=>destruct c end;congruence.
Qed.
End Qdo4.
Module Qdo5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRx QdRw QdRy QeO Qfg.
Import panProps.
Import QdRz QcS QkE QdIv QGg QdS4 QdYV.
Import QdP QcA QbR QdYW.
Import extra.
Import list.
Import Qw9 QoQ QQ QaN QaB QbSk QZ QbSi QbSj QbSl QdnN Qdo0 QE5 QnY QdP QcJ QaO QdRf Qaa QJ.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition YZs {F}(s:state 64 F)f g a n t:=FLOOKUP(locals s)(strlit f)=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord t]).
Lemma Ylj9(g:word 64):(if negb(bool_decide(g=n2w 0))then n2w 1 else n2w 0)=(n2w 0:word 64) ->g=n2w 0.
Proof. destruct(bool_decide(g=n2w 0))eqn:D;[intros _;apply bool_decide_spec in D;exact D|cbn[negb];intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E]. Qed.
Lemma YljA {F}(s u:state 64 F)g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:code s=Yh ->YZs s "f0" g0 a0 n0 t0 ->YZs s "f1" g1 a1 n1 t1 ->YZs s "f2" g2 a2 n2 t2 ->YZs s "f3" g3 a3 n3 t3 ->evaluate(Ylij,s)=(None,u) ->u=s/\g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0.
Proof.
intros C F0 F1 F2 F3 E.
change Ylij with(panLang.If(Cmp asm.NotEqual(Op asm.Or[RField 0(Var Local(strlit "f0"));RField 0(Var Local(strlit "f1"));RField 0(Var Local(strlit "f2"));RField 0(Var Local(strlit "f3"))])(panLang.Const(n2w 0)))
(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip:prog 64)in E.
destruct(YeVU _ _ _ _ C E)as(-> &G);split;[reflexivity|].
unfold YZs in*;cbn[eval extra.OPT_MMAP]in G;rewrite F0,F1,F2,F3 in G.
change(Some(ValWord(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
assert(Z:(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0)by exact(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 0 end)G).
apply Ylj9 in Z.
apply YaSg in Z as(Z0&Z);apply YaSg in Z as(Z1&Z);apply YaSg in Z as(Z2&Z);apply YaSg in Z as(Z3&_);auto.
Qed.
Lemma YljB {F}(s t:state 64 F)off f absent c g a n x:code s=Yh ->YZs s f g a n x ->evaluate(YgHp off(strlit f)absent c,s)=(None,t) ->w2n n<=32.
Proof.
intros C Fd E;unfold YgHp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Vn:eval s(RField 2(Var Local(strlit f)))=Some(ValWord n))by(cbn[eval];rewrite Fd;reflexivity).
assert(G1:w=if bool_decide(n=n2w 0)then n2w 1 else n2w 0).
{ cbn[eval]in G,Vn;rewrite Vn in G;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
exact(eq_sym(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>w end)G)). }
destruct(bool_decide(n=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst n;vm_compute;discriminate|subst w].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with(negb(bool_decide((n2w 0:word 64)=n2w 0)))in E;rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(?q,s)]=>destruct(evaluate(q,s))as[[r|]u]eqn:Q end;[discriminate E|].
destruct(YeVU _ _ _ _ C Q)as(_&G2).
cbn[eval]in G2,Vn;rewrite Vn in G2;change(Some(ValWord(if negb(bool_decide(n=n2w 32))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(n=n2w 32))eqn:Y;[apply bool_decide_spec in Y;subst n;vm_compute;discriminate|].
pose proof(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w2n w|_=>0 end)G2)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Definition YljC:=map strlit["f1";"f2";"f3"].
Example to_f1:prefix_target(starts "f1")YljC(part "f0")=Some(part "f1").
Proof. vm_compute;reflexivity. Qed.
Example to_f2:prefix_target YgHs(map strlit["f2";"f3"])(part "f1")=Some YgHr.
Proof. vm_compute;reflexivity. Qed.
Example guard_ends:falls_through Ylij=true/\falls_through(Ylh5 "f0" 8[panLang.Const(n2w 21)])=true/\falls_through(Ylh5 "f1" 32[panLang.Const(n2w 22)])=true.
Proof. vm_compute;repeat split. Qed.
Lemma YljD {F}(s:state 64 F)f cap g a n x:YZs s f g a n x ->length_ok f cap s ->w2n n<=cap.
Proof. intros Fd Ok;apply Ok;unfold Ylh4;cbn[eval];rewrite Fd;reflexivity. Qed.
Theorem YljE {F}(s t:state 64 F)out g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:mapped s ->YZs s "f0" g0 a0 n0 t0 ->YZs s "f1" g1 a1 n1 t1 ->YZs s "f2" g2 a2 n2 t2 ->YZs s "f3" g3 a3 n3 t3 ->evaluate(YgHl,s)=(Some(panSem.Return out),t) ->
(g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0) /\w2n n0<=8/\w2n n1<=32/\w2n n2<=32/\w2n n3<=32.
Proof.
intros M F0 F1 F2 F3 E;destruct guard_ends as(E0&E1&E2);rewrite rest_shape in E.
destruct(YaD _ _ _ _ _ E0 E)as(u&Gd&Part0).
destruct(YljA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 M)F0 F1 F2 F3 Gd)as(-> &Tags);split;[exact Tags|].
pose proof Part0 as Sites;rewrite Y50 in Sites.
destruct(YaD _ _ _ _ _ E1 Sites)as(u&L0&_).
destruct(Ykcq "f0" 8 _ s u ltac:(reflexivity)M L0)as(-> &Ok0).
split;[exact(YljD _ _ _ _ _ _ _ F0 Ok0)|].
destruct(YgK _ _ _ _ to_f1 _ _ _ _ _(reached_root _ s)Part0)as(v&last&_&Rv&Kv&Part1).
pose proof(QdRf.path_mapped _ _ _ _ M Rv)as Mv.
assert(V1:YZs v "f1" g1 a1 n1 t1)by(unfold YZs;rewrite Kv;[exact F1|cbn;auto]).
assert(V2:YZs v "f2" g2 a2 n2 t2)by(unfold YZs;rewrite Kv;[exact F2|cbn;auto]).
assert(V3:YZs v "f3" g3 a3 n3 t3)by(unfold YZs;rewrite Kv;[exact F3|cbn;auto]).
pose proof Part1 as Sites1;rewrite balance_shape in Sites1.
destruct(YaD _ _ _ _ _ E2 Sites1)as(u&L1&_).
destruct(Ykcq "f1" 32 _ v u ltac:(reflexivity)Mv L1)as(-> &Ok1).
split;[exact(YljD _ _ _ _ _ _ _ V1 Ok1)|].
destruct(YgK _ _ _ _ to_f2 _ _ _ _ _(reached_root _ v)Part1)as(z&lz&_&Rz&Kz&Tail).
pose proof(QdRf.path_mapped _ _ _ _ Mv Rz)as Mz.
assert(Z2:YZs z "f2" g2 a2 n2 t2)by(unfold YZs;rewrite Kz;[exact V2|cbn;auto]).
assert(Z3:YZs z "f3" g3 a3 n3 t3)by(unfold YZs;rewrite Kz;[exact V3|cbn;auto]).
unfold YgHr in Tail.
destruct(YaD(YgHp 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&D2&Rest).
destruct(YaD(YgHp 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&D3&_).
split;[exact(YljB _ _ _ _ _ _ _ _ _ _(proj1 Mz)Z2 D2)|].
pose proof(YQ _ _ _ _ D2 Mz)as Mx.
refine(YljB x _ _ _ _ _ g3 a3 n3 t3(proj1 Mx)_ D3).
unfold YZs;rewrite(QaO.Ybi(strlit "f3")(YgHp 40(strlit "f2")(strlit "empty_trie_root")23)eq_refl _ _ _ D2 Logic.I);exact Z3.
Qed.
End Qdo5.
Module Qdo6.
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
Import Qa0b Qa0a QaWI QaWE QwB Qa7e Qhi QrU QzH Qpc QyF Qa1C Qau Qad QQ QN QT QaY Qaw QU QaC Qay QVZ QaO QbSh.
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
Import QaWH Qhi Qa7e QfN QwB Q4d QrU Qay QJO QVZ Qau Qad QQ QU Qaw QaY QaO QN QT QdU QEi.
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
Import Qa0a QwB QQ QY QcX QU Qg5 QbSi QaWE QbSj QfN Q4d Qa0e QaE QcS Qat QuW Qxa QeP QcJ QaB QE5 QdYS Qdo1 Qdo2 Qdo3 Qdo4 QdYW QdnN Qdo0 Qdo5.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Lemma YljF {F}g args tail(s t:state 64 F)out k:code s=Yh ->evaluate(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->source_work YI(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail)s=Some k ->exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t) /\source_work YI tail s=Some h/\k=3+operand_steps g+h.
Proof.
intros C E W.
destruct(YaaS _ _ _ _ _ _(fun a b v=>Yiq _(eq_refl:falls_through(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)=true)_ _ _)E W)as(u&j&h&G&J&Tail&H& ->).
destruct(YeVU _ _ _ _ C G)as(-> &Z);exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
rewrite Ya7 in J;cbn[work_layer]in J;rewrite Z in J;cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J;cbn[negb]in J.
first[apply(YliZ _(1+0))in J|apply(YliZ _ 1)in J];rewrite J;unfold YI;lia.
Qed.
Lemma YljG {F}cost dst f args tail(s t:state 64 F)out k:code s=Yh ->evaluate(Seq(Yafn cost dst f args)tail,s)=(Some(panSem.Return out),t) ->source_work YI(Seq(Yafn cost dst f args)tail)s=Some k ->exists vs pc ls rt v z j h,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code Yh f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\source_work YI pc(set_locals ls(dec_clock s))=Some j/\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t) /\
source_work YI tail(set_var dst v(set_locals(locals s)z))=Some h/\k=1+(YI(Yafn cost dst f args)+j+h).
Proof.
intros C E W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yafn cost dst f args,s))as[r u]eqn:Q;rewrite<-!Ya7 in W.
destruct(YaL YI(Yafn cost dst f args)s)as[a A];rewrite A in W.
unfold Yafn in Q,A;rewrite evaluate_eqn in Q;cbn[evaluate_body]in Q.
rewrite Ya7 in A;cbn[work_layer]in A;unfold YhX in A.
match type of A with Yji ?g _=_=>change g with(YI(Yafn cost dst f args))in A end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Q as<- <-;discriminate E].
rewrite C in Q,A;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection Q as<- <-;discriminate E].
destruct(clock s=?0);[injection Q as<- <-;discriminate E|];rewrite ?fix_clock_evaluate in Q.
destruct(evaluate(pc,_))as[res z]eqn:R;rewrite<-?Ya7 in A.
destruct(YaL YI pc(set_locals ls(dec_clock s)))as[j J];rewrite J in A.
destruct res as[[ | | | |v|tg v|ff]|];try solve[injection Q as<- <-;discriminate E].
- destruct(negb _);[injection Q as<- <-;discriminate E|];destruct(is_valid_value _ _ _ _);[|injection Q as<- <-;discriminate E].
injection Q as<- <-;match type of W with context[source_work YI tail ?x]=>destruct(YaL YI tail x)as[h H];rewrite H in W end.
exists vs,pc,ls,rt,v,z,j,h;split;[reflexivity|split;[exact L|split;[exact R|split;[exact J|split;[exact E|split;[exact H|]]]]]].
apply(YliZ _(j+0))in A;apply(YliZ 1(a+h))in W;rewrite W,A;lia.
- exfalso;destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try solve[injection Q as<- <-;discriminate E].
destruct(_&&_)%bool;[|injection Q as<- <-;discriminate E].
destruct r as[r|];[injection E as ->_|];match type of Q with evaluate(_,?x)=_=>exact(Y5W x _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Q I)end.
Qed.
Lemma YljH {F}(s t:state 64 F)hi hi':hi'<=hi ->YPh s t hi ->YPh s t hi'.
Proof. intros Le(A&B&Mm);split;[exact A|split;[exact B|intros a In;apply Mm;lia]]. Qed.
Lemma below_trans {F}(s t u:state 64 F)hi:YPh s t hi ->YPh t u hi ->YPh s u hi.
Proof. intros(A&B&Mm)(A1&B1&M1);split;[congruence|split;[congruence|intros a In;rewrite M1,Mm by exact In;reflexivity]]. Qed.
Lemma YljI {F}(orig s t:state 64 F)name i tail hp fp sp arr src len enc hi out k:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "arr")arr ->name<>strlit "arr" ->i<4 ->w2n arr+64<=w2n hp ->hi<=w2n arr ->YPh orig s hi ->descriptor s arr(n2w i)src len ->YaBI orig src enc len ->w2n src+YaBK enc<=hi ->evaluate(YgHj name i tail,s)=(Some(panSem.Return out),t) ->source_work YI(YgHj name i tail)s=Some k ->exists(entry last:state 64 F)g a n x h,mapped entry/\YaK entry hp fp sp/\Ya entry(strlit "arr")arr/\YPh s entry(w2n hp) /\
FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord x]) /\
(forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\
(g=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n) /\
evaluate(tail,entry)=(Some(panSem.Return out),last) /\source_work YI tail entry=Some h/\k<=1040+Ylis g n+h.
Proof.
intros Map Arena Ord A AN Index Span Low Old Desc Obs Fits Run W.
destruct(YaZE _ _ _ _ _ _ _ _ _ Run W)as(vs&b&ls&sh&v&mid&last&j&h&Args&Look&Exec&J&Next&H& ->).
destruct Desc as(Ptr&Len);destruct(Ycna s(strlit "arr")arr i A)as(P&L).
unfold YcnZ in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(YcnY(strlit "arr")i 0)))as[p0|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(YcnY(strlit "arr")i 8)))as[q0|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg4 _ _ _ R)as(p& ->);destruct(Yg4 _ _ _ S)as(n& ->).
pose proof(Yme _ _ _ _ P R)as Wp;rewrite Ptr in Wp;injection Wp as<-.
pose proof(Yme _ _ _ _ L S)as Wn;rewrite Len in Wn;injection Wn as<-.
rewrite(proj1 Map)in Look;pose proof Look as Known.
unfold lookup_code in Known;rewrite Qdo4.item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
match type of Exec with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(run_paid F _ _ _ _ _ en mid[ValWord src;ValWord len]v j(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+Ylis f n)
(Ylix F)Qdo4.item_known Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Exec J)as(g&a&n&x&Result&Jb).
assert(Pre:QrU.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YXY _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M&_&Pm&Below&_).
match type of Next with evaluate(_,?x)=_=>set(entry:=x)in*end.
exists entry,last,g,a,n,x,h;split;[exact M|split;[exact Pm|split;[|split;[|split;[|split;[|split;[|split;[exact Next|split;[exact H|]]]]]]]]].
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=strlit "arr"));[contradiction|exact A].
- apply(YljH _ _(w2n fp));[destruct Ord as(_&Up&Lw&_);lia|exact Below].
- unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction].
- intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
- intros Tag Small;refine(Ylj8 en mid src enc len g a n x v(proj1 Map)_ _ Exec Result Tag Small).
+unfold en,Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord src) |+ (strlit "len",ValWord len))(strlit "p")=Some(ValWord src));rewrite !FLOOKUP_UPDATE;reflexivity.
+refine(YaBN orig en hi src enc len Old _ Fits Obs);pose proof(w2n_lt arr);lia.
- assert(Steps:YI(YgHj name i tail)<=40)by(unfold YgHj,YcnZ,YcnY;cbn;lia).
unfold YgHj in Steps;lia.
Qed.
Lemma YljJ {F}(orig t:state 64 F)arr p size:laid orig t arr p size 0 0 4 ->exists l0 l1 l2 l3 e0 e1 e2 e3,let o1:=0+w2n l0 in let o2:=o1+w2n l1 in let o3:=o2+w2n l2 in o3+w2n l3=size/\
(descriptor t arr(n2w 0)(p+n2w 0)%w l0/\YaBI orig(p+n2w 0)%w e0 l0/\0+YaBK e0<=size) /\
(descriptor t arr(n2w 1)(p+n2w o1)%w l1/\YaBI orig(p+n2w o1)%w e1 l1/\o1+YaBK e1<=size) /\
(descriptor t arr(n2w 2)(p+n2w o2)%w l2/\YaBI orig(p+n2w o2)%w e2 l2/\o2+YaBK e2<=size) /\
(descriptor t arr(n2w 3)(p+n2w o3)%w l3/\YaBI orig(p+n2w o3)%w e3 l3/\o3+YaBK e3<=size).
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
End Qdo6.
Module Qdo7.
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
Import Qa0b Qa0a QaWI QaWE QwB Qa7e Qhi QrU QzH Qpc QyF Qa1C Qau Qad QQ QN QT QaY Qaw QU QaC Qay QVZ QaO QbSh.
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
Import QaWH Qhi Qa7e QfN QwB Q4d QrU Qay QJO QVZ Qau Qad QQ QU Qaw QaY QaO QN QT QdU QEi.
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
Import Qa0a QwB QQ QY QcX QU Qg5 QbSi QaWE QbSj QfN Q4d Qa0e QaE QcS Qat QuW Qxa QeP QcJ QaB QE5 QdYS Qdo1 Qdo2 Qdo3 Qdo4 QdYW QdnN Qdo0 Qdo5 Qdo6.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition YljK:prog 64:=Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))YgHh.
Definition YljL(e:exp 64)n q:prog 64:=Seq(panLang.If(Cmp asm.NotEqual e(panLang.Const(n2w n)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip)q.
Definition YljM:list(exp 64):=[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))].
Definition quad:=Comb[One;One;One;One].
Definition zeros:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Example leaf_shape:leaf_body=Dec(strlit "it")quad zeros(Dec(strlit "e")One(panLang.Const(n2w 0))
(Seq(Yafn 20(strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")])
(YljL(RField 0(Var Local(strlit "it")))1(DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")YljM(YljL(RField 1(Var Local(strlit "sl")))4 YljK))))).
Proof. vm_compute;reflexivity. Qed.
Example fields_shape:YgHh=YgHj(strlit "f0")0(YgHj(strlit "f1")1(YgHj(strlit "f2")2(YgHj(strlit "f3")3 YgHl))).
Proof. vm_compute;reflexivity. Qed.
Lemma YljN f n:Ylis f n<=count_steps(w2n n).
Proof. unfold Ylis;destruct(decide _);lia. Qed.
Lemma YljO {F}(s u:state 64 F)arr i src len fence:i<4 ->w2n arr+64<=fence ->fence<=dimword 64 ->YPh s u fence ->descriptor s arr(n2w i)src len ->descriptor u arr(n2w i)src len.
Proof.
intros I Room Cap(_&_&Keep)(A&B);destruct(Ylil arr i ltac:(lia))as(V1&V2).
split;rewrite Keep;try assumption;lia.
Qed.
Lemma YljP n0 n1 n2 n3 l0 l1 l2 l3 size:n0<=8 ->n1<=32 ->n2<=32 ->n3<=32 ->l0<=1+n0 ->l1<=1+n1 ->l2<=1+n2 ->l3<=1+n3 ->0+l0+l1+l2+l3=size ->size<=108.
Proof. lia. Qed.
Definition YljQ:N:=4*1040+Ylik.
 
Theorem YljR {F}(orig s t:state 64 F)hp fp sp arr(p size:word 64)hi out k:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+64<=w2n hp ->w2n p+w2n size<=hi ->hi<=w2n arr ->YPh orig s hi ->laid orig s arr p(w2n size)0 0 4 ->evaluate(YgHh,s)=(Some(panSem.Return out),t) ->source_work YI YgHh s=Some k ->w2n size<=108/\k<=YljQ.
Proof.
intros M0 A0 Ord R0 Room Hi Low U0 Laid E0 W0.
destruct(YljJ _ _ _ _ _ Laid)as(l0&l1&l2&l3&e0&e1&e2&e3&Sum& (D0&O0&H0) & (D1&O1&H1) & (D2&O2&H2) & (D3&O3&H3));cbv zeta in*.
pose proof(w2n_lt arr)as Ar;pose proof(w2n_lt hp)as Hr.
assert(At:forall o,o<=w2n size ->w2n(p+n2w o)%w=w2n p+o)by(intros o Le;unfold word_add;rewrite !w2n_n2w,(N.mod_small o),N.mod_small by lia;reflexivity).
assert(Hh:hi<=w2n hp)by lia;assert(Hc:w2n hp<=dimword 64)by lia.
rewrite fields_shape in E0,W0.
destruct(YljI orig s t(strlit "f0")0 _ hp fp sp arr _ l0 e0 hi out k M0 A0 Ord R0 ltac:(discriminate)ltac:(lia)Room Low U0 D0 O0 ltac:(rewrite At by lia;lia)E0 W0)as(s1&r1&g0&a0&n0&x0&h1&M1&A1&R1&K1&F0&L1&B0&E1&W1&C0).
pose proof(below_trans _ _ _ _ U0(YljH _ _ _ hi Hh K1))as U1.
destruct(YljI orig s1 r1(strlit "f1")1 _ hp fp sp arr _ l1 e1 hi out h1 M1 A1 Ord R1 ltac:(discriminate)ltac:(lia)Room Low U1(YljO _ _ _ 1 _ _ _ ltac:(lia)Room Hc K1 D1)O1 ltac:(rewrite At by lia;lia)E1 W1)as(s2&r2&g1&a1&n1&x1&h2&M2&A2&R2&K2&F1&L2&B1&E2&W2&C1).
pose proof(below_trans _ _ _ _ K1 K2)as J2;pose proof(below_trans _ _ _ _ U1(YljH _ _ _ hi Hh K2))as U2.
destruct(YljI orig s2 r2(strlit "f2")2 _ hp fp sp arr _ l2 e2 hi out h2 M2 A2 Ord R2 ltac:(discriminate)ltac:(lia)Room Low U2(YljO _ _ _ 2 _ _ _ ltac:(lia)Room Hc J2 D2)O2 ltac:(rewrite At by lia;lia)E2 W2)as(s3&r3&g2&a2&n2&x2&h3&M3&A3&R3&K3&F2&L3&B2&E3&W3&C2).
pose proof(below_trans _ _ _ _ J2 K3)as J3;pose proof(below_trans _ _ _ _ U2(YljH _ _ _ hi Hh K3))as U3.
destruct(YljI orig s3 r3(strlit "f3")3 _ hp fp sp arr _ l3 e3 hi out h3 M3 A3 Ord R3 ltac:(discriminate)ltac:(lia)Room Low U3(YljO _ _ _ 3 _ _ _ ltac:(lia)Room Hc J3 D3)O3 ltac:(rewrite At by lia;lia)E3 W3)as(s4&r4&g3&a3&n3&x3&h4&M4&A4&R4&K4&F3&L4&B3&E4&W4&C3).
assert(V0:YZs s4 "f0" g0 a0 n0 x0)by(unfold YZs;rewrite L4,L3,L2 by discriminate;exact F0).
assert(V1:YZs s4 "f1" g1 a1 n1 x1)by(unfold YZs;rewrite L4,L3 by discriminate;exact F1).
assert(V2:YZs s4 "f2" g2 a2 n2 x2)by(unfold YZs;rewrite L4 by discriminate;exact F2).
destruct(YljE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M4 V0 V1 V2 F3 E4)as((G0&G1&G2&G3) &S0&S1&S2&S3).
pose proof(rest_price s4 M4 _ _ _ E4 ltac:(discriminate)W4)as Last.
rewrite G0,Yliv in C0;rewrite G1,Yliv in C1;rewrite G2,Yliv in C2;rewrite G3,Yliv in C3.
split;[refine(YljP _ _ _ _ _ _ _ _ _ S0 S1 S2 S3(B0 G0 _)(B1 G1 _)(B2 G2 _)(B3 G3 _)Sum);lia|unfold YljQ;lia].
Qed.
Lemma YljS(a b c d a' b' c' d':word 64):panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d]=panSem.RStruct[ValWord a';ValWord b';ValWord c';ValWord d'] ->a=a' /\c=c'.
Proof. intros[= -> -> -> ->];auto. Qed.
Lemma YljT(a b a' b':word 64):panSem.RStruct[ValWord a;ValWord b]=panSem.RStruct[ValWord a';ValWord b'] ->b=b'.
Proof. intros[= -> ->];auto. Qed.
Definition YljU:N:=Eval vm_compute in 200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+YljQ.
Print YljU.
Lemma YljV j1 j2 j3 size c:j1<=1100+count_steps size ->j2<=1000+count_steps size+540*4 ->j3<=YljQ ->size<=108 ->c<=200 ->c+j1+j2+j3<=YljU.
Proof.
intros A B D E G;change YljU with(200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+YljQ).
unfold count_steps,count_base,count_rate in*;lia.
Qed.
Theorem YljW {F}(s t:state 64 F)hp fp sp ptr rem out k:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->w2n ptr+w2n rem<=w2n hp ->evaluate(leaf_body,s)=(Some(panSem.Return out),t) ->source_work YI leaf_body s=Some k ->k<=YljU.
Proof.
intros Map Arena Ord P N Bound Run W;rewrite leaf_shape in Run,W.
destruct(YaaJ _ _ _ _ _ _ _ _ Run W)as(it&z1&w1&_&Run1&W1& ->).
destruct(YaaJ _ _ _ _ _ _ _ _ Run1 W1)as(er&z2&w2&_&Run2&W2& ->).
lazymatch type of Run2 with evaluate(_,?x)=_=>set(start:=x)in*end.
destruct(YljG _ _ _ _ _ _ _ _ _(proj1 Map:code start=Yh)Run2 W2)as(vs&pc&ls&sh&value&parsed&j1&w3&Args&Look&Parse&J1&Run3&W3& ->).
assert(Vs:vs=[ValWord ptr;ValWord rem]).
{ unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,N;change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "p");FLOOKUP(locals s)(strlit "n")]=Some vs)in Args.
rewrite P,N in Args;injection Args as<-;reflexivity. }
subst vs;set(entry0:=set_locals ls(dec_clock start))in Parse,J1.
assert(Was:QrU.framed s entry0 hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaHV _ _ _ _ Look s entry0 parsed hp fp sp value Was Parse)as(Mp&_&Hp&_).
destruct(YaAt ptr rem value(YaAs ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&size&Shape&Lower&End).
pose proof Look as Known;unfold lookup_code in Known;rewrite Yliy in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
pose proof(run_paid F _ _ _ _ _ entry0 parsed[ValWord ptr;ValWord rem]value j1(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1100+Ylis f n)
(Ylj0 F)Yliy Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Parse J1)as(f0&a0&n0&x0&Result&Jb).
rewrite Shape in Result;destruct(YljS _ _ _ _ _ _ _ _ Result)as(<- & <-).
pose proof(YljN tag size)as Lp;subst value.
set(before:=set_var(strlit "it")_(set_locals(locals start)parsed))in Run3,W3.
destruct(YljF _ _ _ before _ _ _(proj1 Mp)Run3 W3)as(w4&_&Run4&W4& ->).
destruct(YaZE _ _ _ _ _ _ _ _ _ Run4 W4)as(vs&b&l&rt&rv&sliced&q&j2&w5&A&Lookup&Slice&J2&Run5&W5& ->).
unfold YljM in A;cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as<-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
pose proof Lookup as Known;unfold lookup_code in Known;rewrite Ylj1 in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in*end.
pose proof(run_paid F _ _ _ _ _ entry sliced[ValWord data;ValWord size]rv j2(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n)
(Ylj2 F)Ylj1 Mp eq_refl eq_refl(fun w=>conj(fun _=>I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Slice J2)as(a1&n1&Result1&Jc).
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:w2n data+w2n size<=w2n hp)by lia.
destruct(Ylip entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len Fits Slice)as(count&m&Rv&Cm&Laid&Kept).
destruct(YbBF entry sliced hp fp sp _ Mp Hp Ord Slice)as(other&Eq&_&Frame).
rewrite Rv in Eq,Result1;pose proof(YljT _ _ _ _ Eq);subst other;pose proof(YljT _ _ _ _ Result1);subst n1 rv.
set(after:=set_var(strlit "sl")_(set_locals(locals before)sliced))in Run5,W5.
pose proof(YQ _ _ _ _ Slice Mp)as Mc.
destruct(YljF _ _ _ after _ _ _(proj1 Mc)Run5 W5)as(w6&Four&Run6&W6& ->).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span&Ptr' &Ord' &_&_).
destruct(YaaJ _ _ _ _ _ _ _ _ Run6 W6)as(arr&finish&w7&V&Fields&W7& ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as<-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ar:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(m=4%nat)by(change(w2n(n2w 4:word 64))with 4 in Cm;lia);subst m.
destruct(YljR(dec_clock entry)en finish(Yab hp(n2w(4*16)))fp sp hp data size(w2n data+w2n size)out w7 Mc Ptr' Ord' Ar Span(N.le_refl _)Fits Kept(Ylio _ sliced en _ _ _ _ _ _ Laid eq_refl)Fields W7)as(Small&Cost).
change(w2n(n2w 4:word 64))with 4 in Jc.
refine(N.le_trans _ _ _ _(YljV j1 j2 w7(w2n size)200 ltac:(lia)Jc Cost Small(N.le_refl _))).
clear;unfold YI,Yafn,YljM,zeros;cbn[operand_steps List.fold_right];lia.
Qed.
End Qdo7.
Module Qdo8.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QdnN QKq QKa QGg QMA QdYW QLQ Qe4 QjZ QEl.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd Qau Qdnz QdnN QdnO Qdo0 Qdo7.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
 
Fixpoint calm(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>false|Seq a b|If _ a b=>calm a&&calm b|Dec _ _ _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>calm q|_=>true end.
Definition jumps(r:option(panSem.result 64)):bool:=match r with Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Lemma YljX {F} e q:forall(s t:state 64 F)r,evaluate(While e q,s)=(r,t) ->jumps r=false.
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t r E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try(injection E as<- <-;reflexivity);destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;reflexivity|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try(injection E as<- <-;reflexivity);pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Lemma YljY {F}:forall p,calm p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->jumps r=false.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[calm]in C;try solve[exact(YljX _ _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try apply andb_true_iff in C as[C1 C2].
all:repeat match type of E with|evaluate _=_=>eapply IH;[|exact E];assumption|(let(_,_):=evaluate _ in _)=_=>let R:=fresh "R" in match type of E with context[evaluate ?x]=>destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R end;cbv beta iota zeta in E|context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R
end.
all:try solve[injection E as<- <-;first[reflexivity|eapply IH;[|eassumption];assumption]]. all:unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;reflexivity.
Qed.
Fixpoint surely(p:prog 64):bool:=match p with panLang.Return _=>true|Seq a b=>surely a||surely b|Dec _ _ _ q|DecCall _ _ _ _ q=>surely q|_=>false end.
Lemma YljZ {F}:forall p,surely p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->r<>None.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[surely]in C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match type of E with|evaluate _=_=>eapply IH;[|exact E];first[assumption|apply orb_true_iff in C as[C|C];[exfalso;eapply(IH _ C);[eassumption|reflexivity]|exact C]]
|context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R
end.
all:try solve[injection E as<- <-;first[discriminate|eapply IH;[|eassumption];assumption]].
Qed.
Example leaf_exits:calm leaf_body=true/\surely leaf_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ylja {F}(s t:state 64 F)r:evaluate(leaf_body,s)=(r,t) ->ends r=true ->exists out,r=Some(panSem.Return out).
Proof.
intros E Ok;pose proof(YljY _(proj1 leaf_exits)_ _ _ E)as J;pose proof(YljZ _(proj2 leaf_exits)_ _ _ E)as N0.
destruct r as[[]|];try discriminate Ok;try discriminate J;[eexists;reflexivity|contradiction].
Qed.
 
Definition Yljb {F}(u:state 64 F):Prop:=exists hp fp sp ptr rem,YaK u hp fp sp/\Ybz hp fp sp/\
Ya u(strlit "p")ptr/\Ya u(strlit "n")rem/\w2n ptr+w2n rem<=w2n hp.
Definition Yljc:pair_price:=(Some YljU,YlhE).
Lemma leaf_paid {F}(valid:prog 64 ->state 64 F ->Prop):(forall u,valid leaf_body u ->mapped u ->Yljb u) ->pair_budget valid leaf_body Yljc.
Proof.
intros Ready s V M r t k E Nt W;unfold within;destruct(ends r)eqn:Ok.
- destruct(Ylja s t r E Ok)as(out& ->);destruct(Ready s V M)as(hp&fp&sp&ptr&rem&A&O&P&N0&B).
exact(YljW s t hp fp sp ptr rem out k M A O P N0 B E W).
- exact(YlhK s r t k M E Nt W).
Qed.
Definition two_of(l:list(mlstring*pair_price))(f:mlstring):option pair_price:=match List.find(fun x=>bool_decide(fst x=f))l with Some x=>Some(snd x)|None=>option_map(fun n=>(Some n,n))(over cached f)end.
Definition Yljd l p:pair_price:=match pair_quote(fun _=>None)(two_of l)(Yi p)with Some v=>v|None=>(None,0)end.
Definition Ylje:=[(strlit "decode_account_from_leaf",Yljc)].
Definition Yljf:pair_price:=Eval vm_compute in Yljd Ylje guestFn_ws_get_account_optional.
Definition Yljg:=(strlit "ws_get_account_optional",Yljf)::Ylje.
Definition Yljh:pair_price:=Eval vm_compute in Yljd Yljg guestFn_ws_storage_root_of.
Definition Ylji:=(strlit "ws_storage_root_of",Yljh)::Yljg.
Definition Yljj:pair_price:=Eval vm_compute in Yljd Ylji guestFn_cache_get_root.
Definition Yljk:=(strlit "cache_get_root",Yljj)::Ylji.
Print Yljf.
Print Yljh.
Print Yljj.
Print optional_cost.
Print root_cost.
Print cache_cost.
 
Lemma Yljl {F}(valid:prog 64 ->state 64 F ->Prop)l f args p sh v:pair_env valid(two_of l) ->FLOOKUP Yh f=Some(args,(p,sh)) ->pair_budget valid p v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros E D B g args' q sh' w D' Q;unfold two_of in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;cbn[snd]in Q;injection Q as<-;exact B.
- exact(E _ _ _ _ _ D' Q).
Qed.
Lemma Yljm {F}(valid:prog 64 ->state 64 F ->Prop)l f d v:YliD valid ->pair_env valid(two_of l) ->FLOOKUP Yh f=Some(match FLOOKUP Yh f with Some(ps,_)=>ps|None=>[]end,(Yi d,One)) ->pair_quote(fun _=>None)(two_of l)(Yi d)=Some v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros Dn E D Q;refine(Yljl valid l f _ _ _ v E D(YliV valid _ _ Dn E _ v _ Q)).
generalize(Yi d);fix IH 1;intros p;destruct p;cbn;auto.
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;auto.
Qed.
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Rows:YiD root start(over cached).
Hypothesis Ready:forall u,reached root start leaf_body u ->mapped u ->Yljb u.
Theorem Yljn:pair_env(reached root start)(two_of Yljk).
Proof.
assert(E0:pair_env(reached root start)(two_of[])).
{ intros f args p sh v D Q;cbn in Q;destruct(over cached f)as[n|]eqn:L;[|discriminate Q];injection Q as<-;exact(YliX root start p n(Rows _ _ _ _ _ D L)). }
assert(E1:pair_env(reached root start)(two_of Ylje))by exact(Yljl _ _ _ _ _ _ _ E0 account_decl(leaf_paid _ Ready)).
assert(E2:pair_env(reached root start)(two_of Yljg))by(refine(Yljm _ _ _ guestFn_ws_get_account_optional _(YliW root start)E1 _ _);vm_compute;reflexivity).
assert(E3:pair_env(reached root start)(two_of Ylji))by(refine(Yljm _ _ _ guestFn_ws_storage_root_of _(YliW root start)E2 _ _);vm_compute;reflexivity).
refine(Yljm _ _ _ guestFn_cache_get_root _(YliW root start)E3 _ _);vm_compute;reflexivity.
Qed.
 
Definition failing(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma Yljo p n m extra:pair_budget(reached root start)p(Some n,m) ->m<=n+extra ->calm p=true ->surely p=true ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=n+failing r extra.
Proof.
intros B Le C1 C2 s r t k At M E Nt W;pose proof(B s At M r t k E Nt W)as H;unfold within in H.
pose proof(YljY _ C1 _ _ _ E)as J;pose proof(YljZ _ C2 _ _ _ E)as N0.
destruct r as[[]|];cbn in*;try discriminate J;try contradiction;lia.
Qed.
Definition normal(v:pair_price):N:=match fst v with Some n=>n|None=>0 end.
Theorem Yljp name d v extra:List.In(name,d,v)[(strlit "ws_get_account_optional",guestFn_ws_get_account_optional,Yljf);(strlit "ws_storage_root_of",guestFn_ws_storage_root_of,Yljh);(strlit "cache_get_root",guestFn_cache_get_root,Yljj)] ->snd v<=normal v+extra ->forall s r t k,reached root start(Yi d)s ->mapped s ->evaluate(Yi d,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Yi d)s=Some k ->k<=normal v+failing r extra.
Proof.
intros In Le.
assert(B:pair_budget(reached root start)(Yi d)v).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]].
- refine(Yljn(strlit "ws_get_account_optional")_ _ One _ _ _);vm_compute;reflexivity.
- refine(Yljn(strlit "ws_storage_root_of")_ _ One _ _ _);vm_compute;reflexivity.
- refine(Yljn(strlit "cache_get_root")_ _ One _ _ _);vm_compute;reflexivity. }
assert(S:v=(Some(normal v),snd v) /\calm(Yi d)=true/\surely(Yi d)=true).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]];vm_compute;repeat split. }
destruct S as(S&C1&C2);rewrite S in B;exact(Yljo _ _ _ extra B Le C1 C2).
Qed.
End Readers.
End Qdo8.
Module Qdo9.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import Qdmr.
Import Qdny Qdni QEl.
Definition reserve:N:=160000000000000.
Definition readers a b c:=fast_price(strlit "cache_get_root")c(fast_price(strlit "ws_storage_root_of")b(fast_price(strlit "ws_get_account_optional")a(over sharper))).
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:YiD root start(over sharper).
Definition on_return p a:=forall(s:state 64 F)v t k,reached root start p s ->mapped s ->evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YI p s=Some k ->k<=a.
Lemma Yljq price name ps p sh n high:YliA root start reserve price ->FLOOKUP Yh name=Some(ps,(p,sh)) ->over sharper name=Some high ->high<=reserve ->on_return p n ->YliA root start reserve(fast_price name n price).
Proof.
intros Base D A Fits Cost f args body rt a L Q;unfold fast_price in Q.
destruct(bool_decide(f=name))eqn:H;[|exact(Base _ _ _ _ _ L Q)].
apply bool_decide_spec in H;subst f;rewrite D in L;injection L as<- <- <-;injection Q as<-.
intros s r t k R M E Nt W.
pose proof(Env _ _ _ _ _ D A s _ _ _ R M E Nt W)as B.
destruct r as[[]|];cbn[Yli9];try lia.
exact(N.le_trans _ _ _(Cost _ _ _ _ R M E W)(N.le_add_r _ _)).
Qed.
Lemma Yljr a b c:on_return(Yi guestFn_ws_get_account_optional)a ->on_return(Yi guestFn_ws_storage_root_of)b ->on_return(Yi guestFn_cache_get_root)c ->YliA root start reserve(readers a b c).
Proof.
intros A B C;unfold readers.
refine(Yljq _ _[(strlit "cache",One);(strlit "addr",One)]_ One _ QdnO.cache_cost _ _ _ _ C).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(Yljq _ _[(strlit "addr",One)]_ One _ QdnO.root_cost _ _ _ _ B).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(Yljq _ _[(strlit "addr",One)]_ One _ QdnO.optional_cost _ _ _ _ A).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
exact(YliB _ _ reserve _ Env).
Qed.
Hypothesis Rows:YiD root start(over QdnO.cached).
Hypothesis Ready:forall u,reached root start(Yi guestFn_decode_account_from_leaf)u ->mapped u ->Qdo8.Yljb u.
Definition shade:=readers 10446082076238 10446082076252 11701944753454.
Lemma readers_ready:YliA root start reserve shade.
Proof.
apply Yljr.
- intros s v t k R M E W.
refine(Qdo8.Yljp root start Rows Ready(strlit "ws_get_account_optional")guestFn_ws_get_account_optional Qdo8.Yljf reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(Qdo8.Yljp root start Rows Ready(strlit "ws_storage_root_of")guestFn_ws_storage_root_of Qdo8.Yljh reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(Qdo8.Yljp root start Rows Ready(strlit "cache_get_root")guestFn_cache_get_root Qdo8.Yljj reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;right;left;reflexivity.
+vm_compute;discriminate.
Qed.
End Readers.
End Qdo9.
Module QdoA.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdmr QdnK Qa6R.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn6.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qdnt.
Lemma Yljs {F} C key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays C(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->YbM u q(b+C*room u)) ->mapped s ->YbM s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)+C*room s).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
injection W as<-;lia.
Qed.
Lemma Yljt {F} C key e q(s:state 64 F)b:
(forall v,eval s e=Some v ->evaluate(Assign Local key e,s)=(None,set_var key v s) ->YbM(set_var key v s)q(b+C*room(set_var key v s))) ->YbM s(Seq(Assign Local key e)q) (1+(YI(Assign Local key e)+b)+C*room s).
Proof.
intros P;rewrite<-N.add_assoc,<-N.add_assoc;apply Yc2G;exact P.
Qed.
Lemma Yanw {F} C root(start s:state 64 F)key sh e q n:reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->YbM(set_var key v s)q(n+C*room(set_var key v s))) ->YbM s(Dec key sh e q) (YTr e n+C*room s).
Proof.
intros R P;unfold YTr;rewrite<-N.add_assoc;apply(YTs root start);[exact R|exact P].
Qed.
Lemma exit_seq {F} C root(start s:state 64 F)i e b q pos row extra last L:framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->row_bound C root start b row extra ->reached root start(Seq(While(below i e)b)q)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
(forall u:state 64 F,evaluate(While(below i e)b,s)=(None,u) ->reached root start q u ->mapped u ->YbM u q(last+C*room u)) ->YbM s(Seq(While(below i e)b)q) (1+(scan_cost(below i e)b row L+extra+last)+C*room s).
Proof.
intros Step Small Keep Tick Body Site M Zero Upper Fit Tail.
match goal with|- YbM _ _(1+(?a+last)+C*room s) =>replace(1+(a+last)+C*room s)with(1+((a+C*room s)+last))by lia end.
apply(Ylh0 C(room s));[exact(N.le_refl _)| |].
- exact(Yli2 C root start s i e b pos row extra L Step Small Keep Tick Step Body(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Zero Upper Fit).
- intros u Run;exact(Tail u Run(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Run)) (YQ _ _ _ _ Run M)).
Qed.
Definition exit_tail x r3 r4 w e L:=YI YkOT+(w+(1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "cap"))YGM r3 L+x+YTr(count_word "aw") (1+(YI(Assign Local(strlit "i")zero)+
(1+(scan_cost(below(strlit "i") (var "acap"))account_row r4 L+x+e))))))))).
Definition exit_cost x y available r1 r3 r4 w e L c:=YTr(count_word "sw") (YTr zero(1+((scan_cost(below(strlit "i") (var "cap"))YuV r1 L+x+c*(available))+exit_tail y r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Wit:paid C root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YJq s ->room s<=available.
Lemma exit_paid x1 y1 r1 r3 r4 e:row_bound C root start YuV r1 x1 ->row_bound C root start YGM r3 y1 ->row_bound C root start account_row r4 y1 ->Yb2 root start YTx e ->Yb2 root start YJq(exit_cost x1 y1 available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbM s YJq(exit_cost x1 y1 available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold exit_cost;apply(YTs root start);[exact R|];intros v V R1.
pose proof(YN8 _ _ _ _ _ Tab Slot V)as ->.
apply(YTs root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YOt;[discriminate|apply YBF]).
rewrite E2 in R2|-*.
apply(Ylh0 C available);[exact Initial| |].
{ refine(Yli2 C root start s2(strlit "i")(var "cap")YuV pos r1 x1 L _ small _ _ _ Row1 _ M(YBF _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0M "cap" YuV pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkOP(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold exit_tail;rewrite E3 at 1.
apply(Yljs C);[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yi guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yh(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yi guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ Rb M3 a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YOt;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply(Yljt C);intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(exit_seq C root start _(strlit "i") (var "cap")YGM YkOV pos r3 y1 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y0M "cap" YGM pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBF|apply YOt;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(Yanw C root start);[exact R6|];intros av AV R7.
pose proof(YN8 _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply(Yljt C);intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(exit_seq C root start _(strlit "i") (var "acap")account_row YTx apos r4 y1 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y0M "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBF|apply YOt;[discriminate|apply YBF]|exact Afit|].
intros s9 _ R9 M9 a b c E Good W;exact(N.le_trans _ _ _(End s9 a b c R9 M9 E Good W) (N.le_add_r _ _)).
Qed.
End Composition.
End QdoA.
Module QdoB.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qtb QtT QdP QY QlZ Qw6 QrV Qna Qm6 QmW Qnn QDv QcT.
Local Opaque root_lookup.
Import Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6.
Local Opaque root_lookup.
Import Qdmr.
Import Qdnt Qdnv.
Theorem growing_env {F} n:@YsC(fits n)F heap_checked.
Proof.
intros f Ok vs p ls sh L s t v M Fit E.
unfold heap_checked in Ok;rename Ok into Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6T _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->heap_checked f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Ysq(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
Lemma args_take {F} (s:state 64 F)f args:mapped s ->heap_checked f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Definition ordinary callee(p:prog 64):=if arena_check heap_checked p then region_quote no_marks no_loops callee p else None.
Local Opaque heap_checked arena_check.
Section Quote.
Variable base:prog 64 ->option N.
Variable price:mlstring ->option N.
Variable target:mlstring.
Variable C:N.
Fixpoint contains_target(p:prog 64):bool:=match p with|Dec _ _ _ q=>contains_target q|DecCall _ _ f _ q=>orb(bool_decide(f=strlit "alloc"))(orb(bool_decide(f=target))(contains_target q))
|Seq a b|If _ a b=>orb(contains_target a)(contains_target b)
|panLang.Call _ f _=>bool_decide(f=target)
|_=>false end.
Fixpoint split_quote(p:prog 64):option N:=if contains_target p then match p with|Dec _ _ _ b=>Yji(YI p)(split_quote b)
|DecCall _ _ f args b=>if heap_checked f then Yji(YI p)(YoM(price f)(option_map(fun k=>k-C*alloc_bytes f args)(split_quote b)))else None|Seq a b=>Yji 1(YoM(split_quote a)(split_quote b))
|If _ a b=>Yji(YI p)(YzA N.max(split_quote a)(split_quote b))
|panLang.Call(Some(_,None))f _=>if arena_check heap_checked p then Yji(YI p)(price f)else None|_=>None end else base p.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Variable listed:prog 64 ->list(prog 64*N).
Variable valid:prog 64 ->N ->Prop.
Fixpoint obligations(p:prog 64):list(prog 64*N):=if contains_target p then match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>obligations q|Seq a b|If _ a b=>List.app(obligations a) (obligations b)
|_=>[]end else listed p.
Definition checked p:=forall q m,List.In(q,m) (obligations p) ->valid q m.
Hypothesis Plain:forall p a,(forall q m,List.In(q,m)(listed p) ->valid q m) ->base p=Some a ->paid C root start p a.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma split_sound p n:checked p ->split_quote p=Some n ->forall s,reached root start p s ->mapped s ->split_cost C extra s p n.
Proof.
revert p n;fix rec 1;intros p n Guard Q s R M;unfold checked in Guard.
destruct p;cbn[split_quote obligations]in Q,Guard.
all:destruct(contains_target _)eqn:T in Q,Guard; [try match type of Q with None=Some _=>discriminate Q end|exact(Yli3 C extra _ _ _(Plain _ _ Guard Q s R M))].
- destruct(split_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply Yli4;intros v V Sh;refine(rec p k Guard B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply Yli5.
+exact(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
- destruct(split_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(split_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply Yli6.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Guard q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Guard q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(arena_check heap_checked _)eqn:Z;[|discriminate Q].
destruct(price _)as[u|]eqn:Pr;[|discriminate Q];injection Q as<-.
intros r t k E Nt K.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(YpQ(fits(Ysq(globals s))) (fits_other _)heap_checked(growing_env _)_ Z s t r M(N.le_refl _)E Ok). }
pose proof(Yli8 0 extra dst _ _ s u(fun body ls rt En=>Calls _ _ _ _ _ _ _ _ R M Pr(called_run _ _ _ _ _ _ _ En)En)eq_refl r t k E Nt K)as Le.
destruct r as[[]|];unfold left in*;try lia.
all:specialize(G I);nia.
- destruct(heap_checked _)eqn:Gr;[|discriminate Q];destruct(price _)as[u|]eqn:Pr;[|discriminate Q].
destruct(split_quote p)as[b|]eqn:B;[|discriminate Q];injection Q as<-.
eapply Yli7;[|intros Nz;exact(args_take s _ _ M Gr)| |exact M].
+intros body ls rt En;exact(Calls _ _ _ _ _ _ _ _ R M Pr(bound_run _ _ _ _ _ _ _ _ _ En)En).
+intros u' z v Eq Step Mz;refine(rec p b Guard B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
End QdoB.
Module QdoC.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdmr Qdn6 QeO QdnJ QdnI QKq QSz Qdn9.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QdnA QdnL QdnM Qdnt Qdnu Qdnv Qdnw.
Lemma top_sites h:obligations(strlit "ws_storage_root_of") (marked_regions(at_mpt h))YuV=[(funding_site,h)].
Proof. vm_compute;reflexivity. Qed.
Import QdoA.
Definition storage_quote c callee za h price:=split_quote(heap_quote c callee(at_mpt h) (paying za))price(strlit "ws_storage_root_of")c YuV.
Definition touched_quote c callee price:=QdoB.split_quote(QdoB.ordinary callee)price(strlit "ws_get_account_optional")c YGM.
Definition account_quote c callee price:=QdoB.split_quote(QdoB.ordinary callee)price(strlit "cache_get_root")c account_row.
Definition Ylju witness_flat b:=YI funding_site+(witness_flat+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Variable witness_flat:N.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in witness_flat.
Lemma paid_site b:paid C root start funding_tail b ->paid C root start funding_site(Ylju witness_flat b).
Proof.
intros Tail s R M;unfold Ylju;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s witness_flat b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YHq _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Definition split_calc price extra available L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOZ) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(storage_quote c callee za(Ylju w b)price) (fun r1=>bind(touched_quote c callee price) (fun r3=>bind(account_quote c callee price) (fun r4=>bind(region_quote no_marks no_loops callee YTx) (fun e=>region_quote(mark_at "cap" (exit_cost extra extra available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Variable witness_flat:N.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in witness_flat.
Hypothesis Space:forall s,reached root start YJq s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma split_root_paid n:split_calc price extra available L C za callee witness_flat=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold split_calc in Q.
pose proof(fun p m=>YRt root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YYk(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:row_bound C root start YuV r1 extra).
{ apply split_row;refine(split_sound _ price _ C root start extra(marked_regions(at_mpt(Ylju witness_flat b))) (paid C root start)_ Calls _ _ _ Q1).
- intros p a Mk H;exact(quote_marks C root start callee Env _(paying za)Paying _ _ Mk H).
- unfold checked;rewrite top_sites;intros q m In;destruct In as[[= <- <-]|[]];exact(paid_site root start C witness_flat Fund b Tail). }
assert(Cheap:forall p a, (forall q m,List.In(q,m)(@nil((prog 64*N)%type)) ->True) ->QdoB.ordinary callee p=Some a ->paid C root start p a).
{ intros p a _ H s R M;unfold QdoB.ordinary in H;destruct(arena_check heap_checked p)eqn:Chk;[|discriminate H].
refine(pays_flat C heap_checked s p a(fun j=>QdoB.growing_env j)Chk M _);intros o fin k;exact(Plain _ _ H s o fin k R M). }
assert(Row3:row_bound C root start YGM r3 extra).
{ apply split_row;refine(QdoB.split_sound _ price _ C root start extra(fun _=>[]) (fun _ _=>True)Cheap Calls _ _(fun _ _ _=>I)Q3). }
assert(Row4:row_bound C root start account_row r4 extra).
{ apply split_row;refine(QdoB.split_sound _ price _ C root start extra(fun _=>[]) (fun _ _=>True)Cheap Calls _ _(fun _ _ _=>I)Q4). }
pose proof(QdoA.exit_paid root start L C witness_flat available small Counts Fund Space extra extra r1 r3 r4 e Row1 Row3 Row4(Plain _ _ Qe))as Cap.
refine(YRt root start _ _ replay n Env _ Q);apply YTQ;intros q m In.
rewrite(proj2(heap_root_marks 0(exit_cost extra extra available r1 r3 r4 witness_flat e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdoC.
Module QdoD.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QDi QLj QAG QxQ QJ Qaa QKq Qdmp Qdmm QMl QLQ Qe4 QjZ QEl QL0 QdnO QeO QTN Qdn5 Qdmr Qdn6 QdnA QdnB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qav Qc8 Qch Qe4 QdnC QdnM.
Import Qdni Qdnx Qdo9 QdoC.
Definition frost_witness:=Qdmo.from_base.
Definition state_at n:=split_calc shade reserve n QdnQ.YlhN rate root_paid(over sharper)frost_witness.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End QdoD.
Module QdoE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QDi QLj QAG QxQ QJ Qaa QKq Qdmp Qdmm QMl QLQ Qe4 QjZ QEl QL0 QdVi QeO QTN Qdn5 Qdmr Qdn6 QdnA QdnB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qav Qc8 Qch Qe4 QdnC QdnM Qdni Qdnr Qfg.
Import IRBackCapBuilderShift Qdnx Qdny Qdo9 QdoC QdoD.
Definition Yljv(s0:state 64 HostMemory.HostMemory)k:=forall en u,reached QG.entry_call(set_clock k s0)replay en ->reached replay en(Yi guestFn_decode_account_from_leaf)u ->Qdo8.Yljb u.
Definition Yljw:=covered_starts(fun _ _ s0 k=>Yjg 3 s0 k ->Yljv s0 k).
Lemma Yljx:Yljw ->covered_starts(fun _ _ s0 k=>Yljv s0 k).
Proof.
intros A;refine(YkhR 3 _ _ A _).
intros input ctxt s0 k C B en u At R.
exact(B(raised 3 en) (raised 3 u) (YGx 3 _ _ _ _ At) (YGx 3 _ _ _ _ R)).
Qed.
Definition bucket x:=(N.min(x+depth+100) (251658241+depth))/1048576+1.
Definition space x:=bucket x*1048576.
Lemma Yljy n:size_ok n=true ->state_at n=Some(state_fixed+rate*n).
Proof. unfold size_ok;generalize(state_at n) (state_fixed+rate*n);intros[k|]v H;[apply N.eqb_eq in H;now subst|discriminate]. Qed.
Lemma Yljz x:state_at(space x)=Some(state_fixed+rate*space x).
Proof.
assert(L:bucket x<=256).
{ unfold bucket;pose proof(N.Div0.div_le_mono _ _ 1048576(N.le_min_r(x+depth+100)(251658241+depth)))as A.
change((251658241+depth)/1048576)with 247 in A;lia. }
pose proof sizes as S;rewrite List.forallb_forall in S.
specialize(S(N.to_nat(bucket x))ltac:(apply List.in_seq;lia));rewrite N2Nat.id in S.
exact(Yljy _ S).
Qed.
Definition Ylk0:N:=4100000000000.
Definition root_base:=state_fixed+Ylk0*(depth+100+1048576).
Definition Ylk1 s:=root_base+Ylk0*(Qfg.room(s:state 64 HostMemory.HostMemory)).
Lemma Ylk2 x:N.min(x+depth+100) (251658241+depth)<=space x<=x+depth+100+1048576.
Proof.
unfold space,bucket;pose proof(N.div_mod(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate)).
pose proof(N.mod_lt(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate));lia.
Qed.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over frost_witness state_fixed sharper.
Theorem state_root_low(Ready:Yljw):covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YGh s ->mapped s ->has_heap s ->Yb2 YGh s replay(Ylk1 s)).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _(Yljx Ready)QdnO.cached_prices_ok) (Yav _ _(Yav _ _ YgS YcZ) (Yav _ _ Ylhn(Yav _ _ Ylho(Yav _ _(funded_mpt _ rate_covers)root_heap_paid)))))).
intros input ctxt s0 k((Leaves&Rows)&(D&Facts) &Counts&Env&Fund&Rootp)s Site Ms H en r t j At0 M E Good Work.
pose proof(Yn _ _ _ _ _ _ Site At0)as At.
set(x:=Qfg.room s);destruct(Ylk2 x)as[Lo Hi].
assert(Price:state_fixed+rate*space x<=Ylk1 s)by(unfold Ylk1,root_base;change rate with Ylk0;unfold Ylk0,x in*;lia).
refine(N.le_trans _ _ _ _ Price).
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ya7 in Work;exact(N.le_trans _ _ _(Ykoa _ _ en j Z Work)(N.le_trans _ _ _ base_correct(N.le_add_r _ _))).
- refine(split_root_paid replay en QdnQ.YlhN rate root_paid(space x) (over sharper)_(Counts en At _)_ _ _ _ frost_witness _ _ shade reserve _ _(Yljz x)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+intros s1 As;refine(N.le_trans _ _ _ _ Lo);apply N.min_glb.
{ pose proof(Qdns.tail_blocks s s1 Ms H(Yn _ _ _ _ _ _ At0 As))as Bound.
unfold Qdmr.room,lift,x,Qfg.room in*;destruct(N.ltb _ _);lia. }
apply cap_space.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites))as(Un&P).
exact(cap_arenas _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
+refine(YliC replay en reserve _(readers_ready replay en _ _ _)).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Rows f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
*intros u R _;exact(Leaves en u At R).
Qed.
End QdoE.
Module QdoF.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation listing:=(listed(Ykfq++Ykfo)).
Import Qtc QE2 Qtb Qa5g QasB Q4J QDv QX6 Qqx Qa3L.
Open Scope N_scope.
 
Import QdVz.
Definition merge_program:prog 64:=Yi guestFn_merge_tx_into_block.
Definition cap_stage(p:prog 64):bool:=match p with Dec k _(panLang.Load One _)(Dec i _ _ _)=>bool_decide(k=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Fixpoint stage_of(p:prog 64):prog 64:=if cap_stage p then p else match p with Seq _ q|Dec _ _ _ q=>stage_of q|_=>Skip end.
Definition merge_stage:prog 64:=Eval vm_compute in stage_of merge_program.
Definition merge_scan:prog 64:=match merge_stage with Dec _ _ _(Dec _ _ _(Seq l _))=>l|_=>Skip end.
Definition merge_round:prog 64:=match merge_scan with While _ b=>b|_=>Skip end.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Example merge_stage_shape:merge_stage=Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)).
Proof. reflexivity. Qed.
 
Definition merge_callee(x:N)(f:mlstring):option N:=if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else
if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else
if decide(f=strlit "htab_set")then Some 51638118288547 else None.
 
Definition merge_step:N:=52893980966300.
Definition merge_counted n M:N:=100+5*union_counted n+(merge_step+union_counted n)*M.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N;destruct(decide _)as[E|_];[contradiction|].
repeat(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]);discriminate H.
Qed.
Lemma unmarked {F}(valid:prog 64 ->state 64 F ->Prop):forall p,region_checks valid no_marks p.
Proof.
fix rec 1;intros p;destruct p;cbn[region_checks no_marks];try exact Logic.I;try solve[apply rec|split;apply rec].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
Section Count.
Context {F:Type}(s:state 64 F)(n:N).
Definition union_sites(n:N):Prop:=forall u,reached merge_program s YyL u ->exists src c,Ya u(strlit "src")src/\Yj u src 24=panSem.Word c/\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@YiD F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YyL).
{ assert(D0:FLOOKUP Yh(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YyL,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src&c&Src&C&Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(Ye1 _ _ _ _(YLT _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c/\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->Yb2 merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YRt merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->Yb2 merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:QcT.YbM u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in*.
assert(Exact:QcT.YbM u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply Ykhl;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply Ykhl;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YHh _ finish _ 2 x Mx);[|exact(@Ye8 F _ YLT finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye7n c)Le)].
refine(@Ye7o F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(round_budget Small Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YI(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
 
Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->QcT.YbM s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YTQ;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(stage_budget M Small Sites Outer). }
pose proof(YRt merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in*;lia.
Qed.
End Count.
End QdoF.
Module QdoG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjm QjO Qc5 QN QT QJ Qaf Qax QGn QU Qaa QY Qbj.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_merge_tx_into_block).
Import asm.
Import Qaqi QXA QaH QDP Qak Qbw QarW QMm Qfw QdR Qay Qbe Qda.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QXK Qarb QaQ QaW QDP Qaq QZ QaB Qay Qag QgV QE2 Q7I QaY QaN Qg5 QlZ Qjw QGn Qac QdJX QQ Qb1 QdJW QeE Qas Qbq Qb9 QaI Qa9 Qa3 Qdi.
Local Opaque Yh evaluate.
Import Qvv Qaz QgF Qbs Qcm QaI Qcq Qf0 Q3e QdN6 QdN8 QdKy QdL0 QG QcT Qab.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya1 x bs pl rows n bo arr tx log builder ->YpO x ->YbM x merge_program QdVz.YlCo.
Proof.
intros M A Tables Empty.
destruct(YkwP x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(YkwW initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YkmD initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(QdoF.merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdoG.
Module QdoH.
Import QcR QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Import QcT.
Definition Ylk3 {F} root(s:state 64 F):=forall e,reached root s(Yi guestFn_destroy_storage)e ->QcT.YbM e(Yi guestFn_destroy_storage)8000000000000.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG QY3 Qcmn Qcmo.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QdNB Qli QjK QOj Q3l QX6 Qbo QSa Qao Qug Qax Qci Qaa QcT QaT.
Local Abbreviation getter:=(Yi guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:=
(forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->forall x,reached credit_body s writer_commit x ->exists en loaded value hp next,reached credit_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yuf credit_body.
Example wd_paths:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy wd_reach))(functions guestAst)=true/\
excludes_site YkX(no_destroy wd_reach)credit_body=true/\
forallb(YaG other_commit(in_list wd_reach))(functions guestAst)=true/\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qax.
Theorem cheap_through {F} names allow root(s:state 64 F):forallb(Yws names YkX allow)(functions guestAst)=true ->excludes_site YkX allow root=true ->code s=Yh ->
(forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ylk3 b(set_locals ls(dec_clock x))) ->Ylk3 root s.
Proof.
intros Closed Ok C All e At.
destruct(YsZ names YkX allow Closed root s(Yi guestFn_destroy_storage)e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->wd_writer_ready s ca ->Ylk3 credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out(Yn _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl&Cr&Sites&Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaU _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QGq.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr&aa&dd&ee&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh&Frame).
set(u:=set_locals ls0(dec_clock x))in*.
assert(A:Ya u(strlit "addr")ca/\Ya u(strlit "a")hp).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YP _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yd4S z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
exact(YkwZ u e bo arr idx w ca hp(path_mapped _ _ _ _ M At)
(YAH x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdoH.
Module QdoI.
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
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QpX Q3l QjK QJ QQ QN QT Qaa QcT.
Open Scope N_scope.
Import QdoH.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Import QcB.
Definition wd_clear:=(strlit "destroy_storage",8000000000000)::(strlit "decode_account_from_leaf",QdYW.leaf_cost)::QddT.decoder_rows.
Definition names_wd:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(Ykdz P)names_wd(YOJ P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(YbU root start)P ->YiD root start(YaW(wd_map P)).
Proof.
intro G;unfold wd_map;apply(Ykbj(Ykdz P) (fun w=>YiD root start(YaW w)) (fun w f=>Yke5 root start P w f)).
exact(Y1u root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map QjJ.rc(Qlq.cost(QjJ.known(wd_map P)sharp_rows)YgN 40 p[]).
Definition wd_credit_price:N:=450257744325091.
Print wd_credit_price.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(YbU root start)P ->wd_cost P p=Some n ->Yb2 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qlq.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qlq.Yajh root start YsM YgN YMM Yke4 sharp_rows _ 40 _ o(YVO F) (wd_env_ok _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):mapped s ->Ylk3 credit_body s ->YbM s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(YbU credit_body s)wd_clear).
{ constructor;[|constructor;[|apply QddT.decoder_given]].
intros ps p sh Lookup.
assert(E:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k).
refine(QpJ.YgH credit_body s "decode_account_from_leaf" _ _ _(Ye1 _ _ _ _(@QdYW.account_price F))).
vm_compute;reflexivity. }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdoI.
Module QdoJ.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QdM0 QcL.
Open Scope N_scope.
Import Q7I Qwl QaE QcS Qat QcL QT QN QQ QbR QmB Qau QcT QbM QyA Qv8 QbH Qoe QcB QAb Qa0Y QoP Qa3I QzH Qa3L QBJ Qtc Q4J QasB Qa5f Qa5i Qa5h QjZ QdP QaN QU Qc5 Qdi QaH QaG QaY QlZ Qtb QJ Qa5b Qa5g QgV QDv QE2 QT4.
Open Scope N_scope.
 
Definition credited:=YsM|+ (strlit "ws_account_leaf",QdYO.leaf_steps) |+ (strlit "decode_account_from_leaf",QdYW.leaf_cost) |+ (strlit "htab_set",QdVx.YlCk) |+ (strlit "get_code",QdYx.YlHs).
Lemma credited_good F:@Ydt F(YaW credited).
Proof.
unfold credited.
eapply QQI.Ykap;[|vm_compute;reflexivity|exact(@QdYx.YlHt F)].
eapply QQI.Ykap;[|vm_compute;reflexivity|exact(QdVx.YlCl F)].
eapply QQI.Ykap;[| |exact(@QdYW.account_price F)].
- eapply QQI.Ykap;[exact YMM| |exact(QdYO.YlG8 F)].
vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Definition account_plan:list step:=[Sink 300 "ws_get_account_optional";Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(Yks1 trial_text)account_plan(credited,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Ykrz trial_text(fst accounted) (snd accounted)60)60 Ydk[]).
Definition account_row_price:N:=Eval vm_compute in match row_price with Some n=>n|None=>0 end.
Print account_row_price.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan YsM sharp_rows cost known Ykrz Ydk.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Yks3 F _(trial_text_ok F));split;[exact(credited_good F)|exact(YVO F)]. Qed.
Theorem account_row_work F:@Yci F YI Ydk account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (Yks0 F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work YbJ.
 
Definition account_region_price tail:N:=YI YS9+(YI Ye8C+(1+(Ye81 account_row_price(YCT 24)Ydk+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YBK(YM4 root start)YbJ tail ->YBK(YM4 root start)YS9(account_region_price tail).
Proof.
intros Tables Tail;intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab&pos&Aw&Slot&Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YN8 _ _ _ _ _ Aw Slot V)as ->.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as<-.
apply(@Ye82 F root start _ Ydk YbJ pos account_row_price tail(YCT 24)).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YI YnQ+(YI Y9s+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YBK(YM4 root start)YbJ tail ->YBK(YM4 root start)YnQ(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QdoJ.
Module QdoK.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QdM0 QcL.
Open Scope N_scope.
Import Q7I Qwl QaE QcS Qat QcL QT QN QQ QbR QmB Qau QcT QbM QyA Qv8 QbH Qoe QcB QAb Qa0Y QoP Qa3I QzH Qa3L QBJ Qtc Q4J QasB Qa5f Qa5i Qa5h QjZ QdP QaN QU Qc5 Qdi QaH QaG QaY QlZ Qtb QJ Qa5b Qa5g QgV QDv QE2 QT4.
Open Scope N_scope.
Import QdoJ QEw QCa Q8f.
Definition wd_tail_cost:=YI YbJ+YkZE 0.
Lemma widen_empty {F} root(start:state 64 F)p key n:count_at_site root start p key 0 ->count_at_site root start p key n.
Proof.
intros Z s At M A;destruct(Z _ At M A)as(tab&pos&H&S&L);exists tab,pos;split;[exact H|split;[exact S|lia]].
Qed.
Theorem wd_builder {F} root(start:state 64 F):count_at_site root start YS9(strlit "aw") (YCT 24) ->YkZC root start 0 ->YkZl root start 0 ->YBK(YM4 root start)YnQ(builder_price wd_tail_cost).
Proof.
intros Acc Out Inn;apply builder_at.
- constructor;[exact Acc|apply widen_empty;exact Out|apply widen_empty;exact Inn].
- intros s r t k[R A]M;unfold wd_tail_cost;rewrite storage_tail_shape in R|-*.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ R);intros v V Rc u res j.
exact(YkZM root start 0 Out _ res u j(conj Rc A)M).
Qed.
Definition Ylk4:=Eval vm_compute in builder_price wd_tail_cost.
Print Ylk4.
Example wd_builder_price:builder_price wd_tail_cost=Ylk4.
Proof. vm_compute;reflexivity. Qed.
End QdoK.
Module QdoL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ Qat QaE QcS QbM QbR QmB QbH QcB QjZ QAb Qa5h Qau Qa5c Qa5Z Qa5f Q4X Qa5i QFb QT4 Q4e QUy Qi9 QaN QU QaY QaH Qa5b Qa5g QlZ Qtb QgV QDv QE2 QJ Qaa Qtc QDR.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QEw Q8f QdoJ QdoK QcT Q4J QdKy.
Lemma wd_env {F} (valid:prog 64 ->state 64 F ->Prop)b c:YBK valid(Yi guestFn_update_builder_from_tx)b ->YBK valid merge_program c ->YaN1 valid(YbqS b c).
Proof.
intros B C f ps p sh n L Q;unfold YbqS in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yh(strlit "update_builder_from_tx")=Some([],(Yi guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yh(strlit "merge_tx_into_block")=Some([],(Yi guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact C.
Qed.
Definition wd_inc_price:N:=6+Ylk4+QdVz.YlCo.
Example wd_inc_checked:YmC(YbqS Ylk4 QdVz.YlCo)0 YhS=Some wd_inc_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_inc_work {F} root(start:state 64 F):count_at_site root start YS9(strlit "aw") (YCT 24) ->YkZC root start 0 ->YkZl root start 0 ->
(forall st,reached root start merge_program st ->YbM st merge_program QdVz.YlCo) ->YBK(YM4 root start)YhS wd_inc_price.
Proof.
intros Ac Out Inn Price.
pose proof(wd_builder root start Ac Out Inn)as B;rewrite wd_builder_price in B.
assert(C:YBK(YM4 root start)merge_program QdVz.YlCo).
{ intros s r t k[At _]_;exact(Price s At r t k). }
refine(@QJ.YaN4 F(YM4 root start) (arena_check YTJ)_(counted_loop_extra(YbqS Ylk4 QdVz.YlCo)0)_(wd_env _ _ _ B C)YhS _ _ wd_inc_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Yate F YTJ _ _ _ _ Yatj S Ms A Step)].
- apply Yatg;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaED _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QdoL.
Module QdoM.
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
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QpX Q3l QjK QJ QQ QN QT Qaa QcT.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Import QdoI QdMy QdoL QbOI Qc2.
Definition wd_rates:=[(strlit "create_ether",wd_credit_price);(strlit "incorporate_tx_into_block",wd_inc_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=wd_inc_price+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\
wd_cost wd_rates wtail=Some wd_end_rate/\wd_cost wd_rates Qc2.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):Yb2 root start credit_body wd_credit_price ->Yb2 root start(Yi guestFn_incorporate_tx_into_block)wd_inc_price ->Yb2 root start withdrawal_iteration wd_iter_rate/\
Yb2 root start wtail wd_end_rate/\
Yb2 root start Qc2.fresh_tx_call 3706.
Proof.
intros Credit Inc.
assert(G:List.Forall(YbU root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor;[|constructor].
intros ps p sh Lookup;cbn[fst]in Lookup;rewrite YkwA in Lookup;injection Lookup as<- <- <-;exact Inc. }
destruct wd_rates_ok as(A&B&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|split;[exact(wd_cost_sound _ _ _ _ _ G B)|exact(wd_cost_sound _ _ _ _ _ G C)]].
Qed.
End QdoM.
Module QdoN.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdMy QdNI QdNH SiteTracker Qor Qeq Qci QgT QbOI.
Import QdoM QdOt QdoI QdoL QcT QDv Qat QdVA.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->Yb2 wb s(Yi guestFn_create_ether)wd_credit_price ->Yb2 wb s(Yi guestFn_incorporate_tx_into_block)wd_inc_price ->YbM s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply Yzq.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg2C start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yzq _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QdoN.
Module QdoO.
Import QcR QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG QY3 Qcmn Qcmo.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QdNB Qli QjK QOj Q3l QX6 Qbo QSa Qao Qug Qax Qci Qaa QcT QaT.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QdoH QdNE.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Ylk3 credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(Ykwe s x ca M Akey Pos R).
Qed.
End QdoO.
Module QdoP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Import QdoH.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdoO QjK QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Ygr rows(n2w j)44) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->Ylk3 credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yh)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybe s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- Ylk3 _ ?e=>set(en:=e)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzu;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdoP.
Module QdoQ.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Import QdoH.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdoO QjK QJ.
Import QdoP SiteTracker Qor Qeq Qbe Qci.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->Ylk3 credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Run))as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))as C.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuA s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YOD _ _=>set(b:=YOD)in*end.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yh)by exact C.
rewrite Cb in Look;pose proof(YbV 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(Qeq.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qci.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qeq.YFC _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdoQ.
Module QdoR.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdoO QjK QJ.
Import QdoP SiteTracker Qor Qeq Qbe Qci.
Import QdoQ Q0Q QdKz.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yas out(While withdrawal_guard withdrawal_iteration)x/\
withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfT withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhO(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhO(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhO(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(Ykll _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdoR.
Module QdoS.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdMy QdoR QdoQ SiteTracker Qor Qeq Qci QgT QbOI.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yi1 u ->reached Yi1 u wb s ->Yl s=Yl u ->Ya s(strlit "pl")pl ->YbR u bo arr pl rows n bs cell ->YcG u bs ->lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YSy YeaN Yi1 start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyU u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yh)by exact(YP _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qeq.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply Qeq.YFC in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg2C start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(Qeq.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qci.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAH mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:YiwZ b w).
{ apply(Ynp mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yiwj s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Ynp u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QdoS.
Module QdoT.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdoS QdNK QdoI QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem withdrawal_create_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->Yb2 wb sys(Yi guestFn_create_ether)wd_credit_price).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+2)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
assert(Seeds:YbY(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(YlO 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(Ykwk input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YfC in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkF8 _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)Yi1 caller)by exact(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ At)).
assert(Body:reached Yi1 caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(Yf0 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(Yf0 2 sys))by exact(eq_sym Frame).
intros st r t j Path Mt.
destruct(Ykwj sys st C Path)as(en&locals&ret&L&Ent& ->).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(YyU _ _ _ _ _ _ _ _ _ Ms Back Prior)
(Ynp _ _ _ Back Link)L locals ret Ent)as Cheap.
exact(wd_create _ Mt Cheap r t j).
Qed.
End Facts.
End QdoT.
Module QdoU.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdoG QB8 QdKy Qac QMm Qb1 QcT QQ.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys merge_program st ->YbM st merge_program QdVz.YlCo).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+2)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
assert(Seeds:YbY(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(YlO 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(YlO 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed&Base&Bad&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Path)as(p&inc&Mark&Seen&After).
pose proof(Yc4 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_&_&_&Only);rewrite Only in E.
assert(p=withdrawal_merge)as ->by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(YkwN inc _(YP _ _ C _ _ Seen)After)as(b&t&Build&Frame&Run&Same&Cl).
destruct(YeCg b t(YP _ _(YP _ _ C _ _ Seen)_ _ Build)Run)as(first&z&Visit&Entry&Loop&Tail&Keep&last&ret&T&F&Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold Yf0 in Cl;cbn[clock set_clock]in Cl;lia).
destruct(YkwI input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)as(Empty&bs&pl&rows&n&bo&arr&tx&log&builder&Group).
assert(Sf:Yl st=Yl z)by exact(eq_trans Same(Keep Empty)).
apply(wd_merge_bound(set_clock k s0)st bs pl rows n bo arr tx log builder M(Yn _ _ _ _ _ _ Root At)).
- change(Ya1(Yl st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(YpO(Yl st));rewrite Sf;exact Empty.
Qed.
End Facts.
End QdoU.
Module QdoV.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdoG QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdoI QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QdoN.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Import QdoT QdOp QdoU QdOo QdoL QdoN.
Theorem withdrawal_phase:phase_ok Withdrawals QdoN.withdrawal_cost.
Proof.
change(Yjx wb withdrawal_cost).
refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ YgS YcZ)(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))
(Yav _ _(Yav _ _(Ykyn YcZ Yfy)(Ykyo YcZ Yfy))
(Yav _ _(withdrawal_create_price YcZ Yfy)(withdrawal_merge_price YcZ Yfy))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)sys r t j Root Ms.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+2)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
assert(Seeds:YbY(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(YlO 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(Ykwk input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YfC in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Yb2 wb sys(Yi guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkZ8(set_clock k s0)x 0 M0 B U0 P0(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(YyU(Yf0 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget r t j).
Qed.
End Facts.
Eval vm_compute in QdoN.withdrawal_cost.
End QdoV.
Module QdoW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD.
Import Ast.
Import Qa7o QnN Qm7 Qa81.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import Qak QN QT Qaa QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI QPU Qa84 QaO Qa8A Qa89 Qa86 Qa87 Qa88 Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o.
Import alignment.
Import Qa8H Qa8J Qa8I Qfu Qa8K Qa8W Qa82 QnN Qa86 QoE QfI Qa8X Qqg Qn8 Qqo QeA QaZ QpB QfH QaP QbI Qa8h Qmt Qok Qa8i Qa8j Qa8k Qa8l Q5q Qa8m Qa8L QnL Qau Qa8n Qa8F Qa8G Qa8D QU Qa8o Qa0 Qk8 QaS Qa8p.
Import SourceSemantics.
Import Qw0 Qa8q Qa8s QhW Qa8t Qa8u Qa95 Qa96 Qa97 Qa98 Qa99 Qa9A Qa8w Qa8x Qa8y Qa8z Qa90 Qa91 Qa92 Qn8 Qqg QfI QnN.
Import Qa8v Qmx Qpo Qh1 Qfz.
Import Qa82 Qa8Y Qa9B Qa93 Qa8a Qa9C Qa9F Qaei Qa8d Qa8Z Qa88 Qm7 Qa81 Qa7o Qaw QeM Qdnj.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qik.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbEy.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->evaluate(YbGZ,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold Yxu in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yh(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yi guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbEk(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(Ysq(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YQ _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbEz in Run;pose proof(alloc_takes(strlit "buf")One YbEy buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbGY entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcQ s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=YoL n f.
Proof. unfold YoL;destruct(YbH7 n f)eqn:B;[lia|]. pose proof(YbH6 n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YpZ s compact clen cf ->YpZ s value vlen vf ->eval s(Ykp 48)=Some(ValWord value) ->eval s(Ykp 56)=Some(ValWord vlen) ->
(forall a,YbHZ node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YoL clen cf+YoL vlen vf ->evaluate(Yi guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YFo s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCA 2 YU8)(Seq(YCA 3 YUO)YbGZ),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydv _ _ _ _ _(fun a b v R=>Yun(YCA 2 YU8)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbHv _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(Ydv _ _ _ _ _(fun a b v R=>Yun(YCA 3 YUO)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbHv _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(YoL clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YpZ s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Ykp 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y78 frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yin(cells frame)(YnF(w2n st)200) ->Yin(cells frame)(YnF(w2n pad)136) ->
(YWR child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=YoL clen cf+w2n(Y30 child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yi guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YFo s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(YoL clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 40(n2w(YoL clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCA 2 YU8)(Seq(YCA 3 YUO)YbGZ),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydv _ _ _ _ _(fun a b v R=>Yun(YCA 2 YU8)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(YoL clen cf)) /\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YCA evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YU8,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Ykp 48)=eval s(Ykp 48))by(apply(YX3 s entry node 48 Node Ne);reflexivity).
destruct(YbJy entry mid(YoL clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y6i entry child=Y30 child tag len)by(unfold Y6i,YbJ7,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YU8=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybi key YU8 Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(Ydv _ _ _ _ _(fun a b v R=>Yun(YCA 3 YUO)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YCA evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YQ _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJK child tag len in let sz:=YbJM width 0 16 in
mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+YoL vlen vf+9<dimword 64 ->eval s(Ykp 160)=Some(ValWord value) ->eval s(Ykp 168)=Some(ValWord vlen) ->YpZ s value vlen vf ->
(forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y78 frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJO frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yin(cells frame)(YnF(w2n st)200) ->Yin(cells frame)(YnF(w2n pad)136) ->
(forall i,i<16 ->YWR(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yi guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+YoL vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YFo s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YFo st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCA 2 YU8)(Seq(YCA 3 YUO)YbGZ),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydv _ _ _ _ _(fun a b v R=>Yun(YCA 2 YU8)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry Yxu(n2w 0)).
{ unfold entry,Ya,Yxu;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YCA evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(Ydv _ _ _ _ _(fun a b v R=>Yun(YCA 3 YUO)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YCA evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YUO,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Ykp i)=eval s(Ykp i))by(intro;apply(YX3 s entry node i Node Ne);reflexivity).
pose proof(YbJn entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbJo entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybi(strlit "node")YUO eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybi(strlit "k")YUO eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Ykp i)=eval s(Ykp i))by(intro;apply(YX3 s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YpZ mid value vlen vf)by(apply(Y5s s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YQ _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ymk s sp(fr::rest) ->Ya s(strlit "nd")node ->YbI0 s fr node ->evaluate(YEZ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGe in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Ykp i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykp;cbn[eval];rewrite(Ybe entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ymk s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK2 s fr node ->evaluate(YEZ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHb _ _ _ _ _ _ _ _ _ _ YbGe L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Ykp i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykp;cbn[eval];rewrite(Ybe entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK1(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbK0;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret
Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ymk s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK9 s fr node ->evaluate(YEZ,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHb _ _ _ _ _ _ _ _ _ _ YbGe L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Ykp i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykp;cbn[eval];rewrite(Ybe entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbJb(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(YbJd _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbJc _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdQG root start ->mapped u ->reached root start Y6N u ->Ymk u sp(fr::rest) ->evaluate(YEZ,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]);
[exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdoW.
Module QdoX.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8 Qek Qel Qni Qke QdJI QdJG QdJK QDi QdJP QdJQ Qmx Qaea QCt QjJ Qqd Qav Qaj Qe4.
Import panSem.
Import Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD Qa7p Qa7x QG Qa7o Qa7y Qaf Qa7z QaN Qrm.
Import Qaeg Qaef Qaed Qmx Qa8d Qo2 Qau Qab QnL QdU Qhm Qm7 QaO.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qpo Qjy Qau QEl QdJP Qa8d Qa8Z Qp8 Qa8c Qaeh Qaef QnL Qa83 Qnf QDv Qaei Qo2 QaJJ QoP Qdnj QdoW.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition nd_e:exp 64:=match YiB with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match YiB with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:YiB=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq YwH Y6N)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table YwH with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YXO with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table YwH=Some scan_price/\cell_body walk_table YXO=Some push_price/\
arena_check grows YwH=true/\arena_check grows YXO=true/\arena_check grows YcA0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YI Y6N+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows YiB=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price YiB YwH nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->YbM(set_var k v s)q n) ->YbM s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Yq4 k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->YbM s p b ->YbM s(If e p q)(YI(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite Ya7 in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?Ya7 in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaL YI p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold Yji in K;cbn[option_map]in K;assert(Eq:k=YI(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI6 root start.
Hypothesis Sites:YdQG root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start YiB s ->mapped s ->Y8 s ->Ymk s sp(q::rest) ->evaluate(YiB,s)=(None,t) ->source_work YI YiB s=Some k ->exists next after,Ymk t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown YiB s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(YdV _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg4 _ _ _ Tag)as(kd& ->).
destruct(YdV _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdV _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya3 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbL q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Ymk entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start Y6N mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbI4 entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YQ _ _ _ _ Scan Me)as Mm.
pose proof(grown YwH entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcQ s _ _))with(room last)in Mono|-*.
destruct(YbI5 entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold Y6N in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb6a)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-  
pose proof(YbHy mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbI7;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya3 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcA0 fin last None G3(YQ _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-  
assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,Ymk last next(new::q::rest)).
{ destruct(YbFb entry mid YwH _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbI _ _(Ybx _ 4)YwH(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbFo mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbI7;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:YbM s YiB push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply Yzq;[exact(fun r1 t1 k1 E1 N1 W1=>YkXq F _ _ _(YkXw F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(YwH,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold Y6N;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>YkXq F _ _ _(YkXw F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdoX.
Module QdoY.
Import Qmx Qaeh.
Import QahU Qrr QGO.
Import Q7H QahO QahP Qagy Qagn QafK QafO.
Import Qaf1 Q0v Qjd QqB Qjj Qia Qna Qm6 QXs QmX Q0q QmW Q8v QafJ Qaf2 Qaep Qaex Qaey QBS Qaf0.
Import Qael Qaet Qaeu Qaei Qao SiteTracker QT QU Qac QQ Qav Qaj Qc8 Qch.
Import QXI QZp QAJ Qv5 Qct Qek QHj Qel Qr5 QcIG Qbx Qcc QaX QgC Qxc Qlp QoN Qiq QkA Qai QbG QaM QDn Qrk Qaa Qba Qcg Qa1 QbE Qcv Qbz QG QN Qap QaF QaK QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QMR Qju Qagy Qw7 Qrk QAF.
Import Q9I Qjv QrW Qet Qb2 Q7H Q8v QAJ QgS QbV Qeh QVP Qakj Qh4 Qjc QqB Qa8 Qyu Qai Qna Qaa QaK.
Import QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q QaMv QbG QJ QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QOf QAP QarI.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8 Qek Qel Qni Qke QdJI QdJG QdJK QDi QdJP QdJQ Qmx Qaea QCt QjJ Qqd Qav Qaj Qe4.
Import panSem.
Import Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD Qa7p Qa7x QG Qa7o Qa7y Qaf Qa7z QaN Qrm.
Import Qaeg Qaef Qaed Qmx Qa8d Qo2 Qau Qab QnL QdU Qhm Qm7 QaO.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qpo Qjy Qau QEl QdJP Qa8d Qa8Z Qp8 Qa8c Qaeh Qaef QnL Qa83 Qnf QDv Qaei Qo2 QaJJ QoP QdoW QdoX Qa6R QcA QfN QcJ QtT QzR Qdnj.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition rate:N:=120000000000000.
Local Opaque walk_table YiB.
Fixpoint straight(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Seq x y|If _ x y=>straight x&&straight y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|While _ b=>straight b|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBc _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st ->E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as<- _;exact I].
destruct(negb _);[|injection E as<- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as<- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+destruct out;try contradiction;injection E as<- _;exact I.
+pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight YiB=true/\straight(While YiT YiB)=true.
Proof. Local Transparent YiB. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YiB.
Lemma rate_checked:walk_row+push_row+8<=2*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YI(While YiT YiB)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth YiT.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI6 root start.
Hypothesis Sites:YdQG root start.
Hypothesis Size:YbFl root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:Ymk s sp frames ->eval s YiT=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent YiT.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[YiT Yyf eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:Ymk s sp[] ->eval s YiT=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[YiT Yyf eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque YiT.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While YiT YiB)s ->mapped s ->Y8 s ->Ymk s sp frames ->evaluate(While YiT YiB,s)=(None,t) ->source_work YI(While YiT YiB)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s YiT)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YiB,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaL YI YiB(dec_clock s))as[j J].
rewrite<-?Ya7,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YiB P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Yk8]in W;destruct(YaL YI(While YiT YiB)u)as[h H];rewrite H in W.
assert(Next:reached root start(While YiT YiB)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YQ _ _ _ _ B M) (YbGl(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Yji YoM YzA]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;nia.
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While YiT YiB)s ->mapped s ->Y8 s ->Ymk s q[q] ->pays rate s(While YiT YiB)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdoY.
Module QdoZ.
Import Qmx Qaeh.
Import QahU Qrr QGO.
Import Q7H QahO QahP Qagy Qagn QafK QafO.
Import Qaf1 Q0v Qjd QqB Qjj Qia Qna Qm6 QXs QmX Q0q QmW Q8v QafJ Qaf2 Qaep Qaex Qaey QBS Qaf0.
Import Qael Qaet Qaeu Qaei Qao SiteTracker QT QU Qac QQ Qav Qaj Qc8 Qch.
Import QXI QZp QAJ Qv5 Qct Qek QHj Qel Qr5 QcIG Qbx Qcc QaX QgC Qxc Qlp QoN Qiq QkA Qai QbG QaM QDn Qrk Qaa Qba Qcg Qa1 QbE Qcv Qbz QG QN Qap QaF QaK QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QMR Qju Qagy Qw7 Qrk QAF.
Import Q9I Qjv QrW Qet Qb2 Q7H Q8v QAJ QgS QbV Qeh QVP Qakj Qh4 Qjc QqB Qa8 Qyu Qai Qna Qaa QaK.
Import QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q QaMv QbG QJ QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QOf QAP QarI.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8 Qek Qel Qni Qke QdJI QdJG QdJK QDi QdJP QdJQ Qmx Qaea QCt QjJ Qqd Qav Qaj Qe4.
Import panSem.
Import Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD Qa7p Qa7x QG Qa7o Qa7y Qaf Qa7z QaN Qrm.
Import Qaeg Qaef Qaed Qmx Qa8d Qo2 Qau Qab QnL QdU Qhm Qm7 QaO.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qpo Qjy Qau QEl QdJP Qa8d Qa8Z Qp8 Qa8c Qaeh Qaef QnL Qa83 Qnf QDv Qaei Qo2 QaJJ QoP QdoW QdoX Qa6R QcA QfN QcJ QtT QzR.
Import Qqx Qtb QdoY Qdnj.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yi guestFn__node_rlp_fill)st ->Y8 st) /\
YdQG QG.entry_call start/\YbI6 QG.entry_call start/\YbFl QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS YkOE)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdzC input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRn(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSZ start).
{ apply(YdY9 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdSc input ctxt s0 k D Sites(YdSk input ctxt s0 k D)Entries P)as Measured.
pose proof(YdRk start M B Sites)as Fill;pose proof(YdQH QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdQF start M Fill Pres)]]]].
Qed.
Local Opaque Yh source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YGg with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YGg=Seq(While YiT YiB)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yi guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yi guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yi guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yi guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yi guestFn__node_rlp_fill)=Some fill_paid/\
heap_quote rate full no_marks fill_only(Yi guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yi guestFn_node_hash)=Some hash_paid/\
heap_quote rate full no_marks hash_only(Yi guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yi guestFn__node_rlp_fill)=[(YGg,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yh(strlit "node_rlp")=Some([(strlit "node",One)],(Yi guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yh(strlit "node_hash")=Some([(strlit "node",One)],(Yi guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yh g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yh f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yi guestFn_mpt_root)root_paid.
Proof.
refine(YbT _ _ _(Yav _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yh f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YGg tail_price).
{ intros s R M;destruct(YdPx start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YQ _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yi guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yi guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb1a P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yi guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdoZ.
Module Qdoa.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdnj Qa6R.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
 
Lemma work_more {F}(s:state 64 F)p a b:YbM s p a ->a<=b ->YbM s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YTr(count_word "sw") (YTr zero(1+((scan_cost(below(strlit "i") (var "cap"))YuV r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(Yb6S(globals s))as H;destruct(_<? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(Yi guestFn_mpt_root)z ->forall f ps p sh n s,FLOOKUP Yh f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
pose proof Yb1c as D0;revert D0 P;generalize(Yi guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _<- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOZ) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)YuV) (fun r1=>bind(region_quote no_marks no_loops callee YGM) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YTx) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Wit:Yb2 root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row YuV YGM account_row YkOZ YkOc YTx scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkOY(YkOg r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkOg;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YN8 _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(Y0M "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YOt;[discriminate|apply YBF].
+exact(YBF _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YQ _ _ _ _ Run M)(YkOf u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkOZ t ->paid C root start YYk(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkOY(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YBF.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YQ _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YuV r1 ->Yb2 root start YGM r3 ->Yb2 root start account_row r4 ->Yb2 root start YTx e ->Yb2 root start YJq(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbM s YJq(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YTs root start);[exact R|];intros v V R1.
pose proof(YN8 _ _ _ _ _ Tab Slot V)as ->.
apply(YTs root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YOt;[discriminate|apply YBF]).
rewrite E2 in R2|-*.
apply Yzq.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YuV pos r1 L _ small _ _ _ Row1 _ M(YBF _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0M "cap" YuV pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkOP(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkOQ;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yi guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yh(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yi guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YOt;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2G;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YGM YkOV pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y0M "cap" YGM pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBF|apply YOt;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YTs root start);[exact R6|];intros av AV R7.
pose proof(YN8 _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2G;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YTx apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y0M "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBF|apply YOt;[discriminate|apply YBF]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
Local Opaque region_quote heap_quote YJq YYk mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:marked_regions(mark_at "pass" a)YuV=[(YYk,a)] /\ marked_regions(mark_at "cap" b)replay=[(YJq,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YRt root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YYk(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start YuV r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YRt root start _ _ replay n Env _ Q);apply YTQ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdoa.
Module Qdob.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdn7 QwV Qdnj QdS1 Qdoa QeO QKa QMp QKq QSz Qdn8 Qzi QeM.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Opaque root_lookup.
 
Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbM(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall body ls rt v z j,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YI body(set_locals ls(dec_clock s))=Some j ->PostV v) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->mapped s ->pays C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
End WithPost.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition mslot n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min")then Some n else None|_=>None end.
Definition hot_slot:=fst(List.hd(panLang.Skip,0) (marked_regions(mslot 0)slot_row)).
Definition enc_slot:=YkOS 1 hot_slot.
Definition make_slot:=YkOS 1 enc_slot.
Definition copy_slot:=YkOS 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[]end.
Definition enc_target:=match enc_slot with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition enc_source:=match enc_slot with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma slot_shapes:hot_slot=DecCall(strlit "n")One(strlit "u256_to_be_min")min_args enc_slot/\
enc_slot=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot/\
make_slot=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions(mslot n)slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=YI make_slot+(84+(b-C*40)).
Definition enc_fee C b:=YI enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=YI hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:YiD root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot(slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1&E2&E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C(YF0 0 32) (strlit "n")One(strlit "u256_to_be_min")min_args enc_slot s 10000(enc_fee C b)0 _(grows_takes s(strlit "u256_to_be_min")min_args M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(Ylgy s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot u 1440(make_fee C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+intros body ls rt En;exact(Ylgz u enc_target enc_source(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YBF) (proj2 Post)En).
+intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot m 84 b 40 _(args_take m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
*intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
*intros last t val ->Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End Qdob.
Module Qdoc.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdnj Qdoa QeO QKa QMp QKq QSz Qdob.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Lemma mpt_code:Y08 "mpt_from_witness" mpt_in.
Proof. unfold Y08;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)YuV)).
Definition funding_tail:=YkOS 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)YuV=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YYk,n)].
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
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Wit:Yb2 root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YHq _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Definition low_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOZ) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)YuV) (fun r1=>bind(region_quote no_marks no_loops callee YGM) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YTx) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Yb2 root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YRt root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YYk(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuV r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YRt root start _ _ replay n Env _ Q);apply YTQ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdoc.
Module Qdod.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import QeO QTN Qdnj.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:Yff C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le&Heap).
assert(Up:Qfg.room s+depth<=room s)by(unfold Qfg.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=Qfg.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low&H);destruct(YkgO low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(YAd t hq Hq Hi)as Eq;unfold Qfg.room,room,lift in*;destruct(N.ltb_spec(w2n Yz)(Ysq(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in*;rewrite(Low eq_refl);nia.
Qed.
End Qdod.
Module Qdoe.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qqx Qdnj Qad QeM.
Definition cap_mark(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Theorem cap_arenas {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YJq u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkO cap_mark start u YJq lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma cap_space {F}(s:state 64 F):Y8 s ->Qdnj.room s<=251658241+depth.
Proof.
intros(hp&fp&sp& (Ph&_) &Low&High&_).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold Qdnj.room,lift,Ysq;rewrite Ph;cbn[ValWord];change(w2n Yz)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End Qdoe.
Module Qdof.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdnj Qa6R.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdoa.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition heap_cap_cost r1 r3 r4 w e L c:=YTr(count_word "sw") (YTr zero(1+((scan_cost(below(strlit "i") (var "cap"))YuV r1 L+c*(251658241+depth))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Wit:Yb2 root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YJq s ->room s<=251658241+depth.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YuV r1 ->Yb2 root start YGM r3 ->Yb2 root start account_row r4 ->Yb2 root start YTx e ->Yb2 root start YJq(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbM s YJq(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YTs root start);[exact R|];intros v V R1.
pose proof(YN8 _ _ _ _ _ Tab Slot V)as ->.
apply(YTs root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YOt;[discriminate|apply YBF]).
rewrite E2 in R2|-*.
apply Yzq.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YuV pos r1 L _ small _ _ _ Row1 _ M(YBF _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y0M "cap" YuV pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact Initial. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YQ _ _ _ _ Run M)as M3.
pose proof(YkOP(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkOQ;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yi guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yh(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yi guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YOt;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2G;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YGM YkOV pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y0M "cap" YGM pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YBF|apply YOt;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YTs root start);[exact R6|];intros av AV R7.
pose proof(YN8 _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2G;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YTx apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y0M "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YBF|apply YOt;[discriminate|apply YBF]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End Qdof.
Module Qdog.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qcn QbL Qco Qax Qfl QfE QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qdnj Qdoa QeO QKa QMp QKq QSz Qdob.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qdoc Qdof.
Definition low_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkOZ) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)YuV) (fun r1=>bind(region_quote no_marks no_loops callee YGM) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YTx) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y4b root start L.
Hypothesis Env:YiD root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Yb2 root start(Yi guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yi guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YJq s ->room s<=251658241+depth.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YRt root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YYk(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuV r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YRt root start _ _ replay n Env _ Q);apply YTQ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdog.
Module Qdoh.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMl QLQ Qe4 QjZ QEl QL0 QdVi QeO QTN QdoY QdoZ Qdnj Qdoa Qdoc Qdod.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qav Qc8 Qch Qe4 Qdoe Qdog.
Definition Ylk5:N:=Eval vm_compute in match low_root_calc table_limit rate root_paid(over cached)YUT with Some n=>n|None=>0 end.
Lemma Ylk6:low_root_calc table_limit rate root_paid(over cached)YUT=Some Ylk5/\dead_cost replay<=Ylk5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Eval vm_compute in Ylk5.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over YUT Ylk5 cached.
Theorem state_root_low:phase_ok StateRoot Ylk5.
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ) (Yav _ _ Ykoc(Yav _ _ cached_prices_ok(Yav _ _ YkeR(Yav _ _(funded_mpt _ rate_covers)root_heap_paid)))))).
intros input ctxt s0 k((D&Facts) &Counts&Env&Bw&Fund&Rootp)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ya7 in Work;exact(N.le_trans _ _ _(Ykoa _ _ en j Z Work)(proj2 Ylk6)).
- refine(funded_root_paid replay en table_limit rate YUT root_paid(over cached)_(Counts en At _)_ _ _ _ _ _ _ _(proj1 Ylk6)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+intros s1 As;apply cap_space.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites))as(Un&P).
exact(cap_arenas _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
Qed.
End Qdoh.
Module Qdoi.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
 
Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply Yvx in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YkSD in G by assumption;discriminate G].
rewrite YkSC in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YAJ in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite YkSC in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcR,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcR,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*Yje+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->Ytk(YiL(w2n e))*w2n k<=164*Yje/\YiL(w2n e)<=300+20*Yje.
Proof.
intros P Pos;apply Y7G in P;unfold Ytk,step_price,YiL,YVb,Yje in*.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
 
Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\
(w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+Ytk m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+Ytk m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YVb+90 ->b<=h+Ytk m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+Ytk m*l+step_price m*(k-l) ->l<=k ->a<=h+Ytk m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=Ytk m*(k-l))by(apply N.mul_le_mono_r;unfold Ytk;lia).
assert(Ytk m*k=Ytk m*l+Ytk m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+Ytk m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+Ytk m*k.
Proof.
intros A L B Hh;assert(Ytk m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold Ytk;lia).
assert(Ytk m*k=Ytk m*l+Ytk m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e|- _=>let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];try match goal with Pd:_<=_+Ytk _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,Yje,YVb in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YVb in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=apply(Yfm(far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]]
|repeat match goal with H:_<=_+Ytk m*_+step_price m*_|- _=>clear H end;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold YAB;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->goes YkSI 40 YkSF(YAB n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\inside dst(w2n n*w2n e) /\l=YAB n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YAB,YkSI;cbv beta iota delta[YkSF guestFn_sort_elems Yi panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(Yfm(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YAB n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+Ytk(YiL(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold YAB;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;far_loop(YAB n W src(ValWord dst) (ValWord e)kind) (YiL(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply YkSG in G2;destruct G2 as[G2 G3];rewrite YkSC in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YAB n W src(ValWord dst) (ValWord e)kind) (YiL(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YAB n W src(ValWord dst) (ValWord e)kind) (YiL(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+assert(Size:inside dst(w2n n*w2n e)).
{ assert(D:w2n n<=w2n L)by(apply signed_false in G;[lia|lia]).
replace(w2n n)with(w2n L)by lia;exact InL. }
walk;first[exact Size|far_cost|reflexivity].
Qed.
End Qdoi.
Module Qdoj.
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
Import Qa1 Qgu QaE Qat QcL QT QN Qh0 QoQ Qgt QlK QaFJ QaFI QoP Qsz QJl QaFK QaFN QaFL Qa6D Qw9 Qyn Qzi Qnx QbM QbR QFc QdIy QFv QJ QtN QU QaO QaFO QaFP Qa6E QaF7 Qjb QcS QcT QQ QdIz Qdoi QwV QdLg.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Import Qad Qdmg.
Definition short_price(r:N):N:=6000000000000.
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YAB n(YUC x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x=0 ->w2n(Yab dst(n*e)%w)<=w2n Yz ->15<w2n e ->QcT.YbM s(Qa6E.YAg Qa6E.Ytl) (short_price far_price).
Proof.
intros M En Small Ex Alloc Pos r t k E Nt K;subst x.
destruct(N.le_gt_cases(w2n n*w2n e)251658240)as[Fits|Large].
{ pose proof(YkSO(F:=F)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSH(ValWord e))with(YiL(w2n e))in B.
refine(N.le_trans _ _ _ B _).
unfold YLx,QaF7.row_cost,YT4,Ytk,step_price,YVb,YiL,short_price.
change(YI(Qa6E.YAg Qa6E.Ytl))with 4.
pose proof(N.le_min_l(w2n e)Yje);nia. }
set(R:=far_price).
set(inv:=fun(st:state 64 F) (d:N)=>st=s/\d=1).
eapply N.le_trans with(m:=QaF7.row_cost Qa6E.Ytl R 1);[|vm_compute;discriminate].
eapply(Ynt YI(fst Qa6E.Ytl) (snd Qa6E.Ytl)inv R);
[|split;reflexivity|exact E|exact Nt|exact K].
intros st d bit res u(-> & ->)G Nz Fuel Run Good.
destruct(YaL YI(snd Qa6E.Ytl) (dec_clock s))as(h&Hh).
assert(Map':mapped(dec_clock s))by exact M.
assert(W0:=YJf F(dec_clock s)).
pose proof(far_goes n(YUC 0) (ValWord src)dst e kind {|wm:=memory(dec_clock s);wg:=FLOOKUP(globals(dec_clock s))|} Small(Ybs9 0 ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' En W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_&Size& ->).
pose proof(YlgN _ _ _ Alloc Size);lia.
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->w2n(Yab dst(n*e)%w)<=w2n Yz ->loop_price(fst Qa6E.Ytl) (snd Qa6E.Ytl)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(short_price far_price).
Proof.
intros Small Pos Alloc G s M En _.
assert(En':env_is s(YAB n(YUC 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAB;cbn[assoc].
destruct(Yey x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small eq_refl Alloc Pos).
Qed.
Definition far_sort:N:=short_price far_price+YiL Yje+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ygf 100);(strlit "alloc",priced(fun _=>100)YlgL);(strlit "heap_release",Ygf 100);(strlit "bal_sort_gt",Ygf YVb);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiL(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YkS3 F)|exact(YlgM F)|exact(YkS4 F)| |exact(YkRy F)].
refine(YxX F(strlit "bal_sort_gt")_ _ _ _ _(YkSE(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yi guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=short_price far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,YiL c<=YiL Yje)by(intro c;unfold YiL;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPQ C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;cbn[YlgL]in*;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiL ?c|- _=>lazymatch c with Yje=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfm(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvx in G;rewrite YkSD in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiL ?c|- _=>lazymatch c with Yje=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YX2+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yi guestFn_sorted_keys32));[tables;[exact(YkrG F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End Qdoj.
Module Qdok.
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
Import Qa1 Qgu QaE Qat QcL QT QN Qh0 QoQ Qgt QlK QaFJ QaFI QoP Qsz QJl QaFK QaFN QaFL Qa6D Qw9 Qyn Qzi Qnx QbM QbR QFc QdIy QFv QJ QtN QU QaO QaFO QaFP Qa6E QaF7 Qjb QcS QcT QQ QdIz Qdoi QwV QdLg.
Open Scope N_scope.
Import Qad Qdmg Qdoj QdIz.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(short_price far_price)(YLx(YT4(YiL(w2n e))(w2n n)))else 0)+(if w2n n<?half then YiL(w2n n*w2n e)else 0)+1000|_=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->w2n(Yab dst(n*e)%w)<=w2n Yz ->loop_price(fst Qa6E.Ytl) (snd Qa6E.Ytl)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(N.min(short_price far_price)(YLx(YT4(YiL(w2n e))(w2n n)))).
Proof.
intros Small Pos Alloc G s M En _.
assert(En':env_is s(YAB n(YUC 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAB;cbn[assoc].
destruct(Yey x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small eq_refl Alloc Pos r t k E Nt K)as A.
pose proof(YkSO(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSH(ValWord e))with(YiL(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yi guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:YiL(w2n(n*e)%w)<=YiL(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold YiL;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=YiL(w2n n*w2n e))in*.
assert(EC:w2n n<half ->L0=N.min(short_price far_price)(YLx(YT4(YiL(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
set(C1:=if w2n n<?half then Cp else 0)in Hx,Hr.
assert(CS:w2n n<half ->C1=Cp)by(intro S;unfold C1;rewrite(proj2(N.ltb_lt _ _)S);reflexivity).
clearbody L0 Cp C1.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- specialize(CS Small);subst C1;apply(YkPQ L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite(EC Small);apply near_loop_price;cbn[YlgL]in*;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiL(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfm(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvx in G;rewrite YkSD in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk.
all:try solve[first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia].
all:assert(Same:bool_decide(p=p)=true)by(apply bool_decide_spec;reflexivity).
all:match goal with H:context[word_cmp NotEqual ?px ?px] |- _=>cbn[word_cmp]in H;rewrite Same in H;exact(False_rect _(H eq_refl))end.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(YiL(w2n n*w2n e)<=YiL Yje)by(unfold YiL;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:YiL 40=1100)by(vm_compute;reflexivity).
assert(Cn:YiL(w2n n*40)<=300+800*w2n n)by(unfold YiL;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(YiL(w2n n*40)<=YiL Yje)by(unfold YiL;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YLx(YT4 1100(w2n n))<=50000+240000*w2n n).
{ unfold YLx,QaF7.row_cost,YT4,Ytk,step_price,YVb.
assert(S:YI(Qa6E.YAg Qa6E.Ytl)<=20)by(vm_compute;discriminate).
generalize dependent(YI(Qa6E.YAg Qa6E.Ytl));intros c S;lia. }
lia.
Qed.
End Qdok.
Module Qdol.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qaa QJ Qdok QdVI.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=1000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(YcR+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcR/\1<=w2n c/\w2n d+w2n c<=YcR+50/\k<=310000000000000+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=6622099159860.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite<-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:YiL n<=300+20*n.
Proof. unfold YiL;lia. Qed.
Lemma string_affine n:YsN n<=800+20*n.
Proof. unfold YsN;lia. Qed.
Lemma string_cap n:YsN n<=800+20*31104957928.
Proof. unfold YsN,Yje;lia. Qed.
Import QdVN.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YlBj ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yi guestFn_htab_has)s ->evaluate(Yi guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yi guestFn_htab_has)s=Some k ->k<=YlBj.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->QdVM.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yh(strlit "htab_has"))=Some(Yi guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(YkrI F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YlC8 read_limit.
Definition read_fee:N:=1255862677210.
Lemma get_low F:@Qgt.spec_ok F(strlit "htab_get") (Ygf read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yh(strlit "htab_get")=Some(ps,(Yi guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);eapply YxX;[exact D|].
exact(@QdKG.YLT F _ _ _ _ _ D QX6.Ykhs).
Qed.
Definition Ylk7:spec:=fun _ w kx kr=>(forall k,k<=read_fee ->kx k) /\forall v w' k,k<=1000000000 ->kr v w' k.
Definition Ylk8 {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yi guestFn_htab_get)s ->evaluate(Yi guestFn_htab_get,s)=(Some(panSem.Return v),t) ->source_work YI(Yi guestFn_htab_get)s=Some k ->k<=1000000000.
Lemma Ylk9 F root(start:state 64 F):Ylk8 root start ->QdVM.spec_ok root start(strlit "htab_get")Ylk7.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yh(strlit "htab_get"))=Some(Yi guestFn_htab_get))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(get_low F ps _ sh Eq s w vs(fun k0=>k0<=read_fee)(fun _ _ k0=>k0<=read_fee)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsN(w2n n)|_=>0 end)YPe);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YGf vs)v));
(strlit "rlp_put_u256",priced(fun _=>YkSA) (fun vs v=>written 1 41(YGf vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YF0 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YGf vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiL(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygf 100);(strlit "heap_release",Ygf 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>YX2) (fun _=>local_rows));
(strlit "htab_get",Ylk7);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YZx(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):YlC6 root start(Yi guestFn_htab_keys)local_rows ->quick_members root start ->Ylk8 root start ->QdVM.specs_ok root start encode_table.
Proof.
intros R Quick Gets;unfold encode_table;repeat refine(QdVM.specs_cons root start _ _ _ _ _).
all:try exact(QdVM.specs_nil root start).
all:try exact(YlC9 root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:try exact(Ylk9 F root start Gets).
all:refine(QdVM.lift_spec root start _ _ _).
exact(YkS0 F). exact(YkRu F). exact(YkSB F). exact(YkRp F). exact(YkRv F). exact(YkRy F).
exact(YkS3 F). exact(YkS4 F). exact(sorted_keys_spec F). exact(YkS5 F). exact(sort_sized_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcR+100.
Lemma small_add(x:word 64)k:w2n x<=YcR+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y3x;unfold wrap,YcR in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcR+1000 ->w2n y<=YcR+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcR in*;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcR ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcR+1000 ->let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcR+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcR in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcR in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcR in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,YcR in*;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with|H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
|H:local_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H|H:key_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with|- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with|- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=10622099159960.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with|H:written _ _ _ ?v|- _=>is_var v;unfold written,YGf in H;destruct H as(? &_)
|H:written _ _ _ _|- _=>unfold written,YGf,YF0,panSem.ValWord in H;destruct H as(? & ? & ?)
|H:YF0 _ _ _|- _=>unfold YF0,panSem.ValWord in H;destruct H as(? & ?)
|H:YPe _ _|- _=>unfold YPe in H;destruct H as(? & ? & ? & ? & ?)
|H:_<=YsN ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H|H:_<=sort_by ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H|H:_<=YiL ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YkSA,get_price,read_fee,YX2,far_sort_cost,YcR in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:YsN(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YZx[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yi guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yi panLang.body].
Ltac sums:=repeat match goal with| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcR in*;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcR in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcR in*;lia)In)as(L1&L2&L3);try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold YcR in*;lia)
|H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold YcR in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcR+_|- _=>match A with|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcR in*;lia)
|context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcR in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcR+9|- _=>generalize dependent x;intros end;try payload.
End Qdol.
Module Qdom.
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
Import Qa1 Qgu QaE Qat QcL QT QN Qh0 QoQ Qgt QlK QaFJ QaFI QoP Qsz QJl QaFK QaFN QaFL Qa6D Qw9 Qyn Qzi Qnx QbM QbR QFc QdIy QFv QJ QtN QU QaO QaFO QaFP Qa6E QaF7 Qjb QcS QcT QQ QdIz QdLf QwV QdLg.
Open Scope N_scope.
Import QdLh QdIz.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YLx far_price)(YLx(YT4(YiL(w2n e))(w2n n)))else 0)+YiL(w2n n*w2n e)+1000|_=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->0<w2n e ->loop_price(fst Qa6E.Ytl) (snd Qa6E.Ytl)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(N.min(YLx far_price)(YLx(YT4(YiL(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YAB n(YUC 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAB;cbn[assoc].
destruct(Yey x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(YkSO(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSH(ValWord e))with(YiL(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yi guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:YiL(w2n(n*e)%w)<=YiL(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold YiL;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=YiL(w2n n*w2n e))in*.
assert(EC:w2n n<half ->L0=N.min(YLx far_price)(YLx(YT4(YiL(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPQ L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite(EC Small);apply near_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiL(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfm(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvx in G;rewrite YkSD in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiL(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(YiL(w2n n*w2n e)<=YiL Yje)by(unfold YiL;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=YiL Yje+1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:YiL 40=1100)by(vm_compute;reflexivity).
assert(Cn:YiL(w2n n*40)<=300+800*w2n n)by(unfold YiL;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(YiL(w2n n*40)<=YiL Yje)by(unfold YiL;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YLx(YT4 1100(w2n n))<=50000+240000*w2n n).
{ unfold YLx,QaF7.row_cost,YT4,Ytk,step_price,YVb.
assert(S:YI(Qa6E.YAg Qa6E.Ytl)<=20)by(vm_compute;discriminate).
generalize dependent(YI(Qa6E.YAg Qa6E.Ytl));intros c S;lia. }
lia.
Qed.
End Qdom.
Module Qdon.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdJ0 QdLq.
Import finite_map alist.
Import QdLj QdLl QdLr QdJW Qad Q4J Qdom.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Import QdOx Qdol.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(YcR+10000-w2n(YGf vs+n2w 9)%w) ->kx k) /\forall v w' k,account_out(YGf vs)v k ->kr v w' k.
Definition outer_sort_cost:N:=4852995536578124.
Lemma outer_sort_literal:QdLh.far_sort=outer_sort_cost.
Proof. reflexivity. Qed.
Definition account_turn:N:=320000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdOx.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- YkzK _ _ _ _=>unfold YkzK;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with|- YkrK _ _ _ _=>unfold YkrK;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec,YGf;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs)w k) ->goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Ysi va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs/\
inside(YgZ w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
pose proof(YkrF _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdLf.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6y j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:YkrJ _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YkrE in R;pose proof(YkrD _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Ysi va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs/\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
pose proof(YkrM _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdLf.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6y j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite YkrO in R;pose proof(YkrL _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Definition pair_limit:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+Yyh*(pair_limit+1) ->kx k) ->
(forall i total' w' k,k<=h+10+Yyh*pair_limit ->kn((strlit "total",ValWord total')::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\a0<=h+Yyh*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold pair_limit;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
split;[apply Hx;unfold after,Yyh,pair_limit,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdLf.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6y i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yyh,get_price,pair_limit,rows_cap in*;split;lia].
+apply Hn;unfold after,Yyh,pair_limit,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*pair_limit+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(Y5q p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 3) (Y5q p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i p:word 64,l0=Y5q p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\
(p=p0 \/w2n p0<=w2n p<=YcR+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold pair_limit;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdOx.count_table,list_table,Y5q,Ysi;reduce.
assert(Gap:w2n p-w2n p0<=YcR+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(YcR+10000-w2n(p+n2w 9)%w)<=YcR+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*pair_limit)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdLf.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6y i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YGf in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcR in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcR in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcR in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcR in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yyh*(pair_limit+1)+2*outer_sort_cost+10*YX2.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,outer_sort_cost,Yyh,pair_limit,rows_cap,get_price,YX2,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgZ w(t+n2w 24)%w)<=pair_limit) ->
(forall k,k<=few_tail_cap ->kx k) ->goes count_table 150 YJD[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdOx.count_table,list_table;rewrite ?outer_sort_literal.
cbv beta iota zeta delta[YJD guestFn_build_block_access_list_rlp Yi panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgZ ?v a=YgZ w a,B:forall x,YgP x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>assert(Few:w2n(YgZ v(t+n2w 24)%w)<=pair_limit)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold Y5q,Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
Eval vm_compute in few_tail_cap.
End Qdon.
Module Qdoo.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdEM QdEc QJi Qag QJ QdEO.
Import Qw9 Qyn Qzi QdIy Qdoi QdLg QwV Qdoj QdLi QdLj QdLk QdLl QdLr Q4J Qsz QoP QbR Qat QaE QcS.
Local Opaque source_work.
Local Abbreviation YbM:=(QcT.YbM).
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Import Qdh QzZ QcC Qgh QdJW QdLe QdLs QdOx.
Local Definition sourceBase:N:=2701131776.
Import QdOy QdVN QdVW Qdol Qdon.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached YJD s(Yi guestFn_bal_encode_account)en ->YlC6(Yi guestFn_bal_encode_account)en(Yi guestFn_htab_keys)local_rows/\
quick_members(Yi guestFn_bal_encode_account)en/\ Ylk8(Yi guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcM s hp tab segs recs zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(Yatk _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdVM.spec_ok YJD s(strlit "bal_encode_account")Qdon.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdVM.specs_ok YJD s count_table.
Proof. intros A;refine(QdVM.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdVM.YlC5 _ _ _(QdOx.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit) ->YbM s YJD few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(YkPJ F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdVW.goes_work YJD s count_table 150 YJD s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgZ;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->YrB X en hp acc rows R out Q ->YDj X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->YbM en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdEd.Yk7x in*;unfold QdEd.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply YkrY.
apply Y1d;intros sr E1.
pose proof(QdEd.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdEd.one_shape _ _ _ E1)))as At1.
apply Y1d;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdEd.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6Y _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y1d;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YWe X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsL;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7u X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yar _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdEd.Yk7w in*;apply Y1d;intros ar E5.
pose proof(QdEd.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdEd.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJ8,YtA;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YWe X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsL;[apply YkrX|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsL;[apply YkrX|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHm _ _ _ _ A6)as(c6&E6& ->);destruct(YHm _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6Y _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YWe X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsL;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7v X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkrW;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End Qdoo.
Module Qdop.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
 
Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply Yvx in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YkSD in G by assumption;discriminate G].
rewrite YkSC in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YAJ in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite YkSC in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcR,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcR,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*Yje+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->Ytk(YiL(w2n e))*w2n k<=164*Yje/\YiL(w2n e)<=300+20*Yje.
Proof.
intros P Pos;apply Y7G in P;unfold Ytk,step_price,YiL,YVb,Yje in*.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
 
Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\
(w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+Ytk m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+Ytk m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YVb+90 ->b<=h+Ytk m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+Ytk m*l+step_price m*(k-l) ->l<=k ->a<=h+Ytk m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=Ytk m*(k-l))by(apply N.mul_le_mono_r;unfold Ytk;lia).
assert(Ytk m*k=Ytk m*l+Ytk m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+Ytk m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+Ytk m*k.
Proof.
intros A L B Hh;assert(Ytk m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold Ytk;lia).
assert(Ytk m*k=Ytk m*l+Ytk m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e|- _=>let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];try match goal with Pd:_<=_+Ytk _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,Yje,YVb in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YVb in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=apply(Yfm(far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]]
|repeat match goal with H:_<=_+Ytk m*_+step_price m*_|- _=>clear H end;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold YAB;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->goes YkSI 40 YkSF(YAB n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\l=YAB n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YAB,YkSI;cbv beta iota delta[YkSF guestFn_sort_elems Yi panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(Yfm(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YAB n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+Ytk(YiL(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold YAB;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;far_loop(YAB n W src(ValWord dst) (ValWord e)kind) (YiL(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply YkSG in G2;destruct G2 as[G2 G3];rewrite YkSC in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YAB n W src(ValWord dst) (ValWord e)kind) (YiL(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YAB n W src(ValWord dst) (ValWord e)kind) (YiL(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+walk;first[far_cost|reflexivity].
Qed.
End Qdop.
Module Qdoq.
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
Import Qa1 Qgu QaE Qat QcL QT QN Qh0 QoQ Qgt QlK QaFJ QaFI QoP Qsz QJl QaFK QaFN QaFL Qa6D Qw9 Qyn Qzi Qnx QbM QbR QFc QdIy QFv QJ QtN QU QaO QaFO QaFP Qa6E QaF7 Qjb QcS QcT QQ QdIz Qdop QwV QdLg.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YAB n(YUC x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x<=64 ->15<w2n e ->QcT.YbM s(Qa6E.YAg Qa6E.Ytl) (YLx far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun(st:state 64 F)d=>mapped st/\exists y(a b:word 64),y<=64/\env_is st(YAB n(YUC y) (ValWord a) (ValWord b) (ValWord e)kind) /\d=65-y).
eapply N.le_trans with(m:=QaF7.row_cost Qa6E.Ytl R(65-x));[|unfold YLx,QaF7.row_cost;nia].
eapply(Ynt YI(fst Qa6E.Ytl) (snd Qa6E.Ytl)inv R);
[|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map&y&a&b&Bound&Env& ->)G Nz Fuel Run Good.
destruct(YkSN _ _ G)as[Dw Dn].
assert(Hw:=YkSM st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=YkSM st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(YUC 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(YbsE(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(YaL YI(snd Qa6E.Ytl) (dec_clock st))as(h&Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YJf F(dec_clock st)).
pose proof(far_goes n(YUC y) (ValWord a)b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Ybs9 y ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_& ->).
exists(65-N.succ y);split;[lia|split;[exact(YQ _ _ _ _ Run Map')|]].
exists(N.succ y),b,a;split;[lia|split;[rewrite<-YbsA;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->loop_price(fst Qa6E.Ytl) (snd Qa6E.Ytl)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(YLx far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YAB n(YUC 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAB;cbn[assoc].
destruct(Yey x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos).
Qed.
Definition far_sort:N:=YLx far_price+YiL Yje+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ygf 100);(strlit "alloc",Ygf 100);(strlit "heap_release",Ygf 100);(strlit "bal_sort_gt",Ygf YVb);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiL(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YkS3 F)|exact(YY3 F)|exact(YkS4 F)| |exact(YkRy F)].
refine(YxX F(strlit "bal_sort_gt")_ _ _ _ _(YkSE(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yi guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=YLx far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,YiL c<=YiL Yje)by(intro c;unfold YiL;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPQ C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiL ?c|- _=>lazymatch c with Yje=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfm(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvx in G;rewrite YkSD in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiL ?c|- _=>lazymatch c with Yje=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YX2+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yi guestFn_sorted_keys32));[tables;[exact(YkrG F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End Qdoq.
Module Qdor.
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
Import Qa1 Qgu QaE Qat QcL QT QN Qh0 QoQ Qgt QlK QaFJ QaFI QoP Qsz QJl QaFK QaFN QaFL Qa6D Qw9 Qyn Qzi Qnx QbM QbR QFc QdIy QFv QJ QtN QU QaO QaFO QaFP Qa6E QaF7 Qjb QcS QcT QQ QdIz Qdop QwV QdLg.
Open Scope N_scope.
Import Qdoq QdIz.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YLx far_price)(YLx(YT4(YiL(w2n e))(w2n n)))else 0)+YiL(w2n n*w2n e)+1000|_=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->loop_price(fst Qa6E.Ytl) (snd Qa6E.Ytl)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(N.min(YLx far_price)(YLx(YT4(YiL(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YAB n(YUC 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YAB;cbn[assoc].
destruct(Yey x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yey x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(YkSO(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(YkSH(ValWord e))with(YiL(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yi guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:YiL(w2n(n*e)%w)<=YiL(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold YiL;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=YiL(w2n n*w2n e))in*.
assert(EC:w2n n<half ->L0=N.min(YLx far_price)(YLx(YT4(YiL(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YkPQ L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite(EC Small);apply near_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
*walk;repeat match goal with H:_<=YiL(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Yfm(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Yvx in G;rewrite YkSD in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiL(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(YiL(w2n n*w2n e)<=YiL Yje)by(unfold YiL;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=YiL Yje+1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:YiL 40=1100)by(vm_compute;reflexivity).
assert(Cn:YiL(w2n n*40)<=300+800*w2n n)by(unfold YiL;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(YiL(w2n n*40)<=YiL Yje)by(unfold YiL;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YLx(YT4 1100(w2n n))<=50000+240000*w2n n).
{ unfold YLx,QaF7.row_cost,YT4,Ytk,step_price,YVb.
assert(S:YI(Qa6E.YAg Qa6E.Ytl)<=20)by(vm_compute;discriminate).
generalize dependent(YI(Qa6E.YAg Qa6E.Ytl));intros c S;lia. }
lia.
Qed.
End Qdor.
Module Qdos.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdop QdLg QwV Qdoq QdLi Qaa QJ Qdor QdVI.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=650000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(YcR+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcR/\1<=w2n c/\w2n d+w2n c<=YcR+50/\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=384768330220924.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite<-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:YiL n<=300+20*n.
Proof. unfold YiL;lia. Qed.
Lemma string_affine n:YsN n<=800+20*n.
Proof. unfold YsN;lia. Qed.
Lemma string_cap n:YsN n<=800+20*31104957928.
Proof. unfold YsN,Yje;lia. Qed.
Import QdVN.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YlBj ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yi guestFn_htab_has)s ->evaluate(Yi guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yi guestFn_htab_has)s=Some k ->k<=YlBj.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->QdVM.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yh(strlit "htab_has"))=Some(Yi guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(YkrI F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YlC8 read_limit.
Definition read_fee:N:=1255862677210.
Lemma get_low F:@Qgt.spec_ok F(strlit "htab_get") (Ygf read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yh(strlit "htab_get")=Some(ps,(Yi guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);eapply YxX;[exact D|].
exact(@QdKG.YLT F _ _ _ _ _ D QX6.Ykhs).
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsN(w2n n)|_=>0 end)YPe);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YGf vs)v));
(strlit "rlp_put_u256",priced(fun _=>YkSA) (fun vs v=>written 1 41(YGf vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YF0 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YGf vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiL(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygf 100);(strlit "heap_release",Ygf 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>YX2) (fun _=>local_rows));
(strlit "htab_get",Ygf read_fee);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YZx(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):YlC6 root start(Yi guestFn_htab_keys)local_rows ->quick_members root start ->QdVM.specs_ok root start encode_table.
Proof.
intros R Quick;unfold encode_table;repeat refine(QdVM.specs_cons root start _ _ _ _ _).
all:try exact(QdVM.specs_nil root start).
all:try exact(YlC9 root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:refine(QdVM.lift_spec root start _ _ _).
exact(YkS0 F). exact(YkRu F). exact(YkSB F). exact(YkRp F). exact(YkRv F). exact(YkRy F).
exact(YkS3 F). exact(YkS4 F). exact(sorted_keys_spec F). exact(get_low F). exact(YkS5 F). exact(sort_sized_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcR+100.
Lemma small_add(x:word 64)k:w2n x<=YcR+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y3x;unfold wrap,YcR in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcR+1000 ->w2n y<=YcR+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcR in*;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcR ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcR+1000 ->let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcR+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcR in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcR in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcR in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,YcR in*;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with|H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
|H:local_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H|H:key_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with|- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with|- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=388768330221024.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with|H:written _ _ _ ?v|- _=>is_var v;unfold written,YGf in H;destruct H as(? &_)
|H:written _ _ _ _|- _=>unfold written,YGf,YF0,panSem.ValWord in H;destruct H as(? & ? & ?)
|H:YF0 _ _ _|- _=>unfold YF0,panSem.ValWord in H;destruct H as(? & ?)
|H:YPe _ _|- _=>unfold YPe in H;destruct H as(? & ? & ? & ? & ?)
|H:_<=YsN ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H|H:_<=sort_by ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H|H:_<=YiL ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YkSA,get_price,read_fee,YX2,far_sort_cost,YcR in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:YsN(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YZx[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yi guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yi panLang.body].
Ltac sums:=repeat match goal with| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcR in*;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcR in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcR in*;lia)In)as(L1&L2&L3);try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold YcR in*;lia)
|H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold YcR in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcR+_|- _=>match A with|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcR in*;lia)
|context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcR in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcR+9|- _=>generalize dependent x;intros end;try payload.
End Qdos.
Module Qdot.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Import Qbj Qax QJ QdVT QdVU QdVI QdVJ QdVK Qgt Qdos QgZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Local Ltac member:=apply Yk64;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import QdVR QdVP QdVS QdVQ QdVL.
 
Definition YlkA(p:prog 64):=match p with DecCall x _ f _(Seq(If _(panLang.Return(panLang.Const _))_) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition YlkB(f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit["htab_keys";"sorted_keys32"]) || (YlC2 f&&negb(bool_decide(f=strlit "htab_has"))))%bool.
Lemma YlkC:List.forallb(YaG YlkA YlkB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlkD {F}(s:state 64 F):Prop:=forall v t k,evaluate(Yi guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yi guestFn_htab_has)s=Some k ->k<=YlBj.
Lemma YlkE {F}(s0 s:state 64 F)hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->YaP s0 hp r ->Yau r=32 ->Qas.Yx r=tab ->Ya s(strlit "t")tab ->YlkD s.
Proof.
intros M0 M Mem Row B<- L v t k E W.
pose proof(YlBw s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M(conj Mem(fun x=>eq_refl)))as(nodes&root&live&tag&S0&S40&S56&Tree).
destruct(YlBk root)as(p&Price&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(YlBi s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E W).
Qed.
Lemma quick_call {F}(s:state 64 F)hp r tab key ls b rt:mapped s ->YaP s hp r ->Yau r=32 ->Qas.Yx r=tab ->lookup_code(code s)(strlit "htab_has")[ValWord tab;key]=Some(b,(ls,rt)) ->forall u,reached b(set_locals ls(dec_clock s)) (Yi guestFn_htab_has)u ->YlkD u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP Yh(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_has,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(Ya2 _ _ _ _ Path)as[(_& <-)|(q&y&C&Tail)].
- refine(YlkE s e hp r tab M Me eq_refl Row B Et _);unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in(Yi guestFn_htab_has)in change(Yi guestFn_htab_has)with k in C.
inversion C;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _|- _=>pose proof(YaU _ _ YlkC _(set_locals ls0(dec_clock e))_ _(proj1 Me) (Yer _ _ YlkC _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+match type of Tail with reached ?a ?st _ _=>pose proof(YaU YlkA YlkB YlkC a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YQ _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End Qdot.
Module Qdou.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Import Qdot.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import Qax Qbj QdVL QdVP QdVQ QdJW QdVE QdVH.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD).
Local Abbreviation keys:=(Yi guestFn_htab_has).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys YlkD).
Lemma follow_seq a b(s t:state 64 F):mapped s ->excludes_site YlkA YlkB a=true ->reached(Seq a b)s keys t ->exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(Ya2 _ _ _ _ Rch)as[(Bad&_)|(q&u&C&Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(YaU _ _ YlkC _ _ _ _(proj1 M)A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma YlkF E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->Visit((q,Hi 31)::drop q(drop hl E))rest ->Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(Ya2 _ _ _ _ Rch)as[(Bad&_)|(pp&ss&C&Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>pose proof(Yer _ _ YlkC _ _ _ _ _ _(proj1 M)A eq_refl)as Off;pose proof(YaU _ _ YlkC b(set_locals ls(dec_clock s))_ _(proj1 M)Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>destruct A as(vs&Args&Look&_);rename B into Body end.
pose proof(YQ _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1&Run1&Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(YQ _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2&Run2&Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _(YQ _ _ _ _ Run2 Mx)eq_refl Rem2)as(u3&Run3&Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N(Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(Yk7W s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez&h&H&Ho&_);pose proof(Yk6J s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(Yk7O s x b ls _ M Look)as(n& ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yi guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(Yk61 u0 z n v M eq_refl Body)as(w& -> &W9)end.
refine(proj1(Yk7V s1 hp rows R out Q records zones d0 E hl q c k N(Seq(write_end q hl N)panLang.Skip)_(fun _=>True)_ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _(or_introl eq_refl)Sub)eq_refl).
+apply Yk7Z;apply t_skip.
+unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End Qdou.
Module Qdov.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Import Qbj Qax QJ QdVT QdVU QdVI QdVJ QdVK Qgt Qdos QgZ Qdot Qdou.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import QdVR QdVP QdVS QdVQ QdVL.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yk6K s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6c].
Local Ltac u256_at:=eapply(Yk74 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7X s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|eapply(Yk7Z s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YPV:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac Ycie k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7J;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(YlCG s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YlCH s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YlCE s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);inside.
Lemma has_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD E(strlit "htab_has")[Var Local x;a].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_) &_).
refine(quick_call s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yeq s1 s hp r Row(Yk5a s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(Yk54 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(YiS s1 hp r c k Row Seg)C).
Qed.
Lemma YlkG I:List.In(strlit "sc",Stor)I ->visit s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD I Yk7f.
Proof.
intro In;unfold Yk7f.
eapply(YlCH s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);[inside|apply has_on;exact In|apply Yk6t|reflexivity|].
eapply(avoid s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);inside.
Qed.
Lemma YlkH E I rest:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->List.In(strlit "sc",Stor)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->excludes_site YlkA YlkB rest=true ->visit s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Yk7d Yk7f)rest))).
Proof.
intros Wi Ik Is Dk Di Dh Off s S0 t Path;pose proof(Yk6H s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Hit:YlkA(Yi guestFn_htab_has)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&T1)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path;match goal with Ev:eval s _=Some _|- _=>cbn[eval]in Ev;injection Ev as<- end.
pose proof(Yk6B s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(Yk6B s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(Yk6h s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv&h&Lr&_& (o&n& -> &_)).
assert(C0:counting s1 hp rows R out Q records zones d0 I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold Ya;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(Ya2 _ _ _ _ T1)as[(Eq&_)|(q1&u1&C1&T2)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C1;subst;clear C1 T1.
{ pose proof(YaU _ _ YlkC(Assign Local(strlit "i")(panLang.Const(n2w 0)))_ _ _(proj1(proj1(proj1 S1)))eq_refl T2)as Bad;congruence. }
match goal with A:evaluate(Assign _ _ _,_)=(None,_)|-_=>destruct(YHm _ _ _ _ A)as(v&Ev& ->);cbn[eval]in Ev;injection Ev as<-;clear A end.
set(e:=set_var(strlit "i")_ _)in*;clearbody e.
destruct(Ya2 _ _ _ _ T2)as[(Eq&_)|(q2&u2&C2&T3)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C2;subst;clear C2 T2.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YQ _ _ _ _ Run(proj1(proj1(proj1 C0))))as M end.
pose proof(YaU _ _ YlkC _ _ _ _(proj1 M)Off T3)as Bad;congruence. }
rename u2 into e;clear S S0 S1 S2 Lr s.
remember(clock e)as fuel eqn:Hf;revert e Hf C0 T3.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
assert(Sd:counting s1 hp rows R out Q records zones d0 I(dec_clock s))by(destruct S as(Sx&Rx);split;[exact(Yk69 s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl Sx)|exact Rx]).
destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(YlkG I Is _(proj1 Sd)_ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;pose proof(YfT Yk7f eq_refl _ _ _ Run)as Fl;destruct Alt as[->| ->];[|contradiction Fl];refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);match goal with G:eval s Yk7d=Some _,Nz:_<>n2w 0|-_=>exact(Yk7h s1 hp rows R out Q records zones d0 I(dec_clock s)z _ Ik Dk Di Dh Sd G Nz Run)end end.
Qed.
Theorem YlkI:visit s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD[(strlit "dst",Dst);(strlit "ad",Acct)](Yi guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(Yk73 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6d]).
eapply(YlCF s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(Yk76 s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply Yk7N;known).
vd plus_nine.
eapply(YlCI s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC);[inside|vt].
eapply(YlCJ s1 hp rows R out Q records zones d0(Yi guestFn_htab_has)YlkD YlkA YlkB eq_refl YlkC _((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply Yk6v;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yk6q).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. YPV. }
{ inside. }
close. close. YPV. }
{ inside. }
eapply(YlkF s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|vt].
vd ltac:(eapply Yk7b;known).
vb ltac:(vignore)ltac:(eapply Yk7E;known).
eapply(YlkH _((strlit "rk",Keys 32)::(strlit "sc",Stor)::base));[inside|member|member|inside|inside|inside|inside].
Qed.
End Encoding.
End Qdov.
Module Qdow.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Import Qbj Qax QJ QdVT QdVU QdVI QdVJ QdVK Qgt Qdos QgZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Local Ltac member:=apply Yk64;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import QdVR QdVP QdVS QdVQ QdVL.
 
Definition YlkJ(p:prog 64):=match p with DecCall _ _ _ _(Seq(If _(panLang.Return(panLang.Const _))_)_) =>false|DecCall x _ f _(Seq(If _(panLang.Return _)_) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition YlkK(f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit["htab_keys";"sorted_keys32"]) || (YlC2 f&&negb(bool_decide(f=strlit "htab_get"))))%bool.
Lemma YlkL:List.forallb(YaG YlkJ YlkK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlkM {F}(s:state 64 F):Prop:=forall v t k,evaluate(Yi guestFn_htab_get,s)=(Some(panSem.Return v),t) ->source_work YI(Yi guestFn_htab_get)s=Some k ->k<=QdbB.get_60.
Lemma YlkN {F}(s0 s:state 64 F)hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->YaP s0 hp r ->Yau r=32 ->Qas.Yx r=tab ->Ya s(strlit "t")tab ->YlkM s.
Proof.
intros M0 M Mem Row B<- L v t k E W.
pose proof(YlBw s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M(conj Mem(fun x=>eq_refl)))as(nodes&root&live&tag&S0&S40&S56&Tree).
destruct(QdbB.YlNM 32 root ltac:(auto))as(p&Price&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(QdbB.YlNL s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E W).
Qed.
Lemma YlkO {F}(s:state 64 F)hp r tab key ls b rt:mapped s ->YaP s hp r ->Yau r=32 ->Qas.Yx r=tab ->lookup_code(code s)(strlit "htab_get")[ValWord tab;key]=Some(b,(ls,rt)) ->forall u,reached b(set_locals ls(dec_clock s)) (Yi guestFn_htab_get)u ->YlkM u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(Ya2 _ _ _ _ Path)as[(_& <-)|(q&y&C&Tail)].
- refine(YlkN s e hp r tab M Me eq_refl Row B Et _);unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in(Yi guestFn_htab_get)in change(Yi guestFn_htab_get)with k in C.
inversion C;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _|- _=>pose proof(YaU _ _ YlkL _(set_locals ls0(dec_clock e))_ _(proj1 Me) (Yer _ _ YlkL _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+match type of Tail with reached ?a ?st _ _=>pose proof(YaU YlkJ YlkK YlkL a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YQ _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End Qdow.
Module Qdox.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Import Qbj Qax QJ QdVT QdVU QdVI QdVJ QdVK Qgt Qdos QgZ Qdow.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import QdVR QdVP QdVS QdVQ QdVL.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yk6K s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6c].
Local Ltac u256_at:=eapply(Yk74 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7X s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|eapply(Yk7Z s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YPV:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac Ycie k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7J;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(YlCG s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YlCH s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YlCE s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);inside.
Lemma get_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM E(strlit "htab_get")[Var Local x;a].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_) &_).
refine(YlkO s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yeq s1 s hp r Row(Yk5a s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(Yk54 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(YiS s1 hp r c k Row Seg)C).
Qed.
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM).
Lemma YlkP E I g p J rest:withinb I E=true ->ordinary_with_bytes p=true ->Triple I p J(fun _=>True) ->withinb I J=true ->Visit I p ->excludes_site YlkJ YlkK rest=true ->Visit E(Seq(While g p)rest).
Proof.
intros Wi Flow Tp Wj V Off s S t Path.
assert(Hit:YlkJ(Yi guestFn_htab_get)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YQ _ _ _ _ Run(proj1(proj1 S)))as M end.
pose proof(YaU _ _ YlkL _ _ _ _(proj1 M)Off Tail)as Bad;congruence. }
pose proof(Yk6H s1 hp rows R out Q records zones d0 I E u Wi S)as Si;clear S.
remember(clock u)as fuel eqn:Hf;revert u Hf Si Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
pose proof(Yk69 s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;pose proof(YfT p Flow _ _ _ Run)as Fl;destruct Alt as[->| ->];[|contradiction Fl];refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(Yk6H s1 hp rows R out Q records zones d0 I J z Wj(proj1(Tp _ _ _ Sd Run)eq_refl))end.
Qed.
Theorem YlkQ:visit s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM[(strlit "dst",Dst);(strlit "ad",Acct)](Yi guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(Yk73 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6d]).
eapply(YlCF s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(Yk76 s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply Yk7N;known).
vd plus_nine.
eapply(YlCI s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);[inside|vt].
eapply(YlkP _((strlit "sc",Stor)::with_q));[inside|inside| | | |inside].
{  
dec0.
bind_with ltac:(eapply Yk6v;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yk6q).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. YPV. }
{ inside. }
close. close. YPV. }
{ inside. }
{ eapply(YlCI s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);[inside|vt].
vb ltac:(apply get_on;member)ltac:(eapply Yk6v;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yi guestFn_htab_get)YlkM YlkJ YlkK eq_refl YlkL);inside. }
Qed.
End Encoding.
End Qdox.
Module Qdoy.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Import QdEc QdVV Qdol Qdoo Qdov Qdox.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import Qbj QdEb QdVT QdVU QdVQ QdVL QdVO QdVN QdVP.
Definition YlkR {F}(en:state 64 F):=(YlC6(Yi guestFn_bal_encode_account)en(Yi guestFn_htab_keys)local_rows/\ quick_members(Yi guestFn_bal_encode_account)en/\ Ylk8(Yi guestFn_bal_encode_account)en).
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->on_call s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs&Args&Look&_)u Reach;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yk6g s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yk5b s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }
destruct(Ya2 _ _ _ _ Reach)as[(_&Eq)|(q&y&C&Tail)].
- subst u;split;[intros x z v At Run;exact(YlCN X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run)|split;intros x z v kq At Run Wq;[exact(YlkI X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)|refine(N.le_trans _ _ _(YlkQ X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)_);vm_compute;discriminate]].
- let k:=eval hnf in(Yi guestFn_bal_encode_account)in change(Yi guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaU account_mark YlCP YhAl a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yk6K s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgZ:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6c].
Local Ltac u256_at:=eapply(Yk74 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7X s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|eapply(Yk7Z s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YPV:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac Ycie k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7J;known).
Local Ltac add_step:=add_width.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(YlCH s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(YlCE s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn);inside.
Local Ltac vsq T:=eapply(YlCF s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply Yk79;first[apply Yk6d|known]).
vb ltac:(vi)ltac:(eapply Yk7G;known).
vsq ltac:(eapply t_call;eapply Yk7L;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(YlCI s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlCJ s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6x;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yk6s).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(Yk6I s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside]
|refine(Yk6I s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
YPV. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YPV. }
{ inside. }
YPV. }
{ inside. }
vb ltac:(vi)ltac:(eapply Yk79;first[apply Yk7R|known]).
eapply(YlCG s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlCO s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6x;known).
bind_with ltac:(eapply(Yk7m X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. YPV. }
{ inside. }
vb ltac:(vi)ltac:(eapply Yk6x;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(Yk7m X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlkR account_mark YlC4 eq_refl YXn);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yk5c X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
End Qdoy.
Module Qdoz.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qdol Qdok.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcR+60 ->w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcR+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcR+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=YcR+100/\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcR in*;lia|split;[change(w2n(n2w 0:word 64))with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Jc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcR in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite(add_one j)by(unfold wrap,YcR in*;lia);lia|numerals;lia]]].
+apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,YcR in*;lia).
destruct(Qdoi.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End Qdoz.
Module Qdp0.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qdol Qdoz Qdok.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Lemma YlkS k p n kd tm:k<=sort_by[p;ValWord n;ValWord(n2w 40);kd;tm] ->k<=60000+300000*w2n n/\(half<=w2n n ->k<=1000).
Proof.
intro S;destruct(sort_by_forty p n kd tm)as(A&B);split;[lia|intro Big;pose proof(B Big)as C].
lia.
Qed.
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200)+10000000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+10000000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcR in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+repeat first[match goal with|- Ylk7 _ _ _ _=>unfold Ylk7;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in*.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(YlkS _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _/\_|- _=>destruct S as(Sa&Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
*sums;unfold YcR in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcR+41)by(sums;unfold YcR in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdp0.
Module Qdp1.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qdol Qdoz Qdok.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Import Qdp0.
Theorem YlkT n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200-w2n p)+1400000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+1400000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcR in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+repeat first[match goal with|- Ylk7 _ _ _ _=>unfold Ylk7;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in*.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(YlkS _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _/\_|- _=>destruct S as(Sa&Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
*sums;unfold YcR in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcR+41)by(sums;unfold YcR in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdp1.
Module Qdp2.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qdol Qdoz Qdp0 Qdok QdVI.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=20000.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=read_limit/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in*;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,YlBj,get_price,read_limit in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,YlBj,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,read_limit in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcR in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcR in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcR in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcR in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+3000-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcR in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdp2.
Module Qdp3.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qdol Qdoz Qdp0 Qdp2 Qdok QdVI.
Open Scope N_scope.
Definition YlkU(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcR/\1<=w2n c/\w2n d+w2n c<=YcR+50/\k<=120000000000000+account_rate*w2n c|_=>False end.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(15?=40)=Lt)|exact(eq_refl:(15?=32)=Lt)|exact(eq_refl:(15?=24)=Lt)|exact(eq_refl:(15?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcR ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcR+9 ->inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcR+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcR in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcR in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcR in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold YlkU;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcR,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YkPO p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qgt.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YkPO];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcR+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>assert(HP:w2n st9+1<=w2n np<=YcR+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yi panLang.body]in(after_loops 5(Yi guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yi panLang.body]in(after_loops 2(Yi guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yi panLang.body]in(after_loops 1(Yi guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<YcR ->w2n(d+n2w 9)%w+1<=w2n p<=YcR+9 ->w2n p+9<=w2n q<=YcR+50 ->a<=93000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcR+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,YlkU d v k ->kr v w' k) ->goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcR+9|- _=>let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<YcR ->w2n(d+n2w 9)%w+1<=w2n p<=YcR+9 ->w2n p+9<=w2n q<=YcR+50 ->a<=54000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcR+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,YlkU d v k ->kr v w' k) ->goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
stage 67000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 80000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 93000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End Qdp3.
Module Qdp4.
Import Qdp1.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi Qdol Qdoz Qdp0 Qdp2 Qdp3 Qdok QdVI.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<YcR ->w2n(d+n2w 9)%w+1<=w2n p<=YcR+9 ->a<=40000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_base+account_rate*(YcR+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,YlkU d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_base+account_rate*(YcR+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,YlkU d v k ->kr v w' k) ->goes encode_table 200(Yi guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YPe _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<YcR/\w2n st9+1<=w2n p<=YcR+31)by(plain;split;[assumption|rewrite cursor_add by(unfold YcR in*;lia);lia]);assert(Ha:a<=14000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(YlkT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 25000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=40000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End Qdp4.
Module Qdp5.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdJ0 QdLq.
Import finite_map alist.
Import QdLj QdLl QdLr QdJW Qad Q4J Qdom.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Import QdOx Qdol Qdp3.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(YcR+10000-w2n(YGf vs+n2w 9)%w) ->kx k) /\forall v w' k,YlkU(YGf vs)v k ->kr v w' k.
Definition outer_sort_cost:N:=4852995536578124.
Lemma outer_sort_literal:QdLh.far_sort=outer_sort_cost.
Proof. reflexivity. Qed.
Definition account_turn:N:=123000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdOx.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- YkzK _ _ _ _=>unfold YkzK;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with|- YkrK _ _ _ _=>unfold YkrK;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec,YGf;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs)w k) ->goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Ysi va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs/\
inside(YgZ w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
pose proof(YkrF _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdLf.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6y j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:YkrJ _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YkrE in R;pose proof(YkrD _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Ysi va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs/\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
pose proof(YkrM _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdLf.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6y j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite YkrO in R;pose proof(YkrL _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Definition pair_limit:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+Yyh*(pair_limit+1) ->kx k) ->
(forall i total' w' k,k<=h+10+Yyh*pair_limit ->kn((strlit "total",ValWord total')::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\a0<=h+Yyh*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold pair_limit;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
split;[apply Hx;unfold after,Yyh,pair_limit,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdLf.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6y i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,pair_limit,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yyh,get_price,pair_limit,rows_cap in*;split;lia].
+apply Hn;unfold after,Yyh,pair_limit,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*pair_limit+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(Y5q p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 3) (Y5q p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i p:word 64,l0=Y5q p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\
(p=p0 \/w2n p0<=w2n p<=YcR+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold pair_limit;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdOx.count_table,list_table,Y5q,Ysi;reduce.
assert(Gap:w2n p-w2n p0<=YcR+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(YcR+10000-w2n(p+n2w 9)%w)<=YcR+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*pair_limit)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdLf.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6y i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:YlkU _ ?v _|- _=>unfold YlkU,YGf in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcR in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcR in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcR in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcR in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yyh*(pair_limit+1)+2*outer_sort_cost+10*YX2.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,outer_sort_cost,Yyh,pair_limit,rows_cap,get_price,YX2,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgZ w(t+n2w 24)%w)<=pair_limit) ->
(forall k,k<=few_tail_cap ->kx k) ->goes count_table 150 YJD[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdOx.count_table,list_table;rewrite ?outer_sort_literal.
cbv beta iota zeta delta[YJD guestFn_build_block_access_list_rlp Yi panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgZ ?v a=YgZ w a,B:forall x,YgP x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>assert(Few:w2n(YgZ v(t+n2w 24)%w)<=pair_limit)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold Y5q,Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
Eval vm_compute in few_tail_cap.
End Qdp5.
Module Qdp6.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
 
Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yh f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Ydt F l ->(forall n,q=Some n ->@Yci F YI(body_of f0)n) ->@Ydt F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yi guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Definition set_literal:N:=6349299548827.
Lemma set_literal_sound {F}:@Yci F YI(Yi guestFn_htab_set)set_literal.
Proof. exact(QdVx.YlCl F). Qed.
Definition table_lookup:=with_price YkRH(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Ydt F table_lookup.
Proof. apply with_price_sound;[exact YkRI|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=11617701800581.
Lemma ensure_checked:YmC table_lookup 2(Yi guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yi guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Ydt F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(YaIa _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yh f=Some(ps,(body,sh)) ->YmC ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Ygf n).
Proof.
intros D Q L;eapply YxX;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(YaIa _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.
Definition YlkV p:=match YmC ensure_lookup 2(Yi p)with Some k=>k|None=>0 end.
Definition read_cost:=Eval vm_compute in YlkV guestFn_add_storage_read.
Definition touch_cost:=Eval vm_compute in YlkV guestFn_add_touched_account.
Print read_cost. Print touch_cost.
Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Ygf read_cost).
Proof. eapply(counted_spec _ _ _(Yi guestFn_add_storage_read));[found|found|apply N.le_refl]. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Ygf touch_cost).
Proof. eapply(counted_spec _ _ _(Yi guestFn_add_touched_account));[found|found|apply N.le_refl]. Qed.
End Qdp6.
Module Qdp7.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdEM QdEc QJi Qag QJ QdEO.
Import Qw9 Qyn Qzi QdIy QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdLr Q4J Qsz QoP QbR Qat QaE QcS.
Local Opaque source_work.
Local Abbreviation YbM:=(QcT.YbM).
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Import Qdp6.
Definition list_table:Qgt.specs:=[
(strlit "htab_item",YkrK);(strlit "add_storage_read",QlK.Ygf read_cost);
(strlit "add_touched_account",QlK.Ygf touch_cost)].
Lemma list_table_ok F:@Qgt.specs_ok F list_table.
Proof. unfold list_table;repeat apply Qgt.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply Qgt.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost:N:=10+scan_rate*(scan_limit+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost ->kx k) ->(forall l w' k,k<=scan_cost ->kn l w' k) ->
(p=list_loop 0/\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1/\src=strlit "ar" /\name=strlit "s2") ->goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(Yfm(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
3:apply(Yfm(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i& -> &Ih&Co);unfold list_table;reduce;unfold scan_cost,scan_limit in*.
all:split;[apply Hx;unfold after,scan_rate in*;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in*;lia.
all:destruct(QdLf.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=Y6y i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in*;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in*;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->Qgt.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in*.
destruct(Yey x(strlit "i"))as[->|_];[congruence|destruct(Yey x(strlit "cap"))as[->|_];[congruence|destruct(Yey x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->w2n cap<=scan_limit ->YbM s read_loop scan_cost.
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(QlK.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->w2n cap<=scan_limit ->YbM s touched_loop scan_cost.
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(QlK.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End Qdp7.
Module Qdp8.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdEM QdEc QJi Qag QJ QdEO.
Import Qw9 Qyn Qzi QdIy Qdoi QdLg QwV Qdoj QdLi QdLj QdLk QdLl QdLr Q4J Qsz QoP QbR Qat QaE QcS.
Local Opaque source_work.
Local Abbreviation YbM:=(QcT.YbM).
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Import Qdh QzZ QcC Qgh QdJW QdLe QdLs QdOx.
Local Definition sourceBase:N:=2701131776.
Import QdOy QdVN QdVW Qdol Qdp5.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached YJD s(Yi guestFn_bal_encode_account)en ->YlC6(Yi guestFn_bal_encode_account)en(Yi guestFn_htab_keys)local_rows/\
quick_members(Yi guestFn_bal_encode_account)en/\ Ylk8(Yi guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcM s hp tab segs recs zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(Yatk _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdVM.spec_ok YJD s(strlit "bal_encode_account")Qdp5.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdVM.specs_ok YJD s count_table.
Proof. intros A;refine(QdVM.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdVM.YlC5 _ _ _(QdOx.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit) ->YbM s YJD few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(YkPJ F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdVW.goes_work YJD s count_table 150 YJD s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgZ;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Import Qdp7.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->YrB X en hp acc rows R out Q ->YDj X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->YbM en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdEd.Yk7x in*;unfold QdEd.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply YkrY.
apply Y1d;intros sr E1.
pose proof(QdEd.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdEd.one_shape _ _ _ E1)))as At1.
apply Y1d;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdEd.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6Y _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y1d;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YWe X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsL;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7u X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yar _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdEd.Yk7w in*;apply Y1d;intros ar E5.
pose proof(QdEd.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdEd.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJ8,YtA;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YWe X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsL;[apply YkrX|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsL;[apply YkrX|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHm _ _ _ _ A6)as(c6&E6& ->);destruct(YHm _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6Y _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YWe X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsL;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7v X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkrW;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End Qdp8.
Module Qdp9.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ Qdoi QdLg QwV Qdoj QdLi QdLj QdLk QdLl QdJ0 QdLq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Import QdLr Qdol Qdp4 Qdp5 QdVN QdVW Qdp8 QdLs.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdVM.spec_ok YJD s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdVW.body_ok YJD s encode_table 200 _ _ _(Yi guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(proj1(Cap u R)) (proj1(proj2(Cap u R))) (proj2(proj2(Cap u R))))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End Qdp9.
Module QdpA.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf Qa4 QeD QaN Qdg Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 Q7k Q1V QCb QXd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdLw QdJj Q1n.
Open Scope N_scope.
Import QMV Qiv Qa3 Qae Qdi QaH Qdy Qs1 Qfh QdLx QyV Q3S.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdLy Qcj.
 
Theorem pair_entries {F}(s u:state 64 F)hp h0 r q:Ybd s hp r ->Ybd u h0 q ->table_stride r=24 ->table_stride q=56 ->Yaw(YZ q)r ->exists c d,Yj s(Yx r)24=panSem.Word c/\memaddrs s(Yx r+n2w 24)%w/\Yj u(Yx q)24=panSem.Word d/\memaddrs u(Yx q+n2w 24)%w/\
w2n c+w2n d<=1966078.
Proof.
intros R Q Wr W Apart.
destruct(Ykrq s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(Ykrq u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply Ykrr;[exact Pr|exact Pq|].
intros x y I J;destruct(Ykrp r x I)as(b&n&Sb& ->);destruct(Ykrp q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(Ykro _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Wr,W in Sum;clear -Sum Hc Hd;lia.
Qed.
End QdpA.
Module QdpB.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdEM QdEc QJi Qag QJ QdEO.
Import Qw9 Qyn Qzi QdIy QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdLr Q4J Qsz QoP QbR Qat QaE QcS.
Local Opaque source_work.
Local Abbreviation YbM:=(QcT.YbM).
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Import Qdp6.
Definition list_table:Qgt.specs:=[
(strlit "htab_item",YkrK);(strlit "add_storage_read",QlK.Ygf read_cost);
(strlit "add_touched_account",QlK.Ygf touch_cost)].
Lemma list_table_ok F:@Qgt.specs_ok F list_table.
Proof. unfold list_table;repeat apply Qgt.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply Qgt.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost(n:N):N:=10+scan_rate*(n+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost(w2n cap) ->kx k) ->(forall l w' k,k<=scan_cost(w2n cap) ->kn l w' k) ->
(p=list_loop 0/\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1/\src=strlit "ar" /\name=strlit "s2") ->goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(Yfm(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
3:apply(Yfm(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i& -> &Ih&Co);unfold list_table;reduce;unfold scan_cost,scan_limit in*.
all:split;[apply Hx;unfold after,scan_rate in*;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in*;lia.
all:destruct(QdLf.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=Y6y i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in*;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in*;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->Qgt.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in*.
destruct(Yey x(strlit "i"))as[->|_];[congruence|destruct(Yey x(strlit "cap"))as[->|_];[congruence|destruct(Yey x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->w2n cap<=scan_limit ->YbM s read_loop(scan_cost(w2n cap)).
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(QlK.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->w2n cap<=scan_limit ->YbM s touched_loop(scan_cost(w2n cap)).
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(QlK.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End QdpB.
Module QdpC.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdEM QdEc QJi Qag QJ QdEO.
Import Qw9 Qyn Qzi QdIy Qdoi QdLg QwV Qdoj QdLi QdLj QdLk QdLl QdLr Q4J Qsz QoP QbR Qat QaE QcS.
Local Opaque source_work.
Local Abbreviation YbM:=(QcT.YbM).
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Import Qdh QzZ QcC Qgh QdJW QdLe QdLs QdOx.
Local Definition sourceBase:N:=2701131776.
Import QdOy QdVN QdVW Qdol Qdp5.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached YJD s(Yi guestFn_bal_encode_account)en ->YlC6(Yi guestFn_bal_encode_account)en(Yi guestFn_htab_keys)local_rows/\
quick_members(Yi guestFn_bal_encode_account)en/\ Ylk8(Yi guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcM s hp tab segs recs zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(Yatk _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdVM.spec_ok YJD s(strlit "bal_encode_account")Qdp5.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdVM.specs_ok YJD s count_table.
Proof. intros A;refine(QdVM.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdVM.YlC5 _ _ _(QdOx.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab pair_limit) ->YbM s YJD few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(YkPJ F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdVW.goes_work YJD s count_table 150 YJD s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgZ;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Import QdpB.
Definition few_scanned_cap:N:=scan_cost 1966078+scan_cost 0+few_tail_cap+28.
Lemma YlkW(s:state 64 F)p a b:YbM s p a ->a<=b ->YbM s p b.
Proof. intros B C r t k E Nt W;exact(N.le_trans _ _ _(B r t k E Nt W)C). Qed.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->YrB X en hp acc rows R out Q ->YDj X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->w2n c8+w2n c24<=1966078 ->YbM en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24 Joint.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdEd.Yk7x in*;unfold QdEd.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply YlkW.
apply Y1d;intros sr E1.
pose proof(QdEd.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdEd.one_shape _ _ _ E1)))as At1.
apply Y1d;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdEd.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6Y _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y1d;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YWe X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsL;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7u X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yar _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdEd.Yk7w in*;apply Y1d;intros ar E5.
pose proof(QdEd.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdEd.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJ8,YtA;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YWe X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsL;[apply YkrX|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsL;[apply YkrX|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHm _ _ _ _ A6)as(c6&E6& ->);destruct(YHm _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6Y _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YWe X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsL;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7v X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkrW;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
clear -Joint.
unfold few_scanned_cap,scan_cost.
revert Joint;generalize(w2n c8) (w2n c24).
intros a b J.
change(10+scan_rate*(1966078+1)+(10+scan_rate*(0+1))+few_tail_cap+28)with(scan_cost 1966078+scan_cost 0+few_tail_cap+28).
apply N.le_trans with(scan_cost b+scan_cost a+few_tail_cap+28).
- unfold scan_cost;generalize(10+scan_rate*(b+1)) (10+scan_rate*(a+1))few_tail_cap;intros.
repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end.
repeat match goal with|-context[operand_steps ?p]=>let n:=eval vm_compute in(operand_steps p)in change(operand_steps p)with n end.
lia.
- unfold scan_cost;pose proof(N.mul_le_mono_l _ _ scan_rate J);unfold scan_rate in*;lia.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End QdpC.
Module QdpD.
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
Import QcT Qa1 Qgu QU QcL QT QN QQ QbR Qh0 QoQ Qgt QlK QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim QJu QJB QdJW QdLe Qat QaE QJ QcS QaQ Q4J Qfh Ql7 Qa9 QaH Qas QaI QMV QaD Qip Qaw QY QdAl QdAp QdFD QdLr QdLs Qca QdAm QdEe Qcj QV0 Qae Qav Qbd.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbM:=(QcT.YbM).
Import QdOy.
 
Import Qdoy Qdp9 QdpA QdpC.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->YbM s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(Y1d _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->YkAn caller bs low arr ->YbM(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkrB caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&Apart) &Unique&_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaF]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaF]))by(right;right;left;reflexivity).
inversion All as[|a r8 al rest A8 Ar];subst.
inversion Ar as[|a r16 al rest2 A16 Ar2];subst.
inversion Ar2 as[|a r24 al rest3 A24 Ar3];subst.
assert(Diff:Qas.Yx r8<>Qas.Yx r24).
{ inversion Unique as[|x xs N U];intro Eq;apply N;right;left;exact(eq_sym Eq). }
assert(M8:List.In r8(r8::r16::r24::rest3))by(left;reflexivity).
assert(M24:List.In r24(r8::r16::r24::rest3))by(right;right;left;reflexivity).
pose proof(proj1(Fresh _ M8))as I8;pose proof(proj1(Fresh _ M24))as I24.
pose proof(YaQ caller hq r8 I8)as Re8.
pose proof(YaQ caller hq r24 I24)as Re24.
pose proof(Seg _ _ In8 A8 Re8)as X8;pose proof(Seg _ _ In24 A24 Re24)as X24.
destruct A8 as(S8&B8&R8);destruct A24 as(S24&B24&R24).
destruct(pair_entries caller caller hq hq r8 r24 Re8 Re24 R8 R24(Apart _ _ M8 M24 Diff))as(u&v&Cu&_&Cv&_&J).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qas.Yx r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qas.Yx r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_ _).
- exact(YQv X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yjmr X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
- rewrite(proj2 K8)in Cu;rewrite(proj2 K24)in Cv;injection Cu as ->;injection Cv as ->;exact J.
Qed.
Definition few_list_literal:N:=Eval vm_compute in few_scanned_cap.
Print few_list_literal.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ Ykob Yfy)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ya7 in Work;exact(N.le_trans _ _ _(Ykoa _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkrC start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdGP.YkFJ input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YJ):word 64).
assert(Lw:w2n low=w2n lg+YJ)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yae _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdpD.
Module QdpE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe.
Definition YlkX f:=if bool_decide(f=strlit "ceil_log2")then Some(Ymm(Yi guestFn_ceil_log2)64)else YaW(Yul YaiA(strlit "max"))f.
Definition YlkY(g:exp 64)(b:prog 64):option N:=Some(34000000000000).
Definition tree_price:N:=82068190993137.
Lemma YlkZ:normal_quote_using YlkY YlkX merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylka {F}:@Ydt F YlkX.
Proof.
intros f args p sh n L;unfold YlkX;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros[= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP Yh(strlit "ceil_log2"))=Some(Yi guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as<-.
refine(Yaj1 _ _ _ _ _ L _ _).
+vm_compute in L;injection L as<- _<-;reflexivity.
+intros vs body ls rt E;apply Ya4P;exact(Ya3J _ _ Ya33 vs _ _ _ E).
- exact(YJn _ _ YaiB _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations YlkY F merkle.
Proof.
repeat split;intros extra[= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _(Yaj0 Ya3P YkpL ltac:(vm_compute;reflexivity) (Ya4P _ _ YkpM)s r t k M E G W)_);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _(Yaj0 extend_loop(Yjt 32*2)ltac:(vm_compute;reflexivity) (Ya4P _ _ YkpV)s r t k M E G W)_);vm_compute;discriminate.
Qed.
Theorem Ylkb {F}:@Yci F YI merkle tree_price.
Proof. exact(YBq YlkY YlkX Ylka merkle tree_price priced_rows YlkZ). Qed.
End QdpE.
Module QdpF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE.
Definition Ylkc(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some QdpE.tree_price else None.
Lemma Ylkd {F}:@Ydt F Ylkc.
Proof.
intros f ps p sh n D;unfold Ylkc;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros[= <-].
rewrite merkle_decl in D;injection D as<- <- <-;exact Ylkb.
Qed.
Definition Ylke:=Eval vm_compute in match YdL Ylkc YRU with Some n=>n|None=>0 end.
Print Ylke.
Lemma Ylkf {F}:@Yci F YI YRU Ylke.
Proof. refine(Ye8 _ Ylkd _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w(s:state 64 F)j:=exists m,m+j=16/\mapped s/\tree_state m s/\Ya s nkey w/\(m=16 ->w2n w<=offset 16).
Lemma Ylkg {F} w(s:state 64 F):walk_inv w s 16 ->QcT.YbM s YLH(YI YLH+(YI YLH+Ylke)*16).
Proof.
intros Inv r t k E Good W;refine(Ynt YI outer_guard YRU(walk_inv w)Ylke _ 16 s r t Inv E Good k W).
intros x j v o u(m&Sum&M&St&N&End)G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia)St N)in G.
destruct(N.ltb_spec(offset m)(w2n w))as[More|Done];[|injection G as<-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(Ylkf(dec_clock x)_ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(YfT YRU ltac:(vm_compute;reflexivity)_ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w(dec_clock x)u M L St N More Step)as(T&H&B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(YQ _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End QdpF.
Module QdpG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv.
Definition Ylkh:=YI YLH+(YI YLH+Ylke)*16.
Definition Ylki:=segment_base Ya49+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work Ykpq(1+(Ylkh+Ylki)).
Lemma Ylkj {F}:@Yci F YI Ykpq tail_fee.
Proof.
intros s r t k M E G W;refine(YWn Ykpq s(1+(Ylkh+Ylki))_ r t k E G W).
rewrite(proj2 progressive_shape).
intros a[= <-]b[= <-]c[= <-].
set(u:=set_var szname(ValWord(n2w 1))(set_var off(ValWord(n2w 0))(set_var kname(ValWord(n2w 0))s))).
change(QcT.YbM u(Seq YLH Ya49) (1+(Ylkh+Ylki))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ apply Yzq.
- apply(Ylkg w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(Ykpp w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))z Run)as(i&Le&Ki).
pose proof(YQ _ _ _ _ Run Mu)as Mz.
pose proof(Ykps z i Mz Ki Le)as Bound.
pose proof(Yaiz Ya49 z j ltac:(vm_compute;reflexivity) (proj1 Mz)Work)as Cost.
unfold Ylki;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply Yzq;change YLH with(While outer_guard YRU).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite Ya7 in Work;cbn[work_layer]in Work;unfold Qa1.Yam in Work;rewrite Bad in Work;injection Work as<-;unfold Ylkh;apply N.le_add_r.
Qed.
End QdpG.
Module QdpH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p.
Fixpoint prefix_fee(p:prog 64):N:=match p with|DecCall _ _ f _ q=>YI p+(match YaW YaiA f with Some n=>n|None=>0 end+prefix_fee q)
|_=>tail_fee end.
Lemma Ylkk {F} key sh f args q n:YaW YaiA f=Some n ->
@Yci F YI q(prefix_fee q) ->
@Yci F YI(DecCall key sh f args q) (prefix_fee(DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn[prefix_fee];rewrite P.
refine(Yb58 _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt(vs&A&L&Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[p sr]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros x y j;apply(YaiB _ _ _ _ _ D P);exact M.
Qed.
Definition Ylkl:=Eval vm_compute in prefix_fee progressive.
Print Ylkl.
Lemma Ylkm {F}:@Yci F YI progressive Ylkl.
Proof.
assert(Q:prefix_fee progressive=Ylkl)by(vm_compute;reflexivity);rewrite<- Q.
do 3(eapply Ylkk;[vm_compute;reflexivity|]).
exact Ylkj.
Qed.
End QdpH.
Module QdpI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd.
Definition roots:=YaiA|+ (strlit "merkleize",QdpE.tree_price) |+ (strlit "merkleize_progressive",Ylkl).
Lemma YlOm {F}:@Ydt F(YaW roots).
Proof.
exact(Ymx _ _ _ _ _ _(Ymx _ _ _ _ _ _ YaiB merkle_decl Ylkb)progressive_decl Ylkm).
Qed.
Definition Ylkn:=map strlit["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left Yul Ylkn roots.
Definition Yd5S {F}:@Ydt F(YaW leaves):=Yahq Yul(fun m=>@Ydt F(YaW m))Ylkn(fun a b H _=>YJn a b H)Ylkn roots(fun b H=>H)YlOm.
Eval vm_compute in List.map(YaW leaves)Ylkn.
End QdpI.
Module QdpJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv.
Definition Ylko:=slot(Var Local YkqC)i_key 32.
Definition Ylkp g b n:=YI(While g b)+(YI(While g b)+n)*Yjt 32.
Lemma Ylkq {F} g b n(K:state 64 F->Prop):
(forall s,K s->K(dec_clock s)) ->no_loop_control b=true ->
(forall s,mapped s->K s->QcT.YbM s b n) ->moves Ylko 32 K b ->forall s,mapped s->K s->QcT.YbM s(While g b) (Ylkp g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold Ylkp;refine(N.le_trans _ _ _(Ynt YI g b(fun x j=>mapped x/\K x/\ j=1+Ykp1 Ylko 32 x)n _ _ s r t(conj M(conj Inv eq_refl))E Good k W)_).
- intros x j w z y(Mx&J& ->)G V L Step NT;split.
+intros i A;exact(Cost(dec_clock x)Mx(Tick _ J)z y i Step NT A).
+destruct z as[z|].
*destruct z;try lia;exfalso;exact(Ya3x b Plain _ _ Step).
*destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy&a&A&In&A').
change(Ykp0 Ylko x=Some a)in A.
exists(1+Ykp1 Ylko 32 y);split.
-- unfold Ykp1;rewrite A,A';apply N.add_lt_mono_l;apply Ykoz;[lia|exact In].
-- exact(conj(YQ _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,Ykp2;lia.
Qed.
End QdpJ.
Module QdpK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ.
Definition rb:=dispatch YSO YVA.
Definition rg:=YkqG request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YEs w->List.forallb(differs w)YVA=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YEs)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(YkqM YSO w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybe _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YVA dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\
(forall i,Ya s i_key i ->dimword 64-Yfa i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->QcT.YbM s request_loop(YI request_loop+(YI request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Ynt YI rg rb no_kind_inv 1000 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0S a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(Yfa i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaiz rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YRD i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaiz rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdpK.
Module QdpL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ.
Definition rb:=dispatch YSO YVA.
Definition rg:=YkqG request_loop.
Definition Ylkr:N:=Eval vm_compute in match YdL(YaW leaves)rb with Some n=>n|None=>0 end.
Print Ylkr.
End QdpL.
Module QdpM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylkp g b)(YdL(YaW leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YSk ->List.nth_error args j=Some Ylko ->leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Yci F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdL _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylkq g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye8 _ Yd5S _ _ Q a x y i Ma).
- apply(Ykp5 YSk f args i_key(Var Local YkqC)32 j);[exact Ykoy|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykp6 _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaW leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdpM.
Module QdpN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdpM.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match YdL(YaW(outer_prices r)) (Yi guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition request_fee:=Ymm requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End QdpN.
Module QdpO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QcS QdpL.
Definition Ylks(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma Ylkt {F} args w c g fs(s:state 64 F)j:Ya s YEs w ->bool_decide(w=n2w c)=false ->source_work YI(dispatch args fs)s=Some j ->exists k,source_work YI(dispatch args((c,g)::fs))s=Some k/\ k<=10+j.
Proof.
intros K D W;cbn[dispatch];rewrite Ya7;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite<-Ya7,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma Ylku {F} args w fs(s:state 64 F):Ya s YEs w ->List.forallb(differs w)fs=true ->exists k,source_work YI(dispatch args fs)s=Some k/\ k<=Ylks fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite Ya7;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(Ylkt args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold Ylks in*;cbn[List.length];lia].
Qed.
Lemma Ylkv {F} args w f fs(s:state 64 F)j:Ya s YEs w ->pick w fs=Some f ->source_work YI(Call(Some(None,None))f args)s=Some j ->exists k,source_work YI(dispatch args fs)s=Some k/\ k<=Ylks fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(Ylkt args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold Ylks in*;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite Ya7;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite Ya7 in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=Ylks((c,f)::fs)+10+j);lia].
- assert(Kt:Ya t YEs w)by(unfold Ya;rewrite(Ybi YEs(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K).
destruct(Ylku args w fs t Kt R)as(k&T&L);rewrite<-Ya7,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=Ylks((c,f)::fs)+10+j);unfold Ylks in*;cbn[List.length];lia].
Qed.
Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSO.
Definition selected_price f:=YdL(YaW leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YVA=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YEs w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaL YI(selected_call f)s)as(j&J).
destruct(Ylkv YSO w f YVA s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkqN YSO w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye8 _ Yd5S _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End QdpO.
Module QdpP.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk QdIq QdMl QdUC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdWC QdWD.
Import QdWE.
Import QdWF QdWG QdWH QdWI QdWJ.
Import QdWK QdWL QdWM QdWO QwV.
Local Transparent Yh guestAst.
Lemma Ylkw:YlN(strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (Yi guestFn_pack_bytes) (Comb[One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition packed(vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=YkPi vs<=96/\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct[ValWord p;ValWord c])w k.
Definition pack_table:specs:=[(strlit "alloc",Ygf 100);(strlit "memcpy",YlDS);(strlit "memzero",YlDS)].
Lemma Ylkx F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(YY3 F).
- exact(YlDT F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPm F)).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
- apply specs_nil.
Qed.
Lemma Ylky(n:word 64) (c:word 64):w2n n<=96 ->wordLang.word_sh ast.Lsr(n+n2w 31)%w(w2n(n2w 5:word 64))=Some c ->w2n c<=3/\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr(n+n2w 31)%w 5)=Some c)in E;injection E as<-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma Ylkz F:@spec_ok F(strlit "pack_bytes")packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(Ylkx F)Ylkw eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,YlDS;cbn[Yi body].
lwalk;try solve[apply X;unfold after in*;lia].
- change(w2n n<=4096);lia.
- exact(proj2(Ylky n w0 Few Sh)).
- apply R;[unfold after in*;lia|exact(proj1(Ylky n w0 Few Sh))].
Qed.
End QdpP.
Module QdpQ.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk QdIq QdMl QdUC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdWD QdWJ.
Import QdWN QdUD QjJ QdJw QdLR.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma Yll0 F:row_fine F log_row.
Proof.
refine(Ykcn F(strlit "ceil_log2") [(0,8)]200(0,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(0,8)(w2n n))in B;apply Ykcs in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yi body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yvx in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QdpQ.
Module QdpR.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QbM QcB Qa5U QjJ QdJl QnX QdJv QdJw.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work YK4 YaW length_state.
Import QdpI QdpQ.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply Yd5S|constructor;[apply Yll0|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply Ykcm.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QdpR.
Module QdpS.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk QdIq QdMl QdUC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdWC QdWD.
Import QdWE.
Import QdWF QdWG QdWH QdWI QdWJ.
Import QdWK QdWL QdWM QdWO QwV.
Import QdJw QjJ QdpP QdpR.
Local Transparent Yh guestAst.
Lemma vector_decl:YlN(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yi guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygf 100);(strlit "heap_release",Ygf 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlDS);(strlit "memzero",YlDS)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YkS3 F).
- exact(YkS4 F).
- exact(Ylkz F).
- exact(small_good F).
- exact(YlDT F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPm F)).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(Ykcn F(strlit "htr_bytes_vector") [top;(0,96);top]2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply Ykcs in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlDS;cbn[Yi body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QbM QcB QdpI QnX QdpQ.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydt F(YaW fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(leaves,vector_row::snd tree_state)_)).
split;[apply Yd5S|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaW fast_leaves)Ylkn.
End QdpS.
Module QdpT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdpK QdpL QdpN QdpO QdpS.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSO.
Definition selected_price f:=YdL(YaW fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YVA=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YEs w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaL YI(selected_call f)s)as(j&J).
destruct(Ylkv YSO w f YVA s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkqN YSO w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye8 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YVA=Some f ->List.In(f,1%nat)YSk ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YEs w->QcT.YbM s request_loop(Ylkp rg rb single_fee).
Proof.
intros P In Bound;refine(Ylkq rg rb single_fee(fun u:state 64 F=>Ya u YEs w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkqN YSO w f _ a Ka P)in E.
refine(Ykp5 YSk f YSO i_key(Var Local YkqC)32 1(fun u=>Ya u YEs w)Ykoy In(proj2 QdLT.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybi YEs(counted_call f YSO i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykp6 _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=Ylkp rg rb single_fee.
Lemma request_loop_work {F}:@Yci F YI request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YEs w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YVA in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykq5 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Ykq6 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykq7 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykq8 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykq9 _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaW leaves)YkqO with Some n=>n|None=>0 end.
Lemma list_work {F}:@Yci F YI YkqO list_fee.
Proof.
refine(YBq(fun _ _=>Some dispatch_loop_cost)_ Yd5S _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match YdL(YaW request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Yci F YI requests total_requests.
Proof. refine(Ye8 _(Ymx _ _ _ _ _ _ Yd5S YkqU list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QdpT.
Module QdpU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdpS.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylkp g b)(YdL(YaW fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YSk ->List.nth_error args j=Some Ylko ->leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Yci F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdL _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylkq g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye8 _ fast_sound _ _ Q a x y i Ma).
- apply(Ykp5 YSk f args i_key(Var Local YkqC)32 j);[exact Ykoy|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykp6 _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaW fast_leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdpU.
Module QdpV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ.
Definition rb:=dispatch YSO YVA.
Definition rg:=YkqG request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YEs w->List.forallb(differs w)YVA=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YEs)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(YkqM YSO w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybe _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YVA dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\
(forall i,Ya s i_key i ->dimword 64-Yfa i<=j).
Eval vm_compute in segment_base rb.
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->QcT.YbM s request_loop(YI request_loop+(YI request_loop+118)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Ynt YI rg rb no_kind_inv 118 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0S a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(Yfa i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaiz rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YRD i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaiz rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdpV.
Module QdpW.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QbM QcB Qa5U QjJ QdJl QnX QdJv QdJw.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work YK4 length_state.
Import QdpI QdpQ.
Definition economical:=leaves|+ (strlit "memzero",QdVt.zero) |+ (strlit "memcpy",QdVt.copy).
Lemma economical_ok {F}:@Ydt F(YaW economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaW in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVt.YkRw F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVt.zero_bound F ps p sh Decl).
+exact(Yd5S _ _ _ _ _ Decl Lookup).
Qed.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(economical,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[apply Yll0|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Eval vm_compute in match snd tree_state with(_,(_, (x,_)))::_=>x|_=>0 end.
Print small_price.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply Ykcm.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QdpW.
Module QdpX.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk QdIq QdMl QdUC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdWC QdWD.
Import QdWE.
Import QdWF QdWG QdWH QdWI QdWJ.
Import QdWK QdWL QdWM QdWO QwV.
Import QdJw QjJ QdpP QdpW.
Local Transparent Yh guestAst.
Lemma vector_decl:YlN(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yi guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygf 100);(strlit "heap_release",Ygf 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlDS);(strlit "memzero",YlDS)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YkS3 F).
- exact(YkS4 F).
- exact(Ylkz F).
- exact(small_good F).
- exact(YlDT F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPm F)).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(315910500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(Ykcn F(strlit "htr_bytes_vector") [top;(0,96);top]315910500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply Ykcs in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlDS;cbn[Yi body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QbM QcB QdpI QnX QdpQ.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydt F(YaW fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaW fast_leaves)Ylkn.
End QdpX.
Module QdpY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdpV QdpL QdpN QdpO QdpX.
Definition single_fee:N:=2700000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSO.
Definition selected_price f:=YdL(YaW fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YVA=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YEs w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaL YI(selected_call f)s)as(j&J).
destruct(Ylkv YSO w f YVA s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkqN YSO w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye8 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YVA=Some f ->List.In(f,1%nat)YSk ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YEs w->QcT.YbM s request_loop(Ylkp rg rb single_fee).
Proof.
intros P In Bound;refine(Ylkq rg rb single_fee(fun u:state 64 F=>Ya u YEs w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkqN YSO w f _ a Ka P)in E.
refine(Ykp5 YSk f YSO i_key(Var Local YkqC)32 1(fun u=>Ya u YEs w)Ykoy In(proj2 QdLT.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybi YEs(counted_call f YSO i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykp6 _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=Ylkp rg rb single_fee.
Lemma request_loop_work {F}:@Yci F YI request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YEs w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YVA in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykq5 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Ykq6 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykq7 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykq8 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykq9 _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaW leaves)YkqO with Some n=>n|None=>0 end.
Lemma list_work {F}:@Yci F YI YkqO list_fee.
Proof.
refine(YBq(fun _ _=>Some dispatch_loop_cost)_ Yd5S _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match YdL(YaW request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Yci F YI requests total_requests.
Proof. refine(Ye8 _(Ymx _ _ _ _ _ _ Yd5S YkqU list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QdpY.
Module QdpZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdpU QdpT.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",QdpU.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match YdL(YaW(outer_prices r)) (Yi guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition Yll1:=Eval vm_compute in merkle_cost total_requests.
Print Yll1.
End QdpZ.
Module Qdpa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QfK QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ.
Import QdpT QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Import QdJ1 QJ Qaa Qau Qad QeM Qfg QeO QdLI QdPx Qcw QdpZ QdpU.
Import QjJ.
 
Definition heaped(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>G vs/\Yl2K w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>G vs/\Yl2K w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->Yl2K w' ->space w'<=space w ->kr v w' k.
Lemma Yll2 F f ps body sh G n P:FLOOKUP Yh f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(heaped G n P) ->@spec_ok F f(held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh(Gv&Hw&Hx&Hr)r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs(fun k=>k<=n) (fun v _ k=>k<=n/\P vs v)M W L Sh(conj Gv(conj Hw(conj(fun _ h=>h) (fun v _ k a b=>conj a b))))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le&Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as<- <- <-.
destruct(YgT body s t _ Fl M(proj2(Yl2M s w W)Hw)E eq_refl)as(Rm&Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(Yl2M t _ W')Ht)|rewrite<-(Yl2L t _ W'),<-(Yl2L s w W);exact Rm].
Qed.
 
Definition Yll3:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word n)]=>
(forall k,k<=100 ->kx k) /\Yl2K w/\forall v w' k,k<=100 ->Yl2K w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma Yll4 F:@spec_ok F(strlit "alloc")Yll3.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn[Yll3]in H;try contradiction;destruct H as(Hx&Hw&Hr).
pose proof(YY3 F ps body sh D s w _(fun k=>k<=100)(fun _ _ k=>k<=100)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as C.
pose proof(Yl2R F ps body sh D s w[ValWord n] (fun _=>True)(fun _ w' _=>Yl2K w' /\space w'+w2n n<=space w)M W L Sh(conj(fun _=>Logic.I)(conj Hw(fun _ _ _ a b=>conj a b)))r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1&_&C),T as(w' &W' &T1&T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma Yll5 w:space w<=2952790018.
Proof.
assert(Lim:w2n Yz=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
 
Lemma Yll6:FLOOKUP Yh(strlit "ceil_log2")=Some([(strlit "n",One)],(Yi guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yll7:FLOOKUP Yh(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yll8:N:=28.
Definition modest(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word n)]=>w2n n<=2^Yll8|_=>False end.
Definition log_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=Yll8/\w2n n<=2^w2n d|_,_=>False end.
Lemma Yll9(d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl(n2w 1)d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by exact Ld;change(w2n(n2w 1:word 64))with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem YllA F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Yll6 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,Yll8 in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(Yfm(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w1 a(d& -> &Ld&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(Yll9(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply Yvx in G1;cbn[word_cmp]in G1;rewrite Yq6 in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YkRY by(unfold wrap;lia);unfold after;lia].
+apply YAJ in G1;cbn[word_cmp]in G1;rewrite Yq6 in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,Yll8;split;assumption].
Qed.
Definition one_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs with[a;b]=>v=a \/v=b|_=>False end.
Theorem YllB F:@spec_ok F(strlit "max") (heaped(fun _=>True)100 one_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Yll7 eq_refl);intros vs w kx kr Sh(_&Hw&Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma YllC F:@spec_ok F(strlit "heap_mark") (heaped(fun _=>True)100(fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&_&Hx&Hr);exact(YkS3 F ps body sh D s w vs kx kr M W L Sh(conj Hx(fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP Yh(strlit "heap_mark")=Some(ps,(Yi guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem YllD F:@spec_ok F(strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(Yll2 F _ _ _ _ _ _ _ Yll6 ltac:(vm_compute;reflexivity) (YllA F)). Qed.
Theorem YllE F:@spec_ok F(strlit "max") (held(fun _=>True)100 one_of).
Proof. exact(Yll2 F _ _ _ _ _ _ _ Yll7 ltac:(vm_compute;reflexivity) (YllB F)). Qed.
Theorem YllF F:@spec_ok F(strlit "heap_mark") (held(fun _=>True)100(fun _ _=>True)).
Proof. destruct mark_lookup as(ps&sh&D);exact(Yll2 F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (YllC F)). Qed.
End Qdpa.
Module Qdpb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QfK QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ.
Import QdpT QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Import QdJ1 QJ Qaa Qau Qad QeM Qfg QeO QdLI QdPx Qcw QdpZ QdpU QjJ Qdpa.
 
Definition YllG:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP Yh f=Some(ps,(body,sh)) ->YaW QdpS.fast_leaves f=Some n ->@spec_ok F f(Ygf n).
Proof. intros D Q;exact(YxX F _ _ _ _ _ D(QdpS.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition YllH:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));
(strlit "alloc",Yll3);(strlit "memcpy",guarded QJr.fits copy_price YkPj);(strlit "memzero",guarded QJr.fits YkPn(fun _ _=>True));(strlit "sha256_pair",Ygf YllG);(strlit "heap_release",Ygf 5)].
Lemma pair_flat F:@spec_ok F(strlit "sha256_pair") (Ygf YllG).
Proof. flat. Qed.
Lemma YllI F:@spec_ok F(strlit "heap_release") (Ygf 5).
Proof. flat. Qed.
Lemma YllJ F:@specs_ok F YllH.
Proof.
unfold YllH;repeat(apply specs_cons;[|]);[exact(YllD F)|exact(YllE F)|exact(YllF F)|exact(Yll4 F)|exact(YkPm F)|exact(YkPo F)|exact(pair_flat F)|exact(YllI F)|exact specs_nil].
Qed.
Lemma YllK:FLOOKUP Yh(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yi guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YllL(vs:list(panSem.v 64)):Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28/\w2n l<=2^28|_=>False end.
Definition YllM:N:=1360000000000.
 
Lemma YllN(a:word 64):w2n a<=2^28 ->w2n(a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma YllO(c:word 64)r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb(negb(bool_decide(1=0)))false)with false in H;injection H as<-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small(a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in*;rewrite<-(n2w_w2n a),<-(n2w_w2n b)at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma YllP b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with|- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t|- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition YllQ:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma short_price a b:copy_price[a;b;panSem.Val(Word(n2w 32))]=YllQ.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with|- QJr.fits[_;_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end;rewrite ?short_price in*;unfold YllQ in*.
 
Lemma YllR(n d s:word 64)a b:log_of[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln)Sh Sp;unfold Yll8 in Ld;pose proof(Yll9(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite YllN in Sp by exact Up;pose proof(Yll5 b);pose proof(Yll5 a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply YllN;change(2^28)with 268435456;lia.
- rewrite YllN;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(YllR n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Vn& ?Vr)end.
Lemma copy_most a b(x:word 64):w2n x<=2952790016 ->copy_price[a;b;panSem.Val(Word x)]<=35433480902.
Proof. intro H;exact(YllP 38 96(w2n x)2952790016 H). Qed.
Lemma YllS a(x:word 64):w2n x<=2952790016 ->YkPn[a;panSem.Val(Word x)]<=23991419371.
Proof. intro H;exact(YllP 36 65(w2n x)2952790016 H). Qed.
Ltac bulk:=repeat match goal with|H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(copy_most a b x ltac:(lia)));clear H|H:?k<=YkPn[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(YllS a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,Yll3,guarded,priced,Ygf.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem YllT F:@spec_ok F(strlit "merkleize") (heaped YllL YllM(fun _ _=>True)).
Proof.
apply(body_ok F YllH 40 _ _ _ _ _(YllJ F)YllK eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn&Gl).
unfold guestFn_merkleize;open_step;unfold YllH;twalk;try solve[apply Hx;unfold after,YllM in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,YllM in*;lia].
all:try solve[apply Hr;[unfold after,YllM in*;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold QJr.fits,YkPi;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,YllM in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,YllM;lia|split;intro Gc].
- apply Yvx in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,YllM in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(YllO _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Yfm(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,YllM;lia|split;intro Gj].
+apply Yvx in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YllG in*;try solve[apply Hx;unfold after,YllM in*;lia].
eexists;split;[reflexivity|rewrite YkRY by(unfold wrap;lia);unfold after;lia].
+apply YAJ in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,YllM in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,YllM in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfm(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=1351272000100+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,YllM;lia|split;intro Gj].
+apply Yvx in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YllG in*;try solve[apply Hx;unfold after,YllM in*;lia].
eexists;split;[reflexivity|rewrite YkRY by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,YllM in*;lia].
all:apply Hr;[unfold after,YllM in*;lia|exact Logic.I].
Qed.
Theorem YllU F:@spec_ok F(strlit "merkleize") (held YllL YllM(fun _ _=>True)).
Proof. exact(Yll2 F _ _ _ _ _ _ _ YllK ltac:(vm_compute;reflexivity) (YllT F)). Qed.
End Qdpb.
