From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0009 ProofBatch0020 ProofBatch0025 ProofBatch0026 ProofBatch0032 ProofBatch0023 ProofBatch0021 ProofBatch0013 ProofBatch0035 ProofBatch0022 ProofBatch0036 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0018 ProofBatch0024 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src Require list.

Module Q1F.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P QaBT QLe QaBU.
Definition YpI(p ni root:word 64):=if decide(p=n2w 0)then ni else root.
Theorem YbZJ {F} (s t:state 64 F)tab nodes order root cap ni nl n p d bits live tag ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->nl<>p ->~live ni ->~live nl ->live n ->
(p=n2w 0 ->n=root) ->(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->
YIM s nodes root bits cap live tag ->
YkI s nodes ni 24 d ->YkI s nodes nl 24 bits ->w2n(Ykd s nodes nl 16)<=cap ->
memaddrs s(YbO nodes ni(n2w 8)) ->memaddrs s(YbO nodes ni(n2w 16)) ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YIM t nodes(YpI p ni root)bits cap(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP LP Fresh Free Sub Top Parent Strict(Tree&Root&Bounds&Leaves)NT LT Ord D8 D16 T Read I L N P Run.
pose proof(Bounds n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as Width.
assert(DN:ni<>n)by(intro Eq;apply Fresh;rewrite Eq;exact Sub).
assert(LN:nl<>n)by(intro Eq;apply Free;rewrite Eq;exact Sub).
pose proof(YbZH s t tab nodes order cap ni nl n p d bits live tag ret Range BI BL BP Dist NP Fresh Free Sub Bounds Parent Strict Tree NT LT D8 D16 T Read I L N P Run)as NewOrder.
destruct(YbXh s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist DN LN NP T Read I L N P Run)as(Pi&Pl&Pc&_).
set(tag':=Ylb tag ni nl d bits);set(live':=Yj5 live ni nl).
assert(Original:forall i,live i ->tag' i=tag i)by(intros i V;unfold tag',Ylb;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d)by(unfold tag',Ylb;destruct(decide _);congruence).
assert(OldParent:forall i,live i ->i<>n ->Ykd t nodes i 0=Ykd s nodes i 0).
{ intros i V Diff;unfold Ykd;rewrite(YbZI s t tab nodes order cap ni nl n p ret i Range BI BL BN BP(Bounds i V)
ltac:(intro E;apply Fresh;rewrite<-E;exact V)ltac:(intro E;apply Free;rewrite<-E;exact V)Diff T Read I L N P Run);reflexivity. }
assert(Position:forall i,w2n i<=cap ->i<>ni ->i<>p ->Ykd t nodes i 16=Ykd s nodes i 16).
{ intros i B Fst Snd;unfold Ykd;rewrite(YbZ3 s t tab nodes order cap ni nl n p ret i 16 Range BI BL BN BP B
eq_refl ltac:(discriminate) (or_intror(conj Fst Snd))T Read I L N P Run);reflexivity. }
assert(NewParent:live' ni/\tag' ni<>bits/\w2n(Ykd t nodes ni 0)<=cap).
{ rewrite New,(link_value _ _ _ _ _ Pi);split;[unfold live',Yj5;auto|split;[intros Eq;rewrite Eq in Strict;lia|exact BP]]. }
split;[exact NewOrder|split].
- unfold live',YpI,Yj5;destruct(decide(p=n2w 0));auto.
- split;[intros i[V|[->| ->]];auto|].
intros i[V|[->| ->]]isLeaf.
+rewrite(Original i V)in isLeaf;destruct(Leaves i V isLeaf)as(OrderI&Par).
assert(NotP:i<>p)by(intro Eq;subst i;specialize(Parent V);rewrite isLeaf in Parent;lia).
rewrite(Position i(Bounds i V)ltac:(intro Eq;apply Fresh;rewrite<-Eq;exact V)NotP);split;[exact OrderI|intro Different].
destruct(decide(i=n))as[->|Other].
*rewrite(link_value _ _ _ _ _ Pc);exact NewParent.
*assert(NotRoot:i<>root).
{ unfold YpI in Different;destruct(decide(p=n2w 0))as[Zero|];[rewrite<-(Top Zero);exact Other|exact Different]. }
destruct(Par NotRoot)as(VP&Branch&Grand).
rewrite(OldParent i V Other);set(pa:=Ykd s nodes i 0)in*.
split;[unfold live',Yj5;auto|split;[rewrite(Original pa VP);exact Branch|]].
destruct(decide(pa=n))as[->|Ne];[rewrite(link_value _ _ _ _ _ Pc);exact BI|rewrite(OldParent pa VP Ne);exact Grand].
+rewrite New in isLeaf;rewrite isLeaf in Strict;lia.
+rewrite(Position nl BL ltac:(congruence)LP);split;[exact Ord|intro Diff;rewrite(link_value _ _ _ _ _ Pl);exact NewParent].
Qed.
End Q1F.

Module QaBV.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0.
Lemma YbZK {F} (s t:state 64 F)nodes i d b:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->YkI s nodes i 24 b ->
evaluate(YIv,s)=(Some panSem.Break,t) ->w2n d<=w2n b.
Proof.
intros B I D(V&Dom)E.
pose proof(YaYY s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YIv Yr2 Ya6E site Yh guestFn_htab_set panLang.body]in YIv in change YIv with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YHf in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in*;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaS.
assert(Di:Ya inner(strlit "d")d)by(apply Yat;[discriminate|exact D]).
fold Yab8 in Body;rewrite(Yab9 _ _ _ Bi Di)in Body.
destruct(N.ltb_spec(w2n b)(w2n d))as[Lower|Stop];[|exact Stop].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body;cbn[ValWord]in Body;
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(Yio q eq_refl _ _ _ Body)end.
Qed.
End QaBV.

Module QZc.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0 QaBV.
Definition insertion_parent(live:word 64->Prop)(tag:word 64->word 64)(edge:word 64->word 64->Prop)(root d p i:word 64):=
(p=n2w 0/\ i=root) \/ (live p/\ w2n(tag p)<w2n d/\edge p i).
Definition YbZL {F} (s:state 64 F)nodes(bits:word 64)(live:word 64->Prop)(tag:word 64->word 64) (edge:word 64->word 64->Prop):=
forall p i,live p ->tag p<>bits ->(Yfq s nodes p 8 i \/Yfq s nodes p 16 i) ->edge p i.
Theorem YbZM {F} (s t:state 64 F)nodes root d bits live tag edge:
(forall i,live i ->i<>n2w 0) ->YqV s nodes bits live tag ->YbZL s nodes bits live tag edge ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->
(exists i p,Ya s(strlit "n")i/\live i/\Ya s(strlit "p")p/\insertion_parent live tag edge root d p i) ->
evaluate(Yr2,s)=(None,t) ->exists i p,Ya t(strlit "n")i/\live i/\Ya t(strlit "p")p/\
insertion_parent live tag edge root d p i/\w2n d<=w2n(tag i).
Proof.
intros NZ;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->Tree Edges B D Cut(i&p&I&Live&P&Parent)Run.
rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBz eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run;destruct(bool_decide(i=n2w 0))eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;destruct(clock s=?0)eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(YIv,dec_clock s))as[rr u]eqn:E in Run.
destruct(Tree i Live)as(Tag&Width&Children).
assert(Repeat:Yli rr=true ->exists j,live j/\edge i j/\w2n(tag i)<w2n d/\
u=set_var(strlit "n")(ValWord j)(set_var(strlit "p")(ValWord i)(dec_clock s))).
{ intros Rep;destruct(decide(tag i=bits))as[Leaf|Branch].
- exfalso;destruct(YabA(dec_clock s)u nodes i d(tag i)i i rr B I D Tag ltac:(rewrite Leaf;lia)E Rep)as(Lt&_);rewrite Leaf in Lt;lia.
- destruct(Children Branch)as(l&h&L&H&VL&VH&_).
destruct(YabA(dec_clock s)u nodes i d(tag i)l h rr B I D Tag ltac:(auto)E Rep)as(Lt& [Left|Right]).
+exists l;split;[exact VL|split;[apply Edges;[exact Live|exact Branch|left;exact(proj1 L)]|auto]].
+exists h;split;[exact VH|split;[apply Edges;[exact Live|exact Branch|right;exact(proj1 H)]|auto]]. }
assert(Again:Yli rr=true ->evaluate(Yr2,u)=(None,t) ->exists i p,Ya t(strlit "n")i/\live i/\Ya t(strlit "p")p/\
insertion_parent live tag edge root d p i/\w2n d<=w2n(tag i)).
{ intros Rep Next;pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(Decrease:clock u<clock s)by lia.
destruct(Repeat Rep)as(j&V&Link&Lt& ->).
eapply(IH _ Decrease _ eq_refl Tree Edges);[apply Yat;[discriminate|apply Yat;[discriminate|exact B]]|apply Yat;[discriminate|apply Yat;[discriminate|exact D]]|exact Cut| |exact Next].
exists j,i;split;[apply YaS|split;[exact V|split;[apply Yat;[discriminate|apply YaS]|right;auto]]]. }
destruct rr as[[]|];try discriminate Run;try solve[apply Again;[reflexivity|exact Run]].
injection Run as<-;exists i,p;split;[|split;[exact Live|split;[|split;[exact Parent|exact(YbZK(dec_clock s)u nodes i d(tag i)B I D Tag E)]]]].
- unfold Ya;rewrite(YbYJ _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(YbYJ _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
End QZc.

Module QY7.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QZc QN0 QYL Qwd QaZ Qay Qac.
Definition Yk7 {F}(s:state 64 F)nodes(p i:word 64):=Yfq s nodes p 8 i \/Yfq s nodes p 16 i.
End QY7.

Module QaBW.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QxG Qjx Q2V Qhu QaP Q3P QaAq Q0E.
Fixpoint sequence_prefix(k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq h t=>Seq h(sequence_prefix n t)|_,_=>panLang.Skip end.
Fixpoint sequence_rest(k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq _ t=>sequence_rest n t|_,_=>p end.
Lemma YbZN {F} k p(s:state 64 F):
evaluate(Seq(sequence_prefix k p)(sequence_rest k p),s)=evaluate(p,s).
Proof.
revert p s;induction k as[|k IH];intros p s.
- cbn[sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity.
- destruct p;try solve[cbn[sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity].
cbn[sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq(Seq _ _)_));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Seq p1 _)),(evaluate_eqn(Seq p1 p2));cbn[evaluate_body];rewrite !fix_clock_evaluate.
destruct(evaluate(p1,s))as[[r|]u];[reflexivity|pose proof(IH p2 u)as K;rewrite(evaluate_eqn(Seq _ _))in K;cbn[evaluate_body]in K;rewrite fix_clock_evaluate in K;exact K].
Qed.
Definition YbZO:=sequence_prefix 4 YZS.
Theorem YbZP {F} (s t:state 64 F)ret:
evaluate(YZS,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(YbZO,s)=(None,u) /\evaluate(YbZ7,u)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite<-(YbZN 4 YZS s)in Run.
apply(Ydq YbZO YbZ7 s t ret(YL3(fun _=>false)(fun _=>False)ltac:(intros;discriminate)YbZO eq_refl)Run).
Qed.
Example reflected_prefix_writes:YbWZ YbZO=Some(firstn 7 YbWb).
Proof. vm_compute;reflexivity. Qed.
End QaBW.

Module QaBX.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QaAq QxG QaBW Q0E QIX.
Theorem YbZQ {F} (s t:state 64 F)tab nodes ni nl n p:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YbZO,s)=(None,t) ->locals t=locals s/\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(firstn 7(YPF tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)(firstn 7 YbWb) ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w/\List.In(dest,w)(firstn 7(YPF tab nodes ni nl n p))).
{
intros u a k Loc In;unfold YbWb in In;cbn[firstn List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:eexists;eexists;split;[first[eapply YB4;apply B;eassumption|apply Ybd;apply B;exact T]|split;[apply B;eassumption|unfold YPF;cbn[firstn List.In];tauto]].
}
destruct(YbWa _ _ reflected_prefix_writes s t _ _ Facts Run)as(Mem&Loc);auto.
Qed.
Lemma YbZR {F} (s u:state 64 F)tab nodes order cap ni nl n p:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->p<>ni ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YbZO,s)=(None,u) ->
locals u=locals s/\ (forall off,off=8 \/off=16 ->memory u(YbO nodes p(n2w off))=memory s(YbO nodes p(n2w off))) /\
Yj u tab 56=Yj s tab 56.
Proof.
intros(Hdr&Room&Lim)BI BL BN BP Diff T Ns I L N P Run;destruct(YbZQ _ _ _ _ _ _ _ _ T Ns I L N P Run)as(Loc&Mem).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
split;[exact Loc|split].
- intros off O;destruct(Mem(YbO nodes p(n2w off)))as[Same|(w&V&In)];[exact Same|exfalso].
unfold YPF in In;cbn[firstn List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:match type of Eq with YbO _ ?j(n2w ?k)=_=>destruct(YbXg nodes order cap j p k off Room ltac:(assumption)BP ltac:(reflexivity)ltac:(lia)Eq);intuition congruence end.
- destruct(Mem(tab+n2w 56)%w)as[Same|(w&V&In)];[exact Same|exfalso].
unfold YPF in In;cbn[firstn List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:match type of Eq with YbO _ ?j ?k=_=>apply(Yy7 tab nodes cap j k 56 Sep ltac:(assumption)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq end.
Qed.
End QaBX.

Module QaBY.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V Qhu QaP Q3P QaBW QaB4 QgP QaBX.
Definition YbZS(left old:word 64):N:=if decide(left=old)then 8 else 16.

Lemma YbZT {F} (s t:state 64 F)nodes ni n p left ret:
p<>n2w 0 ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->YkI s nodes p 8 left ->
evaluate(YbZ7,s)=(Some(panSem.Return ret),t) ->
forall cell,memory t cell=YbXT(YbO nodes p(n2w(YbZS left n)))ni(memory s)cell.
Proof.
intros NZ Nodes I N P[L D]Run cell.
change(evaluate(Seq(site[left_seq]YbZ7) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydq _ _ _ _ _(YL3(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (site[left_seq]YbZ7)eq_refl)Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
change(evaluate(If(Cmp Equal(Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site[left_seq]YbZ7 with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body eval]in Write;rewrite P in Write;cbn[ValWord word_cmp]in Write.
assert(E:bool_decide(p=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence);rewrite E in Write.
change(evaluate(If(Cmp Equal(panLang.Load One(YHf(strlit "p")(n2w 8)))(Var Local(strlit "n")))
(Store(YHf(strlit "p")(n2w 8))(Var Local(strlit "ni")))
(Store(YHf(strlit "p")(n2w 16))(Var Local(strlit "ni"))),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
pose proof(YaYY s nodes p 8 _ left Nodes P L D)as Read.
cbn[eval]in Write;cbn[eval]in Read;rewrite Read,N in Write;cbn[ValWord word_cmp]in Write.
unfold YbZS;unfold bool_decide in Write;destruct(decide(left=n)).
all:match goal with|-context[YbO _ _(n2w ?off)] =>
let A:=constr:(YB4 s(strlit "p")nodes p(n2w off)Nodes P)in
destruct(YbH s u _(Var Local(strlit "ni"))_ _ A I Write)as(_&Hit&Miss)end.
- unfold YbXT;destruct(decide(cell=YbO nodes p(n2w 8)))as[At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
- unfold YbXT;destruct(decide(cell=YbO nodes p(n2w 16)))as[At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
Qed.
End QaBY.

Module QaBZ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V Qhu QaP Q3P QaBW QaB4 QgP QaBX QaBY QIX.
Theorem YbZU {F} (s t:state 64 F)tab nodes order cap ni nl n p left ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
YkI s nodes p 8 left ->evaluate(YZS,s)=(Some(panSem.Return ret),t) ->
Yj t tab 56=Yj s tab 56/\
(forall off,off=8 \/off=16 ->
memory t(YbO nodes p(n2w off))=
if decide(off=YbZS left n)then Word ni else memory s(YbO nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Ns I L N P[Link Domain]Run.
destruct(YbZP _ _ _ Run)as(u&Prep&Pub).
destruct(YbZR _ _ _ _ _ _ _ _ _ _ Range BI BL BN BP Fresh T Ns I L N P Prep)as(Loc&Fields&Root).
assert(B:forall key w,Ya s key w->Ya u key w)by(unfold Ya;intros;rewrite Loc;assumption).
assert(V:YkI u nodes p 8 left).
{ split;[unfold Yfq;rewrite Fields;auto|rewrite(proj1(evaluate_invariants _ _ _ _ Prep));exact Domain]. }
pose proof(YbZT _ _ _ _ _ _ _ _ NZ(B _ _ Ns)(B _ _ I)(B _ _ N)(B _ _ P)V Pub)as Update.
destruct Range as(Hdr&Room&Lim).
assert(Off:YbZS left n<32)by(unfold YbZS;destruct(decide _);reflexivity).
assert(Small:w2n(n2w(YbZS left n):word 64)=YbZS left n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(YbZS left n<18446744073709551616);lia]).
split.
- unfold Yj in*;rewrite Update;unfold YbXT;destruct(decide _)as[Eq|];[|exact Root].
exfalso;apply(Yy7 tab nodes cap p(n2w(YbZS left n))56);[unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact BP|lia|reflexivity|exact Eq].
- intros off O;rewrite Update;unfold YbXT.
destruct(decide(off=YbZS left n))as[->|Diff].
+destruct(decide _);congruence.
+destruct(decide _)as[Eq|];[|apply Fields;exact O].
exfalso;apply Diff;exact(proj2(YbXg nodes order cap p p off(YbZS left n)Room BP BP ltac:(lia)Off Eq)).
Qed.
End QaBZ.

Module QaBa.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V Qhu QaP Q3P QaBW QaB4 QgP QaBX QaBY QIX QaBZ.
Theorem YbZV {F} (s t:state 64 F)tab nodes order cap ni nl n p left ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
YkI s nodes p 8 left ->evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
Yj t tab 56=Yj s tab 56/\
(forall off,off=8 \/off=16 ->
memory t(YbO nodes p(n2w off))=
if decide(off=YbZS left n)then Word ni else memory s(YbO nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Read I L N P Field Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(Yez 40))YZS,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(YbZU mid t tab nodes order cap ni nl n p left ret Range BI BL BN BP Fresh NZ
ltac:(apply Yat;[discriminate|exact T])ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact L])
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Field Run).
Qed.
End QaBa.

Module Q6N.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A Q1F QLe QZc QY7 QaBa.
Theorem YbZW {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzx s tab ni size stride keys nodes order count cap ->Yan s tab 56 root ->
YIM s nodes root bits cap live tag ->(forall i,live i ->i<>n2w 0) ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YkI s nodes ni 24 d ->YkI s nodes nl 24 bits ->w2n(Ykd s nodes nl 16)<=cap ->
memaddrs s(YbO nodes ni(n2w 8)) ->memaddrs s(YbO nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(Yfl order j)=Word i/\(live i \/i=nl)) ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YCz t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros bits(Layout&BI&Count&_&_&_&Len&_&Ns0&Ns&C&O)Root Tree NZ BL Dist IZ LZ Fresh Free Sub Par Strict TI TL Ord D8 D16 Entries T I L N P Run.
pose proof Tree as(Ordered&Top&Bounds&_);pose proof(Bounds n Sub)as BN.
assert(Cases:(p=n2w 0/\n=root) \/(live p/\w2n(tag p)<w2n d))by(destruct Par as[X|(V&Cut&_)];auto).
assert(BP:w2n p<=cap)by(destruct Cases as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Cases as[(-> &_)|(V&_)];[exact IZ|intro E;apply Fresh;rewrite E;exact V]).
assert(LP:nl<>p)by(destruct Cases as[(-> &_)|(V&_)];[exact LZ|intro E;apply Free;rewrite E;exact V]).
pose proof(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof(YbZJ s t tab nodes order root cap ni nl n p d bits live tag ret Layout BI BL BP Dist NP LP Fresh Free Sub
ltac:(intro Z;destruct Cases as[(_& ->)|(V&_)];[reflexivity|contradiction(NZ _ V Z)])
ltac:(intro V;destruct Cases as[(Z&_)|(_&Cut)];[contradiction(NZ _ V Z)|exact Cut])
Strict Tree TI TL Ord D8 D16 T Read I L N P Run)as NewTree.
assert(Pub:Yj t tab 56=Word(YpI p ni root)).
{ unfold YpI;destruct(decide(p=n2w 0))as[Z|Nonzero].
- apply(YbZA s t tab nodes ni ret);[unfold YbZ4;rewrite<-Z;auto|exact Read|exact Run].
- destruct Cases as[(Z&_)|(V&Cut)];[contradiction|].
assert(Branch:tag p<>bits)by(intro E;rewrite E in Cut;pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(Ordered p V)as(_&_&Children);destruct(Children Branch)as(l&h&Left&_).
rewrite(proj1(YbZV s t tab nodes order cap ni nl n p l ret Layout BI BL BN BP ltac:(congruence)Nonzero T Read I L N P Left Run));exact(proj2 Root). }
assert(Binds:forall k,List.In k YbW9 ->exists i,Ya s k i/\w2n i<=cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction;eexists;split;[exact I|exact BI|exact L|exact BL|exact N|exact BN|exact P|exact BP]. }
assert(Header:forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Other Slot;exact(YbWI _ _ _ _ _ _ _ _ _ Small Other Layout T Read Slot Binds Run). }
split;[exact Layout|split;[exact Count|]];do 4(split;[apply Header;[reflexivity|discriminate|assumption]|]).
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Root)|exact Pub]|split;[exact NewTree|]].
intros j J;rewrite(YbZB s t tab nodes order cap ni nl n p ret j Layout BI BL BN BP ltac:(lia)T Read I L N P Run).
destruct(Entries j J)as(i&E&V);exists i;unfold Yj5;tauto.
Qed.
End Q6N.

Module Ql1.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm Qjx.
Theorem YZX {F G} (s:state 64 F)(t:state 64 G)nodes relocated root bits cap live tag:
YIM s nodes root bits cap live tag ->
(forall i off,live i ->off<32 ->
memory t(YbO relocated i(n2w off))=memory s(YbO nodes i(n2w off)) /\
(memaddrs s(YbO nodes i(n2w off)) ->memaddrs t(YbO relocated i(n2w off)))) ->
YIM t relocated root bits cap live tag.
Proof.
intros(Tree&Root&B&Parents)Frame.
assert(Field:forall i off w,live i ->off<32 ->YkI s nodes i off w ->YkI t relocated i off w).
{ intros i off w L Small(V&D);destruct(Frame i off L Small)as(Eq&Dom);split;[unfold Yfq;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->Ykd t relocated i off=Ykd s nodes i off).
{ intros i off L Small;unfold Ykd;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L)as(Tag&Bound&Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff)as(l&h&Left&Right&Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf)as(Pos&Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff)as(P&Internal&Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
Qed.
End Ql1.

Module Q5j.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa12 QQt QaK QaG Qa0 QbL QaD.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa5n QqA Qo0 Qak QZ Qay QAH QaZ QfR Qdt.
Lemma YbZX x y:x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros X Y E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. Qed.
Section ArrayCopy.
Variable blocks:N.
Hypothesis Size:32*blocks+32<dimword 64.
Definition YbZY {F} (origin s:state 64 F)src dst count:=
(forall k,k<(4*blocks) ->memory s(src+n2w(8*k))%w=memory origin(src+n2w(8*k))%w) /\
(forall k,k<count ->memory s(dst+n2w(8*k))%w=memory origin(src+n2w(8*k))%w).
Definition YbZZ(src dst:word 64):=forall j k,j<(4*blocks) ->k<(4*blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma YbZa {F} (origin s t:state 64 F)src dst j off:
j+off<(4*blocks) ->YbZZ src dst ->w2n dst+(32*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
YbZY origin s src dst(j+off) ->evaluate(Yb3o(8*off),s)=(None,t) ->
Ya t(strlit "src")src/\Ya t(strlit "dst")dst/\Ya t(strlit "i")(n2w(8*j)) /\YbZY origin t src dst(j+off+1).
Proof.
intros Small Apart Room Src Dst I[S D]E.
pose proof(YaXO s dst(8*j) (8*off)Dst I)as At;pose proof(Yb3n s src(8*j) (8*off)Src I)as Read.
rewrite<-N.mul_add_distr_l in At,Read;destruct(YtD _ _ _ _ E)as(v&V).
destruct(YXB _ _ _ _ Read V)as(w& -> &Word).
destruct(YbH s t _ _ _ _ At V E)as(_&New&Old).
pose proof(proj1(Ybj _ _ _ _ E))as L;unfold Ya;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by(apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k(j+off))as[->|Ne].
+rewrite New,<-Word;exact(S _ Small).
+rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
Lemma YbZb {F} (origin s t:state 64 F)src dst j:
j+4<=(4*blocks) ->YbZZ src dst ->w2n dst+(32*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
YbZY origin s src dst j ->evaluate(Yb3p,s)=(None,t) ->YbZY origin t src dst(j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold Yb3p in E.
let rec stores n:=lazymatch type of E with evaluate(Seq(Yb3o ?offset)_,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya4 _ _ _ _ E)as(mid&Step&More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:YbZY origin st src dst(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with YbZY _ _ _ _ ?k=>exact k end)by lia;exact Z);
pose proof(YbZa origin st mid src dst j n ltac:(lia)Apart Room S D I Next Step)as[S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(YcX _ _ _ _ E)as(v&_& ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
Definition YbZc {F} (origin:state 64 F)src dst s:=
Ya s(strlit "src")src/\Ya s(strlit "dst")dst/\exists j,j<=(4*blocks) /\Ya s(strlit "i")(n2w(8*j)) /\YbZY origin s src dst j.
Lemma YbZd {F} (origin s:state 64 F)src dst x:
x+32<=(32*blocks) ->cursor s(strlit "i")(strlit "n")x(32*blocks) ->YbZc origin src dst s ->
YbZZ src dst ->w2n dst+(32*blocks)<dimword 64 ->
YG4(wide_block YBa)s(fun u=>cursor u(strlit "i")(strlit "n")(x+32) (32*blocks) /\YbZc origin src dst u).
Proof.
intros Limit Cur(S&D&j&Small&Index&Words)Apart Room;destruct Cur as(Ix&Len).
assert(Eq:x=8*j)by(apply YbZX;[lia|lia|];unfold Ya in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(Ya3b(wide_block YBa)s eq_refl)as Control.
unfold YG4;destruct(evaluate(wide_block YBa,s))as[[res|]u]eqn:E;[destruct res;trivial||contradiction|].
assert(Advance:Ya u(strlit "i")(n2w(x+32))).
{ pose proof(YoX(strlit "i")(wide_block YBa)32 eq_refl s(n2w x)Ix)as A;rewrite E in A;rewrite<-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key(wide_block YBa)=Some 0 ->Ya s key w ->Ya u key w).
{ intros key w Effect Slot;pose proof(YoX _ _ _ Effect s w Slot)as K;rewrite E in K;cbn[YuV]in K;rewrite(proj1 WORD_ADD_0)in K;exact K. }
split;[split;[exact Advance|exact(Keep(strlit "n")_ eq_refl Len)]|split;[exact(Keep(strlit "src")_ eq_refl S)|split;[exact(Keep(strlit "dst")_ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4))with(x+32)by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(YbZb origin s u src dst j ltac:(lia)Apart Room S D Index Words E).
Qed.
Lemma YbZe {F} (origin s:state 64 F)src dst:
cursor s(strlit "i")(strlit "n")0(32*blocks) ->YbZc origin src dst s ->YbZZ src dst ->w2n dst+(32*blocks)<dimword 64 ->
YG4(Seq(chunk(strlit "i")(strlit "n")32(wide_block YBa))
(chunk(strlit "i")(strlit "n")8(word_block YBa)))s
(fun u=>cursor u(strlit "i")(strlit "n") (32*blocks) (32*blocks) /\YbZY origin u src dst(4*blocks)).
Proof.
intros C Start Apart Room;apply YaGV;eapply YaGc.
- exact(YaGW _ _ 32(wide_block YBa) (32*blocks) (YbZc origin src dst) (fun st H=>H)
ltac:(lia)ltac:(lia) (fun x st Cap Cur Z=>YbZd _ _ _ _ _ Cap Cur Z Apart Room)0 s ltac:(lia)C Start).
- intros u[End(_&_&j&Small&I&Z)].
assert(EndEq:YAE 0(32*blocks)32=32*blocks).
{ unfold YAE,chunk_count;rewrite N.sub_0_r,N.add_0_l,(N.mul_comm 32 blocks),N.div_mul by lia;lia. }
rewrite EndEq in End;change(cursor u(strlit "i")(strlit "n") (32*blocks) (32*blocks))in End.
assert(J:(32*blocks)=8*j)by(apply YbZX;[lia|lia|];pose proof(proj1 End)as V;unfold Ya in V;rewrite I in V;unfold ValWord in V;congruence).
unfold YG4;assert(Skip:evaluate(chunk(strlit "i")(strlit "n")8(word_block YBa),u)=(None,u)).
{ apply YaGi;rewrite(YYF u _ _ 8 true(32*blocks) (32*blocks)End ltac:(lia)ltac:(lia)ltac:(discriminate));destruct(N.leb_spec((32*blocks)+8)(32*blocks));[lia|reflexivity]. }
rewrite Skip;split;[exact End|replace(4*blocks)with j by lia;exact Z].
Qed.
Theorem YbZf {F} (s t:state 64 F)src dst v:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(32*blocks)) ->
aligned 3 src ->aligned 3 dst ->YbZZ src dst ->w2n dst+(32*blocks)<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->YbZY s t src dst(4*blocks).
Proof.
intros S D N As Ad Apart Room E;change(Yh guestFn_memcpy)with(Y3X(strlit "i")(strlit "n")YBa)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0(32*blocks))by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:Ya entry(strlit "src")src)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:YbZc s src dst entry)by(split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(YbZe s entry src dst C Start Apart Room)as Pass.
destruct(YaGh(If(alignment_test YBa)(Seq(chunk(strlit "i")(strlit "n")32(wide_block YBa))(chunk(strlit "i")(strlit "n")8(word_block YBa)))panLang.Skip)
_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n") (32*blocks) (32*blocks) /\YbZY s u src dst(4*blocks))
ltac:(unfold YG4;rewrite YrY;[exact Pass|exact(Yb3r entry src dst Src Dst As Ad)])Body)as(mid& [Cur Data] &Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by
(apply YaGi;first[rewrite(YYF mid _ _ 8 true(32*blocks) (32*blocks)Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|
rewrite(YYF mid _ _ 1 false(32*blocks) (32*blocks)Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];repeat match goal with|-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|]end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr YBa Y3E guestFn_memcpy body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as<- <-;exact Data|discriminate Tail].
Qed.
End ArrayCopy.
End Q5j.

Module Q4S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import QZ Q5j Qjc.
Lemma YbZg base(idx:word 64)lane:
YbO base idx(n2w(8*lane))=(base+n2w(8*(4*w2n idx+lane)))%w.
Proof.
unfold YbO;rewrite<-(n2w_w2n idx)at 1;rewrite word_mul_n2w,word_add_n2w;f_equal;f_equal;lia.
Qed.
Lemma YbZh blocks src dst:
w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
YbZZ blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n)in Same;rewrite !Yq in Same by lia;lia.
Qed.
End Q4S.

Module QaBb.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI QaAn.
Import alignment.
Lemma YbZi {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,Yw7 s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJX s tab heap cap stride ->
evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJX w tab next cap stride/\ w2n heap+(2*cap+1)*d<=w2n next/\
Yj w tab off=panSem.Word heap/\ aligned 3 next/\ (forall cell,w2n cell+8<=w2n heap ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code&T&Loc&N&Hp&Below&Limit)E.
destruct(YbWR key _ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(Width _ Loc))E)
as(u&fin&next&Exact&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\ Yw7 u cap stride/\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yw7,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(Ydq _ _ _ _ _(Ymh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (Yez off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAF(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbH _ _ _(Var Local key)_ _(Ybd v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybj _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yw7 w cap stride)by(unfold Yw7,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJX;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(left;exact Low);rewrite Mu;reflexivity.
Qed.
End QaBb.

Module QaBc.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD.
Import alignment.
Import QaBI Qjc Q4S QAH.
Lemma YbZj {F} (s t:state 64 F)de ne tab off old:
Ya s(strlit "t")tab ->Yj s tab off=Word old ->
evaluate(copy_call de(Yez off)ne,s)=(None,t) ->eval s(Yez off)=Some(ValWord old).
Proof.
intros T Cell Run;destruct(YbC _ _ _ _ _ Run I)as(vs&pc&ls&sh&rv&u&Args&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s de)as[destv|];[|discriminate Args];destruct(eval s(Yez off))as[v|]eqn:Read;[|discriminate Args].
destruct(YXB s _ _ _(Ybd s _ tab(n2w off)T)Read)as(w& -> &M).
unfold Yj in Cell;rewrite Cell in M;injection M as<-;reflexivity.
Qed.
End QaBc.

Module QaBd.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD.
Import alignment.
Import QaBI Qjc Q4S QAH Qej QaBb QaBc.
Lemma YbZk {F} (s t:state 64 F)tab cap ret:
Ya s(strlit "t")tab ->Ya s(strlit "ncap")(n2w(2*cap)) ->
evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->
forall cell,cell<>(tab+n2w 16)%w ->cell<>(tab+n2w 80)%w ->memory t cell=memory s cell.
Proof.
intros T N E cell Dist16 Dist80.
destruct(YcO _ _ _ _ _ _ E)as(u&First&Tail).
destruct(YtD _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(Yez 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybj _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbH _ _ _(Var Local(strlit "ncap"))_ _(Ybd _ _ _(n2w 80)Tu)Nu Put)as(_&Stored&Other2).
rewrite(Ypb _ _ _ Ret);change(memory z cell=memory s cell);rewrite Other2,Other1 by assumption;reflexivity.
Qed.
Lemma YbZl base(idx:word 64)lane cap:
w2n idx<=cap ->lane<4 ->w2n base+32*(cap+1)<dimword 64 ->
w2n base<=w2n(YbO base idx(n2w(8*lane))) /\w2n(YbO base idx(n2w(8*lane)))+8<=w2n base+32*(cap+1).
Proof. intros Ix L Room;rewrite YbZg,Yq by lia;lia. Qed.
End QaBd.

Module QaBe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Theorem YbZm {F} (s t:state 64 F)src dst blocks v:
32*blocks+32<dimword 64 ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(32*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(YbO dst i(n2w(8*lane)))=memory s(YbO src i(n2w(8*lane))).
Proof.
intros Size S D N As Ad Apart Room Run i lane I L.
destruct(YbZf blocks Size s t src dst v S D N As Ad(YbZh blocks src dst Apart Room)Room Run)as(_&Target).
rewrite !YbZg,Target by lia;reflexivity.
Qed.

Lemma YbZn {F} (s t:state 64 F)de se ne src dst blocks:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(YbO dst i(n2w(8*lane)))=memory s(YbO src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbC _ _ _ _ _ Run I)as(vs&pc&ls&sh&rv&u&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call;exact(YbZm entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call)end.
Qed.

Lemma YbZo {F} (s t:state 64 F)tab heap old cap stride q ret:
YJX s tab heap cap stride ->Yj s tab 40=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+32*(cap+1)<=w2n heap ->
(2*cap+1)*32<dimword 64 ->(cap+1)*32+32<dimword 64 ->
evaluate(YaaN(strlit "nodes")40(panLang.Const(n2w 32))q,s)=(Some(panSem.Return ret),t) ->
exists(w fin:state 64 F)next,YJX w tab next cap stride/\w2n heap+(2*cap+1)*32<=w2n next/\Yj w tab 40=Word heap/\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\
forall i lane,w2n i<=cap ->lane<4 ->memory w(YbO heap i(n2w(8*lane)))=memory s(YbO old i(n2w(8*lane))).
Proof.
intros(Code&T&Loc&N&Hp&Below&Limit)Old As Ad Apart Large Small E.
destruct(YbYM(strlit "nodes")_ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(eq_refl:eval s(panLang.Const(n2w 32))=Some(ValWord(n2w 32))))E)
as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:Yw7 u cap stride)by(destruct Loc as(I&K);unfold Yw7,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "nodes")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(Ydq _ _ _ _ _(Ymh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+32*(cap+1)<dimword 64)by(pose proof(w2n_lt next);lia).
assert(Source:eval u(Yez 40)=Some(ValWord old))by(eapply YbZj;[exact Tu|unfold Yj;rewrite Mu;exact Old|exact Copy]).
pose proof(YaaU u _ cap 32(proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 32))=Some(ValWord(n2w 32))))as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(YbZn u v(Var Local(strlit "nodes"))_ _ old heap(cap+1)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YxT _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "nodes")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbH _ _ _(Var Local(strlit "nodes"))_ _(Ybd v _ _(n2w 40)Tv)Dv Put)as(_&Slot&Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YAF(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybj _ _ _ _ Put)as(Lw&Gw).
assert(Ew:YJX w tab next cap stride).
{ unfold YJX;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold Yw7,Ya in*;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yo;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i lane Ix L;rewrite Other.
- specialize(Moved i lane ltac:(lia)L);rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite YbZg,!Yq in Eq by lia;lia.
Qed.

Theorem YbZp {F} (s t:state 64 F)tab heap old cap stride ret:
YJX s tab heap cap stride ->Yj s tab 40=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
exists nodes,Yj t tab 40=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(YbO nodes idx(n2w(8*lane)))=memory s(YbO old idx(n2w(8*lane))).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold YPl in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(YbZi(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes&w&fin&Ew&KeyRoom&_&AlignNew&KeepK&R1&F1).
assert(Hdr:Yj w tab 40=Word old).
{ unfold Yj;rewrite KeepK;[exact Old|rewrite Yq by(pose proof(w2n_lt heap);lia);lia|frame_offsets]. }
destruct(YbZo w fin tab nodes old cap stride _ ret Ew Hdr Align AlignNew ltac:(lia)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))R1)as(x&z&order&Ex&NodeRoom&Ptr&R2&F2&Copied).
destruct(YbZi(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop&y&last&Ey&OrderRoom&_&_&KeepO&R3&F3).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbZk y last tab cap ret Ty Ny R3)as Finish.
assert(BelowOrder:w2n tab+88<=w2n order)by lia.
exists nodes;split.
- unfold Yj;rewrite<-F1,<-F2,<-F3,Finish,KeepO;try frame_offsets;[exact Ptr|rewrite Yq by(pose proof(w2n_lt order);lia);lia].
- split;[exact AlignNew|split;[lia|]];intros idx lane I L.
pose proof(YbZl old idx lane cap I L ltac:(pose proof(w2n_lt heap);lia))as(OldLow&OldHigh).
pose proof(YbZl nodes idx lane cap I L ltac:(pose proof(w2n_lt order);lia))as(NewLow&NewHigh).
assert(Header:forall(f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yq;pose proof(w2n_lt old);lia).
specialize(Copied idx lane I L);rewrite<-F1,<-F2,<-F3,Finish,KeepO;
try solve[lia|intro E;apply(f_equal w2n)in E;rewrite Header in E by lia;lia].
rewrite Copied,KeepK;[reflexivity|lia|intro E;apply(f_equal w2n)in E;rewrite Header in E by lia;lia].
Qed.

Theorem YbZq {F} (s t:state 64 F)tab heap old cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yj s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists nodes,Yj t tab 40=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(YbO nodes idx(n2w(8*lane)))=memory s(YbO old idx(n2w(8*lane))).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YbZp st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaBe.

Module QaBf.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm Qjx.
Theorem YbZr {F G} (s:state 64 F)(t:state 64 G)nodes relocated root bits cap live tag:
YIM s nodes root bits cap live tag ->
(forall i off,live i ->List.In off[0;8;16;24] ->
memory t(YbO relocated i(n2w off))=memory s(YbO nodes i(n2w off)) /\
(memaddrs s(YbO nodes i(n2w off)) ->memaddrs t(YbO relocated i(n2w off)))) ->
YIM t relocated root bits cap live tag.
Proof.
intros(Tree&Root&B&Parents)Frame.
assert(Field:forall i off w,live i ->List.In off[0;8;16;24] ->YkI s nodes i off w ->YkI t relocated i off w).
{ intros i off w L Small(V&D);destruct(Frame i off L Small)as(Eq&Dom);split;[unfold Yfq;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->List.In off[0;8;16;24] ->Ykd t relocated i off=Ykd s nodes i off).
{ intros i off L Small;unfold Ykd;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L)as(Tag&Bound&Edges);split;[apply Field;[exact L|cbn;auto|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff)as(l&h&Left&Right&Rest).
exists l,h;split;[apply Field;[exact L|cbn;auto|exact Left]|split;[apply Field;[exact L|cbn;auto|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf)as(Pos&Parent).
rewrite(Read i 16 L ltac:(cbn;auto)),(Read i 0 L ltac:(cbn;auto));split;[exact Pos|intros Diff].
destruct(Parent Diff)as(P&Internal&Grand);cbv zeta;rewrite(Read _ 0 P ltac:(cbn;auto));auto.
Qed.
End QaBf.

Module QaBg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa12 QQt QaK QaG Qa0 QbL QaD.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa5n QqA Qo0 Qak QZ Qay QAH QaZ QfR Qdt Q5j.
Section SlotCopy.
Variable blocks:N.
Hypothesis Size:8*blocks+32<dimword 64.
Definition YbZs {F} (origin s:state 64 F)src dst count:=
(forall k,k<(blocks) ->memory s(src+n2w(8*k))%w=memory origin(src+n2w(8*k))%w) /\
(forall k,k<count ->memory s(dst+n2w(8*k))%w=memory origin(src+n2w(8*k))%w).
Definition YbZt(src dst:word 64):=forall j k,j<(blocks) ->k<(blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma YbZu {F} (origin s t:state 64 F)src dst j off:
j+off<(blocks) ->YbZt src dst ->w2n dst+(8*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
YbZs origin s src dst(j+off) ->evaluate(Yb3o(8*off),s)=(None,t) ->
Ya t(strlit "src")src/\Ya t(strlit "dst")dst/\Ya t(strlit "i")(n2w(8*j)) /\YbZs origin t src dst(j+off+1).
Proof.
intros Small Apart Room Src Dst I[S D]E.
pose proof(YaXO s dst(8*j) (8*off)Dst I)as At;pose proof(Yb3n s src(8*j) (8*off)Src I)as Read.
rewrite<-N.mul_add_distr_l in At,Read;destruct(YtD _ _ _ _ E)as(v&V).
destruct(YXB _ _ _ _ Read V)as(w& -> &Word).
destruct(YbH s t _ _ _ _ At V E)as(_&New&Old).
pose proof(proj1(Ybj _ _ _ _ E))as L;unfold Ya;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by(apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k(j+off))as[->|Ne].
+rewrite New,<-Word;exact(S _ Small).
+rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
Lemma YbZv {F} (origin s t:state 64 F)src dst j:
j+4<=(blocks) ->YbZt src dst ->w2n dst+(8*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
YbZs origin s src dst j ->evaluate(Yb3p,s)=(None,t) ->YbZs origin t src dst(j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold Yb3p in E.
let rec stores n:=lazymatch type of E with evaluate(Seq(Yb3o ?offset)_,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya4 _ _ _ _ E)as(mid&Step&More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:YbZs origin st src dst(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with YbZs _ _ _ _ ?k=>exact k end)by lia;exact Z);
pose proof(YbZu origin st mid src dst j n ltac:(lia)Apart Room S D I Next Step)as[S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(YcX _ _ _ _ E)as(v&_& ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
Definition YbZw {F} (origin:state 64 F)src dst s:=
Ya s(strlit "src")src/\Ya s(strlit "dst")dst/\exists j,j<=(blocks) /\Ya s(strlit "i")(n2w(8*j)) /\YbZs origin s src dst j.
Lemma YbZx {F} (origin s:state 64 F)src dst x:
x+32<=(8*blocks) ->cursor s(strlit "i")(strlit "n")x(8*blocks) ->YbZw origin src dst s ->
YbZt src dst ->w2n dst+(8*blocks)<dimword 64 ->
YG4(wide_block YBa)s(fun u=>cursor u(strlit "i")(strlit "n")(x+32) (8*blocks) /\YbZw origin src dst u).
Proof.
intros Limit Cur(S&D&j&Small&Index&Words)Apart Room;destruct Cur as(Ix&Len).
assert(Eq:x=8*j)by(apply YbZX;[lia|lia|];unfold Ya in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(Ya3b(wide_block YBa)s eq_refl)as Control.
unfold YG4;destruct(evaluate(wide_block YBa,s))as[[res|]u]eqn:E;[destruct res;trivial||contradiction|].
assert(Advance:Ya u(strlit "i")(n2w(x+32))).
{ pose proof(YoX(strlit "i")(wide_block YBa)32 eq_refl s(n2w x)Ix)as A;rewrite E in A;rewrite<-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key(wide_block YBa)=Some 0 ->Ya s key w ->Ya u key w).
{ intros key w Effect Slot;pose proof(YoX _ _ _ Effect s w Slot)as K;rewrite E in K;cbn[YuV]in K;rewrite(proj1 WORD_ADD_0)in K;exact K. }
split;[split;[exact Advance|exact(Keep(strlit "n")_ eq_refl Len)]|split;[exact(Keep(strlit "src")_ eq_refl S)|split;[exact(Keep(strlit "dst")_ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4))with(x+32)by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(YbZv origin s u src dst j ltac:(lia)Apart Room S D Index Words E).
Qed.
Lemma YbZy {F} (origin s:state 64 F)src dst x:
x+8<=(8*blocks) ->cursor s(strlit "i")(strlit "n")x(8*blocks) ->YbZw origin src dst s ->
YbZt src dst ->w2n dst+(8*blocks)<dimword 64 ->
YG4(word_block YBa)s(fun u=>cursor u(strlit "i")(strlit "n")(x+8) (8*blocks) /\YbZw origin src dst u).
Proof.
intros Limit Cur(S&D&j&Small&Index&Words)Apart Room;destruct Cur as(Ix&Len).
assert(Eq:x=8*j)by(apply YbZX;[lia|lia|];unfold Ya in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(Ya3b(word_block YBa)s eq_refl)as Control.
unfold YG4;destruct(evaluate(word_block YBa,s))as[[res|]u]eqn:E;[destruct res;trivial||contradiction|].
assert(Advance:Ya u(strlit "i")(n2w(x+8))).
{ pose proof(YoX(strlit "i")(word_block YBa)8 eq_refl s(n2w x)Ix)as A;rewrite E in A;rewrite<-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key(word_block YBa)=Some 0 ->Ya s key w ->Ya u key w).
{ intros key w Effect Slot;pose proof(YoX _ _ _ Effect s w Slot)as K;rewrite E in K;cbn[YuV]in K;rewrite(proj1 WORD_ADD_0)in K;exact K. }
split;[split;[exact Advance|exact(Keep(strlit "n")_ eq_refl Len)]|split;[exact(Keep(strlit "src")_ eq_refl S)|split;[exact(Keep(strlit "dst")_ eq_refl D)|exists(j+1);split;[lia|split]]]].
- replace(8*(j+1))with(x+8)by lia;exact Advance.
- change(evaluate(Seq(Yb3o 0)(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))),s)=(None,u))in E.
destruct(Ya4 _ _ _ _ E)as(v&Put&End);destruct(YcX _ _ _ _ End)as(w&_& ->).
destruct(YbZu origin s v src dst j 0 ltac:(lia)Apart Room S D Index ltac:(rewrite N.add_0_r;exact Words)Put)as(_&_&_&New).
now rewrite N.add_0_r in New.
Qed.
Lemma YbZz {F} (origin s:state 64 F)src dst:
cursor s(strlit "i")(strlit "n")0(8*blocks) ->YbZw origin src dst s ->YbZt src dst ->w2n dst+(8*blocks)<dimword 64 ->
YG4(Seq(chunk(strlit "i")(strlit "n")32(wide_block YBa))
(chunk(strlit "i")(strlit "n")8(word_block YBa)))s
(fun u=>cursor u(strlit "i")(strlit "n") (8*blocks) (8*blocks) /\YbZs origin u src dst(blocks)).
Proof.
intros C Start Apart Room;apply YaGV;eapply YaGc.
- exact(YaGW _ _ 32(wide_block YBa) (8*blocks) (YbZw origin src dst) (fun st H=>H)
ltac:(lia)ltac:(lia) (fun x st Cap Cur Z=>YbZx _ _ _ _ _ Cap Cur Z Apart Room)0 s ltac:(lia)C Start).
- intros u[End Progress].
set(m:=YAE 0(8*blocks)32)in*.
assert(EndRange:m<=8*blocks/\ m mod 8=0).
{ unfold m,YAE,chunk_count;rewrite N.sub_0_r,N.add_0_l;split;lia. }
eapply YaGc.
+exact(YaGW _ _ 8(word_block YBa) (8*blocks) (YbZw origin src dst) (fun st H=>H)
ltac:(lia)ltac:(lia) (fun x st Cap Cur Z=>YbZy _ _ _ _ _ Cap Cur Z Apart Room)m u ltac:(lia)End Progress).
+intros v[Final(_&_&j&Small&I&Z)].
assert(Eq:YAE m(8*blocks)8=8*blocks)by(unfold YAE,chunk_count;lia).
rewrite Eq in Final;split;[exact Final|].
assert(J:8*blocks=8*j)by(apply YbZX;[lia|lia|];pose proof(proj1 Final)as V;unfold Ya in V;rewrite I in V;unfold ValWord in V;congruence).
assert(j=blocks)by lia;subst j;exact Z.
Qed.
Theorem Yba0 {F} (s t:state 64 F)src dst v:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(8*blocks)) ->
aligned 3 src ->aligned 3 dst ->YbZt src dst ->w2n dst+(8*blocks)<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->YbZs s t src dst(blocks).
Proof.
intros S D N As Ad Apart Room E;change(Yh guestFn_memcpy)with(Y3X(strlit "i")(strlit "n")YBa)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0(8*blocks))by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:Ya entry(strlit "src")src)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:YbZw s src dst entry)by(split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(YbZz s entry src dst C Start Apart Room)as Pass.
destruct(YaGh(If(alignment_test YBa)(Seq(chunk(strlit "i")(strlit "n")32(wide_block YBa))(chunk(strlit "i")(strlit "n")8(word_block YBa)))panLang.Skip)
_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n") (8*blocks) (8*blocks) /\YbZs s u src dst(blocks))
ltac:(unfold YG4;rewrite YrY;[exact Pass|exact(Yb3r entry src dst Src Dst As Ad)])Body)as(mid& [Cur Data] &Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by
(apply YaGi;first[rewrite(YYF mid _ _ 8 true(8*blocks) (8*blocks)Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|
rewrite(YYF mid _ _ 1 false(8*blocks) (8*blocks)Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];repeat match goal with|-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|]end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr YBa Y3E guestFn_memcpy body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as<- <-;exact Data|discriminate Tail].
Qed.
End SlotCopy.
End QaBg.

Module QaBh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv Qec QaBg.
Lemma Yba1 order(i:word 64):Yfl order i=(order+n2w(8*w2n i))%w.
Proof. unfold Yfl;rewrite<-(n2w_w2n i)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. Qed.
Theorem Yba2 {F} (s t:state 64 F)src dst blocks v:
8*blocks+32<dimword 64 ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(8*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i,w2n i<blocks ->memory t(Yfl dst i)=memory s(Yfl src i).
Proof.
intros Size S D N As Ad Apart Room Run i I.
assert(Separated:YbZt blocks src dst)by(intros j k J K Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia).
destruct(Yba0 blocks Size s t src dst v S D N As Ad Separated Room Run)as(_&Target).
rewrite !Yba1,Target by lia;reflexivity.
Qed.

Lemma Yba3 {F} (s t:state 64 F)de se ne src dst blocks:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(8*blocks))) ->8*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i,w2n i<blocks ->memory t(Yfl dst i)=memory s(Yfl src i).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbC _ _ _ _ _ Run I)as(vs&pc&ls&sh&rv&u&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call;exact(Yba2 entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call)end.
Qed.

Lemma Yba4 {F} (s t:state 64 F)tab heap old cap stride q ret:
YJX s tab heap cap stride ->Yj s tab 48=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+8*(cap+1)<=w2n heap ->
(2*cap+1)*8<dimword 64 ->(cap+1)*8+32<dimword 64 ->
evaluate(YaaN(strlit "order")48(panLang.Const(n2w 8))q,s)=(Some(panSem.Return ret),t) ->
exists(w fin:state 64 F)next,YJX w tab next cap stride/\w2n heap+(2*cap+1)*8<=w2n next/\Yj w tab 48=Word heap/\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\
forall i,w2n i<=cap ->memory w(Yfl heap i)=memory s(Yfl old i).
Proof.
intros(Code&T&Loc&N&Hp&Below&Limit)Old As Ad Apart Large Small E.
destruct(YbYM(strlit "order")_ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(eq_refl:eval s(panLang.Const(n2w 8))=Some(ValWord(n2w 8))))E)
as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:Yw7 u cap stride)by(destruct Loc as(I&K);unfold Yw7,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "order")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(Ydq _ _ _ _ _(Ymh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+8*(cap+1)<dimword 64)by(pose proof(w2n_lt next);lia).
assert(Source:eval u(Yez 48)=Some(ValWord old))by(eapply YbZj;[exact Tu|unfold Yj;rewrite Mu;exact Old|exact Copy]).
pose proof(YaaU u _ cap 8(proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 8))=Some(ValWord(n2w 8))))as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(Yba3 u v(Var Local(strlit "order"))_ _ old heap(cap+1)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YxT _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "order")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbH _ _ _(Var Local(strlit "order"))_ _(Ybd v _ _(n2w 48)Tv)Dv Put)as(_&Slot&Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YAF(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybj _ _ _ _ Put)as(Lw&Gw).
assert(Ew:YJX w tab next cap stride).
{ unfold YJX;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold Yw7,Ya in*;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yo;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yba1,!Yq in Eq by lia;lia.
Qed.
End QaBh.

Module QaBi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBh Qec.
Theorem Yba5 {F} (s t:state 64 F)tab heap old cap stride ret:
YJX s tab heap cap stride ->Yj s tab 48=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
exists nodes,Yj t tab 48=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\
forall idx,w2n idx<=cap ->memory t(Yfl nodes idx)=memory s(Yfl old idx).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold YPl in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(YbZi(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes&w&fin&Ew&KeyRoom&_&AlignNew&KeepK&R1&F1).
destruct(YbZi(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order&x&z&Ex&NodeRoom&_&AO&KeepN&R2&F2).
assert(Header:forall(f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yq;pose proof(w2n_lt old);lia).
assert(Hdr:Yj x tab 48=Word old).
{ unfold Yj;rewrite KeepN,KeepK;try frame_offsets;try(rewrite Header by lia;lia);exact Old. }
destruct(Yba4 x z tab order old cap stride _ ret Ex Hdr Align AO ltac:(lia)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))R2)as(y&last&stop&Ey&OrderRoom&Ptr&R3&F3&Copied).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbZk y last tab cap ret Ty Ny R3)as Finish.
exists order;split.
- unfold Yj;rewrite<-F1,<-F2,<-F3,Finish;try frame_offsets;exact Ptr.
- split;[exact AO|split;[lia|]];intros i I.
assert(Src:w2n(Yfl old i)=w2n old+8*w2n i)by(rewrite Yba1;apply Yq;pose proof(w2n_lt heap);lia).
assert(Dst:w2n(Yfl order i)=w2n order+8*w2n i)by(rewrite Yba1;apply Yq;pose proof(w2n_lt stop);lia).
rewrite<-F1,<-F2,<-F3,Finish,(Copied i I),KeepN,KeepK;
try solve[reflexivity|lia|intro E;apply(f_equal w2n)in E;rewrite Header in E by lia;lia].
Qed.

Theorem Yba6 {F} (s t:state 64 F)tab heap old cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yj s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists nodes,Yj t tab 48=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\
forall idx,w2n idx<=cap ->memory t(Yfl nodes idx)=memory s(Yfl old idx).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Yba5 st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaBi.

Module QaBj.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw.
Theorem Yba7 {F} (s t:state 64 F)tab heap cap stride field ret:
field=56 ->
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yabl s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert(Post:@Yabm F field cap stride YPl).
{ unfold YPl;apply(Yabp _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yabp _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yabp _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yabq;lia. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;
unfold Yw7,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaBj.

Module Q5N.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBe QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QoT QRt Ql1 Q23 QgP Qxy.
Definition YIR {F} (s:state 64 F)tab nodes order root bytes pos nl cap live tag:=
Yan s tab 56 root/\ YIM s nodes root(bytes*n2w 8)%w cap live tag/\
YkI s nodes nl 24(bytes*n2w 8)%w/\Yfq s nodes nl 16 pos/\
forall j,w2n j<w2n(pos+n2w 1)%w ->exists i,memory s(Yfl order j)=Word i/\(live i \/i=nl).
End Q5N.

Module QaBk.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qlp QjO.
Definition Yba8:exp 64:=Var Local(strlit "b").
Definition Yba9:exp 64:=LoadByte(Op Add[Var Local(strlit "key");panLang.Shift ast.Lsr Yba8(panLang.Const(n2w 3))]).
Definition YbaA:exp 64:=Op And[Yba8;panLang.Const(n2w 7)].
Definition YbaB:exp 64:=Cmp Equal(Op And[panLang.Shift ast.Lsr Yba9(Op Sub[panLang.Const(n2w 7);YbaA]);panLang.Const(n2w 1)])(panLang.Const(n2w 0)).
Lemma YbaC {F} (s:state 64 F)a b:Ya s(strlit "key")a ->Ya s(strlit "b")b ->
eval s Yba9=option_map(fun x=>ValWord(w2w x:word 64))(Yhn s(a+n2w(w2n b/8))%w).
Proof.
intros A B;cbn[Yba9 Yba8 eval extra.OPT_MMAP];rewrite A,B.
change(match Yhn s(a+(word_lsr b 3+n2w 0))%w with Some x=>Some(ValWord(w2w x:word 64))|None=>None end=option_map(fun x=>ValWord(w2w x:word 64))(Yhn s(a+n2w(w2n b/8))%w)).
rewrite(proj1 WORD_ADD_0),word_lsr_n2w_div;reflexivity.
Qed.
Lemma YbaD {F} (s:state 64 F)b:Ya s(strlit "b")b ->
eval s YbaA=Some(ValWord(n2w(w2n b mod 8))).
Proof.
intro B;cbn[YbaA Yba8 eval extra.OPT_MMAP];rewrite B.
change(Some(ValWord(word_and b(word_and(n2w 7)word_T)))=Some(ValWord(n2w(w2n b mod 8)))).
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones;reflexivity.
Qed.
Lemma YbaE {F} (s:state 64 F)a b:
Ya s(strlit "key")a ->Ya s(strlit "b")b ->
eval s YbaB=option_map(fun bit:bool=>ValWord(if bit then(n2w 0:word 64)else n2w 1))(YcT s a b).
Proof.
intros A B;pose proof(YbaC s a b A B)as P;pose proof(YbaD s b B)as W.
unfold YbaB;cbn[eval extra.OPT_MMAP]in P,W|- *;rewrite P,W.
unfold YcT;destruct(Yhn s(a+n2w(w2n b/8))%w)as[byte|];[|reflexivity].
set(j:=w2n b mod 8);assert(J:j<8)by(apply N.mod_lt;discriminate).
assert(Ids:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
unfold Y82,YbXp,w2w;cbn[option_map];destruct Ids as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
all:match goal with|-context[bool_decide(?w=n2w 0)]=>destruct(bool_decide(w=n2w 0))eqn:Z end.
all:lazymatch type of Z with ?q=_=>lazymatch goal with|- @eq _ _ ?rhs=>change(Some(ValWord(if q then(n2w 1:word 64)else n2w 0))=rhs);rewrite Z;reflexivity end end.
Qed.
End QaBk.

Module QaBl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Q4g QHD Qbf QbW QcV Qat Qa4 QgP QaBk Qlp.
Lemma YbaF {F} (s t:state 64 F)nodes i bits b l h key r:
Ya s(strlit "key")key ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->
YkI s nodes i 24 b -> (b<>bits ->YkI s nodes i 8 l/\ YkI s nodes i 16 h) ->
evaluate(leaf_body,s)=(r,t) ->Yli r=true ->
b<>bits/\ exists bit:bool,YcT s key b=Some bit/\ t=set_var(strlit "n") (ValWord(if bit then h else l))s.
Proof.
intros Key B I Bits(Val&Dom)Links E Repeats.
pose proof(YaYY s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YHf in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in*.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yat;[discriminate|exact Bits]).
change(set_locals(locals s|+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as<- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|];destruct(Links Diff)as[(Vl&Dl) (Vh&Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yat;[discriminate|exact I]).
lazymatch type of Body with context[eval u ?g]=>change g with YbaB in Body end;rewrite(YbaE u key b ltac:(apply Yat;[discriminate|exact Key])Bu)in Body.
change(YcT u key b)with(YcT s key b)in Body.
destruct(YcT s key b)as[[|]|]eqn:Bit.
+exists true;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(YHf(strlit "n")(n2w 16))),u)=(r,z))in Body;
pose proof(YaYX _ _ u z _ r(YaYY u nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Ya5d;discriminate.
+exists false;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(YHf(strlit "n")(n2w 8))),u)=(r,z))in Body;
pose proof(YaYX _ _ u z _ r(YaYY u nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Ya5d;discriminate.
+injection Body as<- <-;discriminate Repeats.
Qed.
End QaBl.

Module Q8z.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QaAv Qlp QaBl QQM Qjc.
Definition YtN {F} (s:state 64 F)nodes key(tag:word 64->word 64)i:=
option_map(fun bit:bool=>Ykd s nodes i(if bit then 16 else 8))(YcT s key(tag i)).
Inductive lookup_path(next:word 64->option(word 64))(stop:word 64->Prop):word 64->word 64->Prop:=
|path_end i:stop i ->lookup_path next stop i i
|path_edge i c leaf:~stop i ->next i=Some c ->lookup_path next stop c leaf ->lookup_path next stop i leaf.
Lemma YbaG {F} (s t:state 64 F)nodes bits live tag key i next:
YqV s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->
Ya s(strlit "n")i ->live i ->Ya s(strlit "key")key ->YtN s nodes key tag=next ->
evaluate(YAh,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\live leaf/\
lookup_path next(fun j=>j=n2w 0 \/tag j=bits)i leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Key Next Run.
change YAh with(While(YBz(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBz eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;injection Run as<-;exists i;split;[exact I|split;[exact Live|constructor;auto]]. }
assert(NZ:i<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
assert(Move:Yli res=true ->evaluate(YAh,u)=(None,t) ->
exists leaf,Ya t(strlit "n")leaf/\live leaf/\lookup_path next(fun j=>j=n2w 0 \/tag j=bits)i leaf).
{ intros Rep Tail;destruct(O _ Live)as(Tag&_&Edges);destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YbaF(dec_clock s)u nodes i bits(tag i)l h key res Key B I K Tag ltac:(auto)E Rep)as(_&bit&Bit&State).
set(c:=if bit then h else l);assert(VC:live c)by(unfold c;destruct bit;assumption).
assert(Edge:next i=Some c).
{ rewrite<-Next;unfold YtN;change(YcT(dec_clock s)key(tag i))with(YcT s key(tag i))in Bit;rewrite Bit.
unfold c,Ykd;destruct bit;cbn[option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
subst u;destruct(IH _ Step _ c eq_refl O ltac:(apply Yat;[discriminate|exact B])
ltac:(apply Yat;[discriminate|exact K])(YaS _ _ _)VC ltac:(apply Yat;[discriminate|exact Key])Next Tail)
as(leaf&Fn&Good&Path);exists leaf;split;[exact Fn|split;[exact Good|eapply path_edge;[tauto|exact Edge|exact Path]]]. }
destruct res as[r|];[destruct r|];try discriminate Run;try solve[exact(Move eq_refl Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWt _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|apply path_end;right;exact(YbXI(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
End Q8z.

Module QaBm.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1.

Import Qa34 QaBk Qlp.
Lemma YbaH {F} (s t:state 64 F)nodes i d b l h key r:
Ya s(strlit "key")key ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->
YkI s nodes i 24 b -> (w2n b<w2n d ->YkI s nodes i 8 l/\ YkI s nodes i 16 h) ->
evaluate(YIv,s)=(r,t) ->Yli r=true ->
w2n b<w2n d/\
exists bit:bool,YcT s key b=Some bit/\ t=set_var(strlit "n")(ValWord(if bit then h else l))(set_var(strlit "p")(ValWord i)s).
Proof.
intros Key B I D(V&Dom)Links E Repeats.
pose proof(YaYY s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YIv Yr2 Ya6E site Yh guestFn_htab_set panLang.body]in YIv in change YIv with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YHf in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in*;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaS.
assert(Di:Ya inner(strlit "d")d)by(apply Yat;[discriminate|exact D]).
fold Yab8 in Body;rewrite(Yab9 _ _ _ Bi Di)in Body.
destruct(N.ltb_spec(w2n b) (w2n d))as[Lower|Stop].
all:cbn[ValWord]in Body.
2:{ change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;injection Body as<- <-;discriminate Repeats. }
split;[exact Lower|];destruct(Links Lower)as[(Vl&Dl)(Vh&Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Ii:Ya inner(strlit "n")i)by(apply Yat;[discriminate|exact I]).
rewrite Ii in Body;destruct(is_valid_value _ _ _ _)in Body;[|injection Body as<- <-;discriminate Repeats].
set(child:=set_var(strlit "p") (ValWord i)inner).
change(set_kvar Local(strlit "p") (ValWord i)inner)with child in Body.
assert(N:Ya child(strlit "nodes")nodes)by(apply Yat;[discriminate|apply Yat;[discriminate|exact B]]).
assert(J:Ya child(strlit "n")i)by(apply Yat;[discriminate|exact Ii]).
rewrite(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
lazymatch type of Body with context[eval ?st ?g]=>change g with YbaB in Body end.
assert(CKey:Ya child(strlit "key")key)by(apply Yat;[discriminate|apply Yat;[discriminate|exact Key]]).
assert(Cb:Ya child(strlit "b")b)by(apply Yat;[discriminate|exact Bi]).
rewrite(YbaE child key b CKey Cb)in Body;change(YcT child key b)with(YcT s key b)in Body.
destruct(YcT s key b)as[[|]|]eqn:Bit.
- exists true;split;[reflexivity|];pose proof(YaYX _ _ child z _ r(YaYY child nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Ya6G;discriminate.
- exists false;split;[reflexivity|];pose proof(YaYX _ _ child z _ r(YaYY child nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Ya6G;discriminate.
- injection Body as<- <-;discriminate Repeats.
Qed.
End QaBm.

Module QaBn.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0 QaBV Q8z QaBm Qjc Qlp.
Theorem YbaI {F} (s t:state 64 F)nodes key i leaf bits live tag d:
YqV s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "key")key ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->
w2n d<=w2n bits ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(Yr2,s)=(None,t) ->
exists atnode,Ya t(strlit "n")atnode/\live atnode/\w2n d<=w2n(tag atnode) /\
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->Tree NZ Live B Key I D Cut Path Run.
rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBz eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run;destruct(bool_decide(i=n2w 0))eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;destruct(clock s=?0)eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(YIv,dec_clock s))as[rr u]eqn:E in Run.
destruct(Tree i Live)as(Tag&Width&Children).
assert(Move:Yli rr=true ->evaluate(Yr2,u)=(None,t) ->
exists atnode,Ya t(strlit "n")atnode/\live atnode/\w2n d<=w2n(tag atnode) /\
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf).
{ intros Rep Tail;destruct(decide(tag i=bits))as[End|More].
- exfalso;destruct(YabA(dec_clock s)u nodes i d(tag i)i i rr B I D Tag ltac:(rewrite End;lia)E Rep)as(Lt&_);rewrite End in Lt;lia.
- destruct(Children More)as(l&h&L&H&VL&VH&_).
destruct(YbaH(dec_clock s)u nodes i d(tag i)l h key rr Key B I D Tag ltac:(auto)E Rep)as(_&bit&Bit&State).
set(c:=if bit then h else l);assert(VC:live c)by(unfold c;destruct bit;assumption).
assert(Edge:YtN s nodes key tag i=Some c).
{ unfold YtN;change(YcT(dec_clock s)key(tag i))with(YcT s key(tag i))in Bit;rewrite Bit.
unfold c,Ykd;destruct bit;cbn[option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
assert(Suffix:lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)c leaf).
{ inversion Path as[idx Stop|idx child last Internal Selected Rest];subst.
- destruct Stop as[Stop|Stop];[exact(False_ind _(NZ _ Live Stop))|contradiction].
- rewrite Edge in Selected;injection Selected as<-;exact Rest. }
pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(Step:clock u<clock s)by lia;subst u.
exact(IH _ Step _ c eq_refl Tree NZ VC ltac:(repeat(apply Yat;[discriminate|]);exact B)
ltac:(repeat(apply Yat;[discriminate|]);exact Key)(YaS _ _ _)
ltac:(repeat(apply Yat;[discriminate|]);exact D)Cut Suffix Tail). }
destruct rr as[[]|];try discriminate Run;try solve[apply Move;[reflexivity|exact Run]].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbYJ _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|split;[exact(YbZK(dec_clock s)u nodes i d(tag i)B I D Tag E)|exact Path]]].
Qed.
End QaBn.

Module Q5C.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0 QaBV Q8z QaBm Qjc Qlp QaBn.
Inductive child_path(field:word 64->N->word 64) (tag:word 64->word 64)(bits:word 64):word 64->word 64->Prop:=
|below_self i:child_path field tag bits i i
|below_child i(side:bool)c leaf:tag i<>bits ->field i(if side then 16 else 8)=c ->
child_path field tag bits c leaf ->child_path field tag bits i leaf.
Definition below {F} (s:state 64 F)nodes:=child_path(Ykd s nodes).
Lemma YbaJ {F} (s:state 64 F)nodes key tag bits i leaf:
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->below s nodes tag bits i leaf.
Proof.
intro Path;induction Path as[i Stop|i c leaf Internal Selected Path IH];[apply below_self|].
unfold YtN in Selected;destruct(YcT s key(tag i))as[side|];[|discriminate Selected].
injection Selected as<-;eapply below_child;[intro E;apply Internal;right;exact E|reflexivity|exact IH].
Qed.
Definition YJ6 {F} (s:state 64 F)nodes(live:word 64->Prop)(tag stored:word 64->word 64)bits:=
forall i(side:bool)leaf,live i ->tag i<>bits ->tag leaf=bits ->
below s nodes tag bits(Ykd s nodes i(if side then 16 else 8))leaf ->
YcT s(stored leaf)(tag i)=Some side.
Theorem YbaK {F} (s t:state 64 F)nodes key i leaf bits live tag stored d:
YqV s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "key")key ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->
YcT s key d<>YcT s(stored leaf)d ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(Yr2,s)=(None,t) ->
exists cut,Ya t(strlit "n")cut/\live cut/\ w2n d<w2n(tag cut) /\below s nodes tag bits cut leaf.
Proof.
intros O NZ Live B Key I D Width Leaf Partition Diff Path Run.
destruct(YbaI s t nodes key i leaf bits live tag d O NZ Live B Key I D ltac:(lia)Path Run)
as(cut&C&V&Bound&Suffix).
exists cut;split;[exact C|split;[exact V|split;[|eapply YbaJ;exact Suffix]]].
destruct(N.eq_dec(w2n d)(w2n(tag cut)))as[Eq|];[|lia].
assert(EqW:d=tag cut)by(rewrite<-(n2w_w2n d),<-(n2w_w2n(tag cut)),Eq;reflexivity).
assert(Internal:tag cut<>bits)by(intro E;rewrite E in Eq;lia).
exfalso;apply Diff;rewrite EqW.
inversion Suffix as[idx Stop|idx c last NStop Selected Rest];subst.
- destruct Stop as[Z|End];[contradiction(NZ _ V Z)|contradiction].
- unfold YtN in Selected;destruct(YcT s key(tag cut))as[side|]eqn:Q;[|discriminate Selected].
injection Selected as<-;symmetry;eapply Partition;[exact V|exact Internal|reflexivity|eapply YbaJ;exact Rest].
Qed.
End Q5C.

Module QaBo.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QZc QN0 QYL Qwd QaZ Qay Qac QY7 Q5C Qlp Q8z.
Theorem YbaL {F} (s t:state 64 F)tail nodes root bits live tag d key stored leaf ret:
(forall i,live i ->i<>n2w 0) ->YqV s nodes bits live tag ->live root ->Ya s(strlit "d")d ->w2n d<w2n bits ->
Ya s(strlit "key")key ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->
YcT s key d<>YcT s(stored leaf)d ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
eval s(YwV 40)=Some(ValWord nodes) ->eval s(YwV 56)=Some(ValWord root) ->
evaluate(YEM tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,(exists i p,Ya u(strlit "n")i/\live i/\Ya u(strlit "p")p/\
insertion_parent live tag(Yk7 s nodes)root d p i/\w2n d<w2n(tag i) /\below s nodes tag bits i leaf) /\ Yl u=Yl s/\
(forall key,walk_preserves key Yr2=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ Yl fin=Yl t.
Proof.
intros NZ O Live D Cut Key Leaf Partition Dist Path Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YwV 40)=Some v)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero&next& [= <-] &More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&fin&Read&E& ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YwV 56)=eval s(YwV 56))by
(unfold YwV;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabP s nodes root)in*.
destruct(Ydq _ _ _ _ _(@YacQ F)E)as(u&Loop&Tail).
exists u,fin;split.
- assert(Ns:Ya entry(strlit "nodes")nodes)by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(De:Ya entry(strlit "d")d)by(repeat(apply Yat;[discriminate|]);exact D).
assert(Ke:Ya entry(strlit "key")key)by(repeat(apply Yat;[discriminate|]);exact Key).
destruct(YbZM entry u nodes root d bits live tag(Yk7 s nodes)NZ O
ltac:(intros par i _ _ Edge;exact Edge)Ns De ltac:(lia)
ltac:(exists root,(n2w 0);split;[apply YaS|split;[exact Live|split;[apply Yat;[discriminate|apply YaS]|left;auto]]])Loop)
as(i&p&I&Li&P&Parent&Bound).
destruct(YbaK entry u nodes key root leaf bits live tag stored d O NZ Live Ns Ke(YaS _ _ _)De Cut Leaf Partition Dist Path Loop)
as(j&J&Lj&Strict&Below).
unfold Ya in I,J;rewrite I in J;injection J as<-;exists i,p;auto 8.
- pose proof(proj1(Y8D(strlit "t")Yr2 eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros name Safe Ns N P;pose proof(proj1(Y8D name Yr2 Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)name=FLOOKUP(locals entry)name)in K.
rewrite K;unfold entry,YabP;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaBo.

Module QaBp.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0 QYL Qwd QaZ Qac Qay.
Lemma YbaM {F} (s t:state 64 F)nodes idx d tag p:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "p")p ->Ya s(strlit "d")d ->
YkI s nodes idx 24 tag ->w2n d<=w2n tag ->evaluate(Yr2,s)=(None,t) ->
Ya t(strlit "n")idx/\Ya t(strlit "p")p.
Proof.
intros B I P D Tag Cut Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YBz(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run;
destruct(negb _)in Run;[|injection Run as<-;auto].
destruct(clock s=?0)in Run;[discriminate Run|];destruct(evaluate(YIv,dec_clock s))as[res u]eqn:E in Run.
assert(No:Yli res=true ->False).
{ intro Rep;destruct(YabA(dec_clock s)u nodes idx d tag idx idx res B I D Tag ltac:(lia)E Rep)as(Below&_);lia. }
destruct res as[[]|];try discriminate Run;try solve[exfalso;apply No;reflexivity].
injection Run as<-;unfold Ya;split;
[rewrite(YbYJ _ _(strlit "n")ltac:(discriminate)E);exact I|rewrite(YbYJ _ _(strlit "p")ltac:(discriminate)E);exact P].
Qed.
Theorem YbaN {F} (s t:state 64 F)tail nodes root tag d ret:
YkI s nodes root 24 tag ->Ya s(strlit "d")d ->w2n d<=w2n tag ->
eval s(YwV 40)=Some(ValWord nodes) ->eval s(YwV 56)=Some(ValWord root) ->
evaluate(YEM tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,Ya u(strlit "n")root/\Ya u(strlit "p")(n2w 0) /\Yl u=Yl s/\
(forall key,walk_preserves key Yr2=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\Yl fin=Yl t.
Proof.
intros Tag D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YwV 40)=Some v)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero&next& [= <-] &More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&fin&Read&E& ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YwV 56)=eval s(YwV 56))by
(unfold YwV;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabP s nodes root)in*.
destruct(Ydq _ _ _ _ _(@YacQ F)E)as(u&Loop&Tail).
destruct(YbaM entry u nodes root d tag(n2w 0)ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|apply YaS])ltac:(repeat(apply Yat;[discriminate|]);exact D)Tag Cut Loop)as(N&P).
exists u,fin;split;[exact N|split;[exact P|]].
pose proof(proj1(Y8D(strlit "t")Yr2 eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns ND PD;pose proof(proj1(Y8D key Yr2 Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)key=FLOOKUP(locals entry)key)in K.
rewrite K;unfold entry,YabP;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaBp.

Module QaBq.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP QaBF Qac QaBB QaBG.
Lemma YbaO {F} (s t:state 64 F)a b i:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i")(n2w i) ->
evaluate(YFX,s)=(None,t) ->Yhn s(a+n2w i)%w=Yhn s(b+n2w i)%w.
Proof.
intros A B I Body;pose proof Body as Run;rewrite diff_structure in Run.
destruct(YdU _ _ _ _ _ _ Run)as(v&fin&Read&_).
destruct(YbYB s a b i v A B I Read)as(x&y&X&Y& ->).
rewrite X,Y;destruct(decide(x=y))as[->|D];[reflexivity|exfalso].
exact(YbXw s t _(YbXz x y D)Read Body).
Qed.
Lemma YbaP {F} (s t:state 64 F)addr:Yl s=Yl t ->Yhn s addr=Yhn t addr.
Proof. intro Fr;unfold Yhn;f_equal;[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)]. Qed.
Definition YbaQ {F} (s:state 64 F)a b size(v:panSem.v 64):=
exists i j x y,i<size/\ j<8/\ Yhn s(a+n2w i)%w=Some x/\Yhn s(b+n2w i)%w=Some y/\
v=ValWord(n2w(i*8+j)) /\ Y82(w2n x)j<>Y82(w2n y)j/\
(forall k,k<j ->Y82(w2n x)k=Y82(w2n y)k) /\
(forall k,k<i ->Yhn s(a+n2w k)%w=Yhn s(b+n2w k)%w).
Lemma YbaR {F} (base s t:state 64 F)a b i size ret:
code s=Yi ->Yl s=Yl base ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len")i size ->
(forall k,k<i ->Yhn base(a+n2w k)%w=Yhn base(b+n2w k)%w) ->
evaluate(While Y9g YFX,s)=(Some(panSem.Return ret),t) ->YbaQ base a b size ret.
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Code Frame A B Bound Fit(I&L)Prefix Run.
assert(G:eval s Y9g=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn[Y9g local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(N.ltb_spec i size)as[Go|Stop];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(Ya5L(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ya5A(strlit "i")Ya5I 1 eq_refl) (dec_clock s)_ I)as Inc.
destruct(evaluate(YFX,dec_clock s))as[[rr|]u]eqn:Body;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as ->_;destruct(YbYC(dec_clock s)u a b i ret A B I Body)as(x&y&j&X&Y&J&V&D&Earlier).
exists i,j,x,y;assert(Eq:forall addr,Yhn s addr=Yhn base addr)by
(intro addr;unfold Yhn;f_equal;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]).
change(Yhn s(a+n2w i)%w=Some x)in X;change(Yhn s(b+n2w i)%w=Some y)in Y;rewrite Eq in X,Y;repeat split;assumption.
- pose proof(@YB9 F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)YFX eq_refl(dec_clock s)u _ Code Body)as Fu.
pose proof(evaluate_clock _ _ _ _ Body)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Inc.
assert(Extended:forall k,k<i+1 ->Yhn base(a+n2w k)%w=Yhn base(b+n2w k)%w).
{ intros k K;destruct(N.eq_dec k i)as[->|];[|apply Prefix;lia].
rewrite<-!(YbaP(dec_clock s)base _ Frame);exact(YbaO(dec_clock s)u a b i A B I Body). }
apply(IH(clock u)ltac:(lia)u eq_refl(i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body)Code) (eq_trans Fu Frame));
try lia;try exact Extended;try exact Run;unfold cursor,Ya in*;try split;try exact Inc;
first[rewrite(Ybk(strlit "a")YFX eq_refl _ _ _ Body Logic.I);exact A
|rewrite(Ybk(strlit "b")YFX eq_refl _ _ _ Body Logic.I);exact B
|rewrite(Ybk(strlit "key_len")YFX eq_refl _ _ _ Body Logic.I);exact L].
Qed.
Theorem YbaS {F} (s t:state 64 F)a b hit size ret:
code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->hit<size ->YbXx s a b hit ->
Ya s(strlit "key_len") (n2w size) ->size*8<dimword 64 ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
YbaQ s a b size ret.
Proof.
intros Code A B Hit Witness L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&u& [= <-] &Body&_).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by
(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Y9g YFX) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Y9g YFX,entry))as[[o|]v]eqn:Loop.
- injection Body as ->_;eapply(YbaR s entry v a b 0 size _ Code eq_refl);[apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact B]|lia|lia|exact Cur|intros;lia|exact Loop].
- exfalso;eapply(YbXy s entry v a b 0 hit size Code eq_refl Witness);[apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
End QaBq.

Module QaBr.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaBS QaBL QaBG QaBQ QaB9 QaBB QjO QaBq Qlp.
Lemma YbaT {F} (s t:state 64 F)tail a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s Yoe=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->size*8<dimword 64 ->Y60 s a b size ->
evaluate(Yab7 tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8/\ YcT s a d<>YcT s b d/\
(exists side:bool,YcT s b d=Some side/\YcT s a d=Some(negb side)) /\
(forall q,w2n q<w2n d ->YcT s a q=YcT s b q) /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin.
Proof.
intros M B A Len Fit D Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite B,A,Len in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations)in Look;
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct D as(j&x&y&Small&X&Y&Diff).
destruct(YbaS entry z b a j size val(proj1 M)eq_refl eq_refl Small
(YbY0 entry b a j y x Y X ltac:(congruence))eq_refl Fit Call)
as(i&k&u&w&Inside&K&U&W& -> &Dist&Earlier&Bytes).
set(d:=n2w(i*8+k):word 64)in*.
assert(Whole:w2n d=i*8+k)by(unfold d;rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Bit:YcT s a d<>YcT s b d).
{ unfold YcT;rewrite Whole;replace((i*8+k)/8)with i by(apply N.div_unique with k;lia).
replace((i*8+k)mod 8)with k by(apply N.mod_unique with i;lia).
change(Yhn s(b+n2w i)%w=Some u)in U;change(Yhn s(a+n2w i)%w=Some w)in W;
rewrite U,W;cbn;congruence. }
assert(Sides:exists side:bool,YcT s b d=Some side/\YcT s a d=Some(negb side)).
{ exists(Y82(w2n u)k);unfold YcT;rewrite Whole;replace((i*8+k)/8)with i by(apply N.div_unique with k;lia);
replace((i*8+k)mod 8)with k by(apply N.mod_unique with i;lia).
change(Yhn s(b+n2w i)%w=Some u)in U;change(Yhn s(a+n2w i)%w=Some w)in W;rewrite U,W;cbn[option_map].
destruct(Y82(w2n u)k),(Y82(w2n w)k);intuition congruence. }
assert(Prefix:forall q,w2n q<w2n d ->YcT s a q=YcT s b q).
{ intros q Low;rewrite Whole in Low;pose proof(N.div_mod(w2n q)8 ltac:(discriminate))as Decomp;
pose proof(N.mod_lt(w2n q)8 ltac:(discriminate))as SmallBit.
unfold YcT;destruct(N.eq_dec(w2n q/8)i)as[EqI|Ne].
- rewrite EqI;change(Yhn s(b+n2w i)%w=Some u)in U;change(Yhn s(a+n2w i)%w=Some w)in W;
rewrite W,U;cbn[option_map];f_equal;symmetry;apply Earlier;lia.
- specialize(Bytes(w2n q/8)ltac:(lia));change(Yhn s(b+n2w(w2n q/8))%w=Yhn s(a+n2w(w2n q/8))%w)in Bytes;rewrite Bytes;reflexivity. }
pose proof(@YB9 F _(fun w=>w) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_htab_first_diff)eq_refl entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s))by(apply YaXv;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite<-Eq;split;[lia|auto 8].
Qed.
End QaBr.

Module QaBs.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QgP.

Import QaBK Qa37 Qa35 QIH Qa0B Qoe Q2U Qac QaP QaBS QaBL QaBG QaBQ QaB9 QaBB QjO QaBo Q5C Q8z Qlp QY7 QZc Qwd QYL QN0 QaBr.
Definition YOP {F} (s:state 64 F)nodes live tag stored bits:=
forall i x y,live i ->tag x=bits ->tag y=bits ->
below s nodes tag bits i x ->below s nodes tag bits i y ->
forall q,w2n q<w2n(tag i) ->YcT s(stored x)q=YcT s(stored y)q.
End QaBs.

Module QaBt.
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
Import Q4J QaBH Qo0 QaP.
Definition YbaU k:exp 64:=Op Add([Var Local(strlit "src");Var Local(strlit "i")]++
if k=?0 then[]else[Const(n2w k)]).
Lemma YbaV {F} (s:state 64 F)dst x k:
Ya s(strlit "src")dst ->Ya s(strlit "i") (n2w x) ->
eval s(YbaU k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold YbaU;destruct(N.eqb_spec k 0)as[->|Nz];cbn[eval extra.OPT_MMAP app];rewrite D,X.
- change(Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint byte_copy_block(remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(StoreByte(YaXN offset)(LoadByte(YbaU offset)))(byte_copy_block n(offset+1)step)
end.
Lemma YbaW {F} count k step(initial s t:state 64 F)dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i+k+N.of_nat count<=size ->Q4J.copy_prefix initial s dst src(i+k) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "i")(n2w i) ->
evaluate(byte_copy_block count k step,s)=(None,t) ->
Q4J.copy_prefix initial t dst src(i+k+N.of_nat count).
Proof.
revert s k;induction count as[|count IH];intros s k D S Sep Bound Prefix DB SB I Run.
- cbn[byte_copy_block]in Run;destruct(YcX _ _ _ _ Run)as(val&Eq& ->);rewrite N.add_0_r;exact Prefix.
- cbn[byte_copy_block]in Run;destruct(Ya4 _ _ _ _ Run)as(u&Store&Tail).
assert(Next:Q4J.copy_prefix initial u dst src((i+k)+1)).
{ eapply(YbYI initial s u dst src size(i+k));[exact D|exact S|exact Sep|lia|exact Prefix|
exact(YaXO _ _ _ _ DB I)|exact(YbaV _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,Ya s key val ->Ya u key val).
{ intros key val Value;pose proof Store as St;rewrite evaluate_eqn in St;cbn[evaluate_body]in St;
destruct(eval s(YaXN k))as[[[addr]| | ]|];try discriminate St;
destruct(eval s(LoadByte(YbaU k)))as[[[w]| | ]|];try discriminate St;
destruct(mem_store_byte _ _ _ _ _);[|discriminate St];injection St as<-;exact Value. }
replace(i+k+N.of_nat(Datatypes.S count))with(i+(k+1)+N.of_nat count)by lia.
apply(IH u(k+1)D S Sep ltac:(lia));[replace(i+(k+1))with(i+k+1)by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End QaBt.

Module QaBu.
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
Import Q4J QaBH Qo0 QaP QaBt.
Lemma YbaX {F} (initial s t:state 64 F)dst src size i full count d:
d=N.of_nat count ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=byte_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
Q4J.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists j,j<=size/\size<j+d/\cursor t(strlit "i")(strlit "n")j size/\Ya t(strlit "dst")dst/\
Ya t(strlit "src")src/\Q4J.copy_prefix initial t dst src j.
Proof.
intros Size Pos Unit Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i)as remaining;revert i Heqremaining s;induction remaining as[rem IH]using(well_founded_induction N.lt_wf_0).
intros i ->s Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite(YYF _ _ _ _ full i size Cur Bound Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Go|Stop].
2:{ injection Run as<-;exists i;auto 8 with arith. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ya3b p(dec_clock s)Ordinary)as R;rewrite Body in R;destruct r;contradiction||discriminate Run. }
destruct Cur as(I&N);pose proof(YbaW count 0 d initial(dec_clock s)u dst src i size D S Sep ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix)DB SB I Body)as New;rewrite N.add_0_r,<-Size in New.
pose proof(YoX _ _ _ Step(dec_clock s)_ I)as I';rewrite Body in I';cbn[YuV]in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->Ya s key w ->Ya u key w).
{ intros k w C V;pose proof(YoX _ _ _ C(dec_clock s)_ V)as Q;rewrite Body in Q;cbn[YuV]in Q;rewrite(proj1 WORD_ADD_0)in Q;exact Q. }
exact(IH(size-(i+d))ltac:(lia) (i+d)eq_refl u Go(conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB)New Run).
Qed.
End QaBu.

Module QaBv.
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
Import Q4J QaBH Qo0 QaP QaBt QaBu.
Definition YbaY:=match Yh guestFn_memcpy with Dec _ _ _(Seq _ rest)=>rest|_=>panLang.Skip end.
Theorem YbaZ {F} (initial s t:state 64 F)dst src size i ret:
size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
Q4J.copy_prefix initial s dst src i ->evaluate(YbaY,s)=(Some(panSem.Return ret),t) ->
Q4J.copy_prefix initial t dst src size.
Proof.
intros Fit D S Sep Bound Cur DB SB Prefix Run.
set(loop:=fun n d full=>While(chunk_guard(strlit "i")(strlit "n")d full)(byte_copy_block n 0 d)).
change(evaluate(Seq(loop 8%nat 8 true)(Seq(loop 1%nat 1 false)(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydq _ _ _ _ _(YaXT _(byte_copy_block 8 0 8)eq_refl)Run)as(u&Eight&More).
destruct(Ydq _ _ _ _ _(YaXT _(byte_copy_block 1 0 1)eq_refl)More)as(v&One&End).
destruct(YbaX initial s u dst src size i true 8 8 eq_refl ltac:(lia)ltac:(discriminate)Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl Bound Cur DB SB Prefix Eight)as(j&J&Rest&C&DU&SU&P).
destruct(YbaX initial u v dst src size j false 1 1 eq_refl ltac:(lia)ltac:(auto)ltac:(lia)D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl J C DU SU P One)as(k&K&Last&_&_&_&Copy).
assert(k=size)by lia;subst k;rewrite(Ypb _ _ _ End);exact Copy.
Qed.
End QaBv.

Module QaBw.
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
Import Q4J QaBH Qo0 QaP QaBt QaBu QaBv Qbf QjO Qlp.
Definition Ybaa(dst src:word 64):=word_and(word_or dst src)(n2w 7)=n2w 0.
Definition Ybab:=match Yh guestFn_memcpy with Dec _ _ _(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Lemma Ybac {F} (s:state 64 F)dst src:Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
eval s Ybab=Some(ValWord(if bool_decide(Ybaa dst src)then(n2w 1:word 64)else n2w 0)).
Proof.
intros D S;let literal:=eval cbv[Ybab Yh guestFn_memcpy panLang.body]in Ybab in change Ybab with literal.
cbn[eval extra.OPT_MMAP];rewrite D,S;unfold Ybaa.
change(Some(ValWord(if bool_decide(word_and(word_or dst(word_or src(n2w 0)))(word_and(n2w 7)word_T)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(if bool_decide(word_and(word_or dst src)(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))).
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
assert(Eq:word_or src(n2w 0)=src)by(unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity).
rewrite Eq;reflexivity.
Qed.
Theorem Ybad {F} (s t:state 64 F)dst src size ret:
~Ybaa dst src ->size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "n")(n2w size) ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Q4J.copy_prefix s t dst src size.
Proof.
intros Mis Fit D S Sep DB SB Len Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero&last& [= <-] &R& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
change(evaluate(Seq(If Ybab(match Yh guestFn_memcpy with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end)panLang.Skip)YbaY,entry)=(Some(panSem.Return ret),last))in R.
assert(DE:Ya entry(strlit "dst")dst)by(apply Yat;[discriminate|exact DB]).
assert(SE:Ya entry(strlit "src")src)by(apply Yat;[discriminate|exact SB]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R;
rewrite(Ybac _ _ _ DE SE)in R.
assert(Z:bool_decide(Ybaa dst src)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite Z in R;change(evaluate(YbaY,entry)=(Some(panSem.Return ret),last))in R.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(split;[apply YaS|apply Yat;[discriminate|exact Len]]).
exact(YbaZ s entry last dst src size 0 ret Fit D S Sep(N.le_0_l _)
C DE SE(YbYH s dst src)R).
Qed.
End QaBw.

Module QaBx.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP QaBF Qac QaBB QaBG.
Import byte alignment.
Import QaBL QaG Q4J.
Lemma Ybae {F} (s t:state 64 F)de se dst src:
aligned 3 dst ->aligned 3 src ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->
(forall j,j<8 ->Yhn t(byte_offset dst j)=Yhn s(byte_offset src j)) /\
(forall a,byte_align a<>dst ->Yhn t a=Yhn s a).
Proof.
intros AD AS D S Run;destruct(memory s src)as[w]eqn:Cell.
assert(R:eval s(panLang.Load One se)=if classical_dec(pred_set.IN src(memaddrs s))then Some(ValWord w)else None).
{ cbn[eval];rewrite S;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell|];reflexivity. }
destruct(classical_dec(pred_set.IN src(memaddrs s)))as[Dom|Bad].
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D,R in Run;discriminate Run. }
destruct(YbH _ _ _ _ _ _ D R Run)as(Dest&Hit&Miss).
destruct(evaluate_invariants _ _ _ _ Run)as(DM&_&End&_).
split.
- intros j J;unfold byte_offset;rewrite(YbYU t dst w j AD ltac:(rewrite DM;exact Dest)Hit J),(YbYU s src w j AS Dom Cell J),End;reflexivity.
- intros a Away;unfold Yhn,mem_load_byte;rewrite Miss by exact Away;rewrite DM,End;reflexivity.
Qed.
End QaBx.

Module QaBy.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP QaBF Qac QaBB QaBG.
Import byte alignment.
Import QaBL QaG Q4J QaBx.
Lemma offset_add base i j:byte_offset(byte_offset base i)j=byte_offset base(i+j).
Proof. unfold byte_offset;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. Qed.
Lemma Ybaf a base i:w2n base+i+8<=dimword 64 ->
byte_align a=byte_offset base i ->exists j,j<8/\a=byte_offset base(i+j).
Proof.
intros Fit E;apply(f_equal w2n)in E;unfold byte_align in E;rewrite w2n_align,Yzq in E by lia.
change(w2n a/8*8=w2n base+i)in E.
exists(w2n a mod 8);pose proof(N.mod_lt(w2n a)8 ltac:(discriminate))as J;split;[exact J|].
apply word_eq_w2n;rewrite Yzq by lia;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));lia.
Qed.
Theorem Ybag {F} (initial s t:state 64 F)dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i+8<=size ->copy_prefix initial s dst src i ->
aligned 3(byte_offset dst i) ->aligned 3(byte_offset src i) ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->copy_prefix initial t dst src(i+8).
Proof.
intros D S Sep Room(Old&Else)AD AS DE SE Run.
destruct(Ybae _ _ _ _ _ _ AD AS DE SE Run)as(Lanes&Outside).
assert(Cell:forall a,byte_align a=byte_offset dst i ->exists j,j<8/\a=byte_offset dst(i+j))
by(intros;apply Ybaf;lia||assumption).
split.
- intros j J;destruct(N.lt_ge_cases j i)as[Before|After].
+rewrite Outside;[apply Old;exact Before|intro E;destruct(Cell _ E)as(k&K&Eq);apply(f_equal w2n)in Eq;rewrite !Yzq in Eq by lia;lia].
+assert(J':j=i+(j-i))by lia;pose proof(Lanes(j-i)ltac:(lia))as Lane;rewrite !offset_add,<-J' in Lane.
rewrite Lane;apply Else;intros k K Eq;apply(f_equal w2n)in Eq;rewrite !Yzq in Eq by lia;lia.
- intros a Away;rewrite Outside;[apply Else;intros k K;apply Away;lia|intro E;destruct(Cell _ E)as(k&K&Eq);apply(Away(i+k)ltac:(lia));exact Eq].
Qed.
End QaBy.

Module QaBz.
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
Import Q4J QaBH Qo0 QaP.
Import alignment.
Import QaBy QaBt QaAq.
Lemma Ybah base j:aligned 3 base ->j mod 8=0 ->w2n base+j<dimword 64 ->aligned 3(byte_offset base j).
Proof. intros A J Fit;apply aligned_iff in A;apply aligned_iff;change(w2n base mod 8=0)in A;
change(w2n(byte_offset base j)mod 8=0);rewrite Yzq by exact Fit;rewrite N.Div0.add_mod,A,J;reflexivity. Qed.
Fixpoint word_copy_block(remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(Store(YaXN offset)(panLang.Load One(YbaU offset)))(word_copy_block n(offset+8)step)
end.
Lemma Ybai {F} count k step(initial s t:state 64 F)dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
aligned 3 dst ->aligned 3 src ->(i+k)mod 8=0 ->i+k+8*N.of_nat count<=size ->Q4J.copy_prefix initial s dst src(i+k) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "i")(n2w i) ->
evaluate(word_copy_block count k step,s)=(None,t) ->
Q4J.copy_prefix initial t dst src(i+k+8*N.of_nat count).
Proof.
revert s k;induction count as[|count IH];intros s k D S Sep AD AS Off Bound Prefix DB SB I Run.
- cbn[word_copy_block]in Run;destruct(YcX _ _ _ _ Run)as(val&Eq& ->);change(Q4J.copy_prefix initial s dst src(i+k+0));rewrite N.add_0_r;exact Prefix.
- cbn[word_copy_block]in Run;destruct(Ya4 _ _ _ _ Run)as(u&Store&Tail).
assert(Next:Q4J.copy_prefix initial u dst src((i+k)+8)).
{ eapply(Ybag initial s u dst src size(i+k));[exact D|exact S|exact Sep|lia|exact Prefix|apply Ybah;assumption||lia|apply Ybah;assumption||lia|
exact(YaXO _ _ _ _ DB I)|exact(YbaV _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,Ya s key val ->Ya u key val).
{ intros key val Value;unfold Ya;rewrite(proj1(Ybj _ _ _ _ Store));exact Value. }
replace(i+k+8*N.of_nat(Datatypes.S count))with(i+(k+8)+8*N.of_nat count)by lia.
apply(IH u(k+8)D S Sep AD AS ltac:(lia)ltac:(lia));[replace(i+(k+8))with(i+k+8)by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End QaBz.

Module QaC0.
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
Import Q4J QaBH Qo0 QaP QaBz.
Import alignment.
Lemma Ybaj {F} (initial s t:state 64 F)dst src size i count d:
d=8*N.of_nat count ->0<d ->aligned 3 dst ->aligned 3 src ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=word_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i mod 8=0 ->i<=size ->cursor s(strlit "i")(strlit "n")i size ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
Q4J.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d true)p,s)=(None,t) ->
exists j,j mod 8=0/\j<=size/\size<j+d/\cursor t(strlit "i")(strlit "n")j size/\Ya t(strlit "dst")dst/\
Ya t(strlit "src")src/\Q4J.copy_prefix initial t dst src j.
Proof.
intros Size Pos AD AS Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i)as remaining;revert i Heqremaining s;induction remaining as[rem IH]using(well_founded_induction N.lt_wf_0).
intros i ->s Off Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite(YYF _ _ _ _ true i size Cur Bound Fit ltac:(discriminate))in Run.
destruct(N.leb_spec(i+d)size)as[Go|Stop].
2:{ injection Run as<-;exists i;split;[exact Off|auto 8 with arith]. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ya3b p(dec_clock s)Ordinary)as R;rewrite Body in R;destruct r;contradiction||discriminate Run. }
destruct Cur as(I&N);pose proof(Ybai count 0 d initial(dec_clock s)u dst src i size D S Sep AD AS ltac:(rewrite N.add_0_r;exact Off)ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix)DB SB I Body)as New;rewrite N.add_0_r,<-Size in New.
pose proof(YoX _ _ _ Step(dec_clock s)_ I)as I';rewrite Body in I';cbn[YuV]in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->Ya s key w ->Ya u key w).
{ intros k w C V;pose proof(YoX _ _ _ C(dec_clock s)_ V)as Q;rewrite Body in Q;cbn[YuV]in Q;rewrite(proj1 WORD_ADD_0)in Q;exact Q. }
exact(IH(size-(i+d))ltac:(lia) (i+d)eq_refl u ltac:(lia)Go(conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB)New Run).
Qed.
End QaC0.

Module QaC1.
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
Import Q4J QaBH Qo0 QaP QaBt QaBu QaBv Qbf QjO Qlp.
Import alignment.
Import QaBw QaC0 QaBz QnL.
Lemma Ybak dst src:Ybaa dst src ->aligned 3 dst/\aligned 3 src.
Proof.
unfold Ybaa;rewrite WORD_RIGHT_AND_OVER_OR;intro H;destruct(YaSh _ _ H)as(L&R).
assert(A:forall x:word 64,word_and x(n2w 7)=n2w 0 ->aligned 3 x).
{ intros x E;apply aligned_iff;change(w2n x mod 8=0);unfold word_and in E;
change(w2n(n2w 7:word 64))with(N.ones 3)in E;rewrite N.land_ones in E;apply(f_equal w2n)in E;rewrite w2n_n2w in E;
change((w2n x mod 8)mod dimword 64=0)in E;rewrite N.mod_small in E;[exact E|pose proof(N.mod_lt(w2n x)8 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia]. }
split;auto.
Qed.
Theorem Ybal {F} (s t:state 64 F)dst src size ret:
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "n")(n2w size) ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Q4J.copy_prefix s t dst src size.
Proof.
intros Fit D S Sep DB SB Len Run;destruct(decide(Ybaa dst src))as[Align|Mis].
2:{ exact(Ybad s t dst src size ret Mis ltac:(lia)D S Sep DB SB Len Run). }
destruct(Ybak _ _ Align)as(AD&AS).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero&last& [= <-] &R& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
set(loop:=fun n d=>While(chunk_guard(strlit "i")(strlit "n")d true)(word_copy_block n 0 d)).
change(evaluate(Seq(If Ybab(Seq(loop 4%nat 32)(loop 1%nat 8))panLang.Skip)YbaY,entry)=(Some(panSem.Return ret),last))in R.
assert(DE:Ya entry(strlit "dst")dst)by(apply Yat;[discriminate|exact DB]).
assert(SE:Ya entry(strlit "src")src)by(apply Yat;[discriminate|exact SB]).
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(split;[apply YaS|apply Yat;[discriminate|exact Len]]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R;
rewrite(Ybac _ _ _ DE SE)in R.
assert(Z:bool_decide(Ybaa dst src)=true)by(apply bool_decide_spec;exact Align);rewrite Z in R.
cbn[ValWord]in R;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in R;cbn iota in R.
destruct(evaluate(Seq(loop 4%nat 32)(loop 1%nat 8),entry))as[[res|]u]eqn:W.
- injection R as ->_;destruct(Ydq _ _ _ _ _(YaXT _(word_copy_block 4 0 32)eq_refl)W)as(m&_&Bad);exfalso;exact(YaXT _(word_copy_block 1 0 8)eq_refl _ _ _ Bad).
- destruct(Ya4 _ _ _ _ W)as(v&Big&Small).
destruct(Ybaj s entry v dst src size 0 4 32 eq_refl ltac:(lia)AD AS Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl(N.le_0_l _)C DE SE(YbYH _ _ _)Big)
as(i&I&Bound&_&Ci&Di&Si&Pi).
destruct(Ybaj s v u dst src size i 1 8 eq_refl ltac:(lia)AD AS ltac:(lia)D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl I Bound Ci Di Si Pi Small)
as(j&_&J&_&Cj&Dj&Sj&Pj).
exact(YbaZ s u last dst src size j ret ltac:(lia)D S Sep J Cj Dj Sj Pj R).
Qed.
End QaC1.

Module Qlj.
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
Import Qo0 Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec Qak QY Qgv QaC1 Q4J QjO Qlp.
Lemma Ybam {F} (s t:state 64 F)de se len dst src size:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
evaluate(copy_call de se len,s)=(None,t) ->Q4J.copy_prefix s t dst src size.
Proof.
intros C D S Len Fit DR SR Sep E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite D,S,Len in E;cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup)in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memcpy,entry))as[[r|]u]eqn:R;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Ybal entry u dst src size _ Fit DR SR Sep eq_refl eq_refl eq_refl R).
Qed.
Definition slot_address keys(idx:word 64)stride:=byte_offset keys(w2n idx*stride).
Theorem Yban {F} (s t:state 64 F)tab keys idx stride size key:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
memaddrs s(tab+n2w 32)%w ->Yj s tab 32=Word keys ->
Ya s(strlit "n")idx ->Ya s(strlit "stride")(n2w stride) ->Ya s(strlit "klen")(n2w size) ->
size+32<dimword 64 ->w2n(slot_address keys idx stride)+size<=dimword 64 ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
evaluate(Y7v,s)=(None,t) ->Q4J.copy_prefix s t(slot_address keys idx stride)key size.
Proof.
intros C T K Dom H I Str L Fit DR SR Sep Run;eapply(Ybam s t YZm(Var Local(strlit "key"))(Var Local(strlit "klen")) (slot_address keys idx stride)key size C);[|exact K|exact L|exact Fit|exact DR|exact SR|exact Sep|exact Run].
unfold YZm;cbn[eval extra.OPT_MMAP];rewrite(Ydg _ _ _ _ T Dom H),I,Str.
change(Some(ValWord(keys+(idx*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys idx stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n idx)at 1;rewrite word_mul_n2w;reflexivity.
Qed.
End Qlj.

Module QJn.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O Q5C QaBs Qlj Qlp.
Definition YuM {F} (s:state 64 F)tab nodes order root size current cap live tag stored:=
YCz s tab nodes order root(n2w size)current cap live tag/\
YJ6 s nodes live tag stored(n2w(size*8)) /\YOP s nodes live tag stored(n2w(size*8)).
End QJn.

Module QaC2.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qa37 QLY QaH Qad QT QY Qak QU QgM Qej Qbf Qaw QaG QaD QaZ Qn8.
Open Scope N_scope.
Local Opaque evaluate.

Definition Ybao:exp 64:=
Op Add[Yez 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].

Lemma Ybap {F} (s t:state 64 F)tab nodes order cap idx value ret:
YlW tab nodes order cap ->w2n idx<=cap ->
eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s/\ forall off,off<88 ->Yj t tab off=Yj s tab off.
Proof.
intros(Low&Room&End)Id Nodes Leaf V Run.
change(evaluate(Seq(Store Ybao(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s Ybao=Some(ValWord(YbO nodes idx(n2w 8)))).
{ unfold Ybao.
cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
assert(B:w2n tab+88<=w2n(YbO nodes idx(n2w 8))).
{ rewrite(Yq7 _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact Id|reflexivity]. } exact(proj2(Yac6 _ _ _ _ _ _ _ A V B Write)).
Qed.
End QaC2.

Module QaC3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa37 QLY QaH Qad QT QY Qak QU QgM Qej Qbf Qaw QaG QaD QaZ Qn8.
Open Scope N_scope.
Local Opaque evaluate.

Import QaC2 QiG QgP.
Lemma Ybaq {F} (s t:state 64 F)nodes idx value ret:
eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s/\forall p,p<>YbO nodes idx(n2w 8) ->memory t p=memory s p.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store Ybao(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s Ybao=Some(ValWord(YbO nodes idx(n2w 8)))).
{ unfold Ybao.
cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
split;[exact(proj1(evaluate_invariants _ _ _ _ Write))|exact(Yabs _ _ _ _ _ _ A V Write)].
Qed.

Theorem Ybar {F} (s t:state 64 F)tab nodes order cap idx value ret bits(live:word 64->Prop)tag:
YlW tab nodes order cap ->w2n idx<=cap -> (forall i,live i ->w2n i<=cap) ->
tag idx=bits ->YqV s nodes bits live tag ->
eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->YqV t nodes bits live tag.
Proof.
intros(Low&Room&End)Ix Bound Leaf Order Nodes Binding Value Run.
destruct(Ybaq _ _ _ _ _ _ Nodes Binding Value Run)as(Dom&Mem).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Keep:forall i off w,live i ->off<32 ->(i<>idx \/off<>8) ->
YkI s nodes i off w ->YkI t nodes i off w).
{ intros i off w Alive Small Dist[V D];unfold YkI,Yfq in*;rewrite Dom;split;[|exact D].
rewrite Mem;[exact V|]. intro Eq;apply(f_equal w2n)in Eq.
assert(O:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite(Yq7 nodes i(n2w off)cap Fit(Bound i Alive)ltac:(rewrite O;exact Small)),
(Yq7 nodes idx(n2w 8)cap Fit Ix ltac:(reflexivity)),O in Eq.
change(w2n(n2w 8:word 64))with 8 in Eq.
assert(Ei:w2n i=w2n idx)by lia. apply(f_equal(@n2w 64))in Ei;rewrite !n2w_w2n in Ei;subst idx;destruct Dist as[Ne|Ne];[contradiction|apply Ne;lia]. }
intros i Alive;destruct(Order i Alive)as(V&Width&Edges).
split.
- apply(Keep i 24(tag i)Alive);[reflexivity|right;discriminate|exact V].
- split;[exact Width|].
intros Internal;destruct(Edges Internal)as(l&h&VL&VH&Links).
exists l,h;split;[apply(Keep i 8 l Alive ltac:(reflexivity));[left;intro E;subst i;exact(Internal Leaf)|exact VL]|].
split;[apply(Keep i 16 h Alive ltac:(reflexivity));[right;discriminate|exact VH]|exact Links].
Qed.
End QaC3.

Module QmX.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Q3Z Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O Q5C QaBs Qlj Qlp QKe Qjc.
Section Transport.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(nodes relocated bits:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Hypothesis tree:YqV s nodes bits live tag.
Definition link_frame:=forall i(side:bool),live i ->tag i<>bits ->
Ykd t relocated i(if side then 16 else 8)=Ykd s nodes i(if side then 16 else 8).
Lemma Ybas i(side:bool):live i ->tag i<>bits ->live(Ykd s nodes i(if side then 16 else 8)).
Proof.
intros L N;destruct(tree i L)as(_&_&Edges);destruct(Edges N)as(l&h&Lf&Hf&LL&LH&_).
destruct side;[rewrite(link_value _ _ _ _ _(proj1 Hf))|rewrite(link_value _ _ _ _ _(proj1 Lf))];assumption.
Qed.
Lemma Ybat i j:link_frame ->below t relocated tag bits i j ->live i ->
live j/\below s nodes tag bits i j.
Proof.
intros Same Path;induction Path as[v|v side c leaf Internal Edge Rest IH];intro Live.
- split;[exact Live|apply below_self].
- rewrite(Same v side Live Internal)in Edge;subst c.
destruct(IH(Ybas v side Live Internal))as(End&Old).
split;[exact End|eapply below_child;[exact Internal|reflexivity|exact Old]].
Qed.
Theorem Ybau stored new_stored:link_frame ->
(forall leaf q,live leaf ->tag leaf=bits ->w2n q<w2n bits ->YcT t(new_stored leaf)q=YcT s(stored leaf)q) ->
YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->
YJ6 t relocated live tag new_stored bits/\YOP t relocated live tag new_stored bits.
Proof.
intros Same Keys Part Prefix;split.
- intros i side leaf Live Internal Leaf Path.
rewrite(Same i side Live Internal)in Path.
destruct(Ybat _ _ Same Path(Ybas i side Live Internal))as(Valid&Old).
destruct(tree i Live)as(_&Bound&_).
assert(Strict:w2n(tag i)<w2n bits)by(destruct(N.eq_dec(w2n(tag i))(w2n bits));[exfalso;apply Internal;apply word_eq_w2n;assumption|lia]).
rewrite(Keys leaf(tag i)Valid Leaf Strict);exact(Part i side leaf Live Internal Leaf Old).
- intros i x y Live X Y PX PY q Q.
destruct(Ybat _ _ Same PX Live)as(LX&AX);destruct(Ybat _ _ Same PY Live)as(LY&AY).
pose proof(proj1(proj2(tree i Live)))as Bound;rewrite(Keys x q LX X ltac:(lia)),(Keys y q LY Y ltac:(lia)).
exact(Prefix i x y Live X Y AX AY q Q).
Qed.
End Transport.
End QmX.

Module QaC4.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaB7 QyE.
Import alignment.
Import QkV Qlj Q4J QjO.
Theorem Ybav {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->
evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->
forall a,w2n tab+88<=w2n a ->w2n a<w2n nodes ->Yhn t a=Yhn s a.
Proof.
intros Layout BI BP T I K V Ns Count Ord Run a Low High.
pose proof(YbXk _ _ _ _ _ _ _ _ _ _ _ Layout BI BP T I K V Ns Count Ord Run)as Keep.
destruct Layout as(_&Room&Limit);pose proof(w2n_lt order)as OF.
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
assert(Stay:memory t(byte_align a)=memory s(byte_align a)).
{ apply Keep.
- intros(off&In&Eq);cbn[List.In]in In;assert(B:w2n(n2w off:word 64)<32)
by(repeat destruct In as[<-|In];try contradiction;reflexivity).
apply(f_equal w2n)in Eq;rewrite(Yq7 nodes idx _ cap ltac:(lia)BI B)in Eq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy _ _ _ Limit BP)in Eq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq tab 24 ltac:(pose proof(w2n_lt a);lia))in Eq;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Endian&_).
unfold Yhn,mem_load_byte;rewrite Stay,Domain,Endian;reflexivity.
Qed.
End QaC4.

Module QaC5.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaB7 QyE Q4J Qlj QaC4 QjO.
Theorem Ybaw {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
(forall j,j<size ->Yhn t(byte_offset(slot_address keys idx stride)j)=Yhn s(byte_offset key j)) /\
(forall a,w2n keys<=w2n a ->w2n a<w2n nodes ->(forall j,j<size ->a<>byte_offset(slot_address keys idx stride)j) ->Yhn t a=Yhn s a).
Proof.
intros Code T I K SR Sep V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Addr:w2n(slot_address keys idx stride)=w2n keys+w2n idx*stride)
by(unfold slot_address;apply Yzq;pose proof(w2n_lt nodes);lia).
assert(Key2:Ya two(strlit "key")key)by(repeat(apply Yat;[discriminate|]);exact K).
destruct(Yban two u tab keys idx stride size key Code T2 Key2(proj1 Key)(proj2 Key)I2
(YaS _ _ _)K2 Small ltac:(rewrite Addr;pose proof(w2n_lt nodes);lia)SR Sep Copy)as(Copied&Rest).
pose proof(Ybav u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes)(Slots 24 _ ltac:(lia)Count)(Slots 48 _ ltac:(lia)Ord)Stores)as Preserve.
split.
- intros j J;set(a:=byte_offset(slot_address keys idx stride)j).
assert(Where:w2n a=w2n keys+w2n idx*stride+j)by(unfold a;rewrite Yzq,Addr;pose proof(w2n_lt nodes);lia).
change(Yhn fin a=Yhn two(byte_offset key j));rewrite Preserve by lia;exact(Copied j J).
- intros a Lo Hi Outside;change(Yhn fin a=Yhn two a);rewrite Preserve by lia;exact(Rest a Outside).
Qed.
End QaC5.

Module QaC6.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaB7 QyE Q4J Qlj QaC4 QjO QaC5 Qlp.
Lemma Ybax keys idx stride j:
w2n keys+w2n idx*stride+j<dimword 64 ->
w2n(byte_offset(slot_address keys idx stride)j)=w2n keys+w2n idx*stride+j.
Proof.
intros Fit;unfold slot_address;assert(B:w2n(byte_offset keys(w2n idx*stride))=w2n keys+w2n idx*stride)by(apply Yzq;lia).
rewrite Yzq,B;lia.
Qed.
Theorem Ybay {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "key")key ->
w2n key+size<=dimword 64 ->(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yzx s tab idx size stride keys nodes order pos cap ->
size<=stride ->evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->
YcT t(slot_address keys idx stride)bit=YcT s key bit/\
forall old,old<>idx ->w2n keys+w2n old*stride+size<=w2n nodes ->
YcT t(slot_address keys old stride)bit=YcT s(slot_address keys old stride)bit.
Proof.
intros Code T I K SR Sep V Layout Width Run bit Small.
destruct(Ybaw _ _ _ _ _ _ _ _ _ _ _ _ _ _ Code T I K SR Sep V Layout Run)as(Copy&Other).
destruct Layout as(_&_&_&Header&Room&_);pose proof(w2n_lt nodes)as End.
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.div_lt_upper_bound;lia).
unfold YcT;fold j;change(slot_address keys idx stride+n2w j)%w with(byte_offset(slot_address keys idx stride)j);rewrite(Copy j J);split;[reflexivity|].
intros old Diff OldRoom;set(a:=byte_offset(slot_address keys old stride)j).
change(Yhn t(slot_address keys old stride+n2w j)%w)with(Yhn t a);change(Yhn s(slot_address keys old stride+n2w j)%w)with(Yhn s a).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply Ybax;lia).
rewrite Other;try lia;[reflexivity|].
intros k Bound Eq;apply(f_equal w2n)in Eq;rewrite A,Ybax in Eq by lia.
assert(Ne:w2n old<>w2n idx)by(intro E;apply Diff;apply word_eq_w2n;exact E).
destruct(N.lt_ge_cases(w2n old)(w2n idx));nia.
Qed.
End QaC6.

Module QaC7.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm QLY Qjx QaC3 QaC2 Qa37 Qn8.
Lemma Ybaz {F} (s t:state 64 F)tab nodes order root bytes count cap live tag idx value ret:
YCz s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
YCz t tab nodes order root bytes count cap live tag.
Proof.
intros(R&Cap&Len&Count&Ns&Ord&Root& (Tree&Live&B&Parents) &Order)Li Tag T I V Run.
pose proof(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof(Ybar s t tab nodes order cap idx value ret _ live tag R(B _ Li)B Tag Tree Read I V Run)as NewTree.
destruct(Ybaq _ _ _ _ _ _ Read I V Run)as(Dom&Mem).
destruct(Ybap s t tab nodes order cap idx value ret R(B _ Li)Read I V Run)as(_&Header).
assert(Slot:forall off w,off<88 ->Yan s tab off w ->Yan t tab off w)
by(intros off w Small[D Old];split;[rewrite Dom;exact D|rewrite Header by exact Small;exact Old]).
pose proof R as(Lo&NR&OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(A:w2n(YbO nodes idx(n2w 8))=w2n nodes+w2n idx*32+8)
by(exact(Yq7 nodes idx(n2w 8)cap Fit(B _ Li)ltac:(reflexivity))).
assert(Field:forall i off,live i ->off<32 ->off<>8 ->Ykd t nodes i off=Ykd s nodes i off).
{ intros i off Valid Small Different;unfold Ykd;rewrite Mem;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq.
assert(O:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite A,(Yq7 nodes i(n2w off)cap Fit(B _ Valid)ltac:(rewrite O;exact Small)),O in Eq;lia. }
split;[exact R|split;[exact Cap|]];do 5(split;[apply Slot;[reflexivity|assumption]|]).
split.
- split;[exact NewTree|split;[exact Live|split;[exact B|]]].
intros i Valid Leaf;destruct(Parents i Valid Leaf)as(Position&Parent).
rewrite(Field i 16 Valid ltac:(reflexivity)ltac:(discriminate)),(Field i 0 Valid ltac:(reflexivity)ltac:(discriminate)).
split;[exact Position|];intro Diff;destruct(Parent Diff)as(VParent&Internal&G).
cbv zeta;rewrite(Field _ 0 VParent ltac:(reflexivity)ltac:(discriminate));auto.
- intros j Below;destruct(Order j Below)as(i&Entry&Valid);exists i;split;[|exact Valid].
rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
rewrite(YMy order j cap OR ltac:(lia)),A in Eq;pose proof(B _ Li);lia.
Qed.
End QaC7.

Module QaC8.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm QLY Qjx QaC3 QaC2 Qa37 Qn8.
Import alignment.
Import QmX QJn QaBs Q5C Qlp QaBC Qlj Q4J QaC6 QaC7 QIX.
Theorem Ybb0 {F} (s t:state 64 F)tab keys nodes order root size stride count cap live tag idx value ret:
let stored:=fun i=>slot_address keys i stride in
YuM s tab nodes order root size count cap live tag stored ->
w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->
live idx ->tag idx=n2w(size*8) ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order root size count cap live tag stored.
Proof.
intros stored(Index&Part&Prefix)Low Room Size Live Leaf T I V Run.
assert(Cast:(n2w size*n2w 8)%w=(n2w(size*8):word 64))by apply word_mul_n2w.
split;[apply(Ybaz s t tab nodes order root(n2w size)count cap live tag idx value ret Index Live);[rewrite Cast;exact Leaf|exact T|exact I|exact V|exact Run]|].
destruct Index as(Ranges&Cap&Len&Count&Ns&Ord&Root& (Tree&Valid&Bounds&Parents) &Order).
rewrite Cast in Tree;pose proof(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ybaq _ _ _ _ _ _ Read I V Run)as(_&Mem).
apply(Ybau s t nodes nodes(n2w(size*8))live tag Tree stored stored);[| |exact Part|exact Prefix].
- intros i side Li Ne;unfold Ykd;rewrite Mem;[reflexivity|intro Eq].
destruct(YbXg nodes order cap i idx(if side then 16 else 8)8(proj1(proj2 Ranges))
(Bounds _ Li)(Bounds _ Live)ltac:(destruct side;reflexivity)eq_refl Eq)as(ID&_);subst i;contradiction.
- intros leaf q Lf End Q;set(j:=w2n q/8);assert(J:j<size).
{ unfold j;apply N.Div0.div_lt_upper_bound;assert(B:w2n(n2w(size*8):word 64)<=size*8)by(rewrite w2n_n2w;apply N.Div0.mod_le);lia. }
unfold YcT;fold j;f_equal;apply(YbY3 _ _ _ _ _ Run);apply Mem.
refine(proj2(YbY2 tab nodes order cap(byte_offset(stored leaf)j)Ranges _ _)idx 8(Bounds _ Live)ltac:(lia)).
all:assert(Prod:w2n leaf*stride<=cap*stride)by(apply N.mul_le_mono_r;exact(Bounds _ Lf));
unfold stored;rewrite Ybax by(pose proof(w2n_lt nodes);nia);nia.
Qed.
End QaC8.

Module QaC9.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaBS QaBL QaBG QaBQ.
Lemma Ybb1 {F} (s t:state 64 F)tail a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s Yoe=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->size*8<dimword 64 ->Y60 s a b size ->
evaluate(Yab7 tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8/\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin.
Proof.
intros M B A Len Fit D Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite B,A,Len in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations)in Look;
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct D as(j&x&y&Small&X&Y&Diff).
destruct(YbYE entry z b a j size y x val(proj1 M)eq_refl eq_refl eq_refl Small Fit Y X ltac:(congruence)Call)as(d& -> &Width).
pose proof(@YB9 F _(fun w=>w) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_htab_first_diff)eq_refl entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s))by(apply YaXv;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite<-Eq;auto.
Qed.
End QaC9.

Module QaCA.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP QaBQ QaBR QaBG.
Definition Ybb2:list(bool*N):=[(false,0);(false,8);(false,16);(false,24)].
Lemma Ybb3 {F} (s:state 64 F):Ya s(strlit "n")(n2w 32) ->
evaluate(YbYm,s)=evaluate(fixed_comparisons Ybb2,s).
Proof.
intro N;unfold YbYm;rewrite account_comparison_shape;rewrite YbYk by(rewrite YUB;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(YbYl _ _ _ N);reflexivity]).
change cmp32 with(If(size_guard 32)(fixed_comparisons Ybb2)panLang.Skip).
apply YbYj;[apply if_one;rewrite(YbYl _ _ _ N);reflexivity|apply YbYh].
Qed.
Theorem Ybb4 {F} (s t:state 64 F)a b:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w 32) ->
evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
Y60 s a b 32.
Proof.
intros M A B Len Run;rewrite<-YaZf in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero&fin& [= <-] &Body&_).
set(st:=set_var ci(ValWord(n2w 0))s)in*.
assert(AS:Ya st(strlit "a")a)by(apply Yat;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yat;[discriminate|exact B]).
assert(LS:Ya st cn(n2w 32))by(apply Yat;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YQa)YbYm panLang.Skip)(scan_suffix ci cn YQa),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YbYt s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YQa))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- rewrite(Ybb3 st LS)in Body;destruct(evaluate(fixed_comparisons Ybb2,st))as[[rr|]u]eqn:E;
[injection Body as ->_|contradiction(YbYh _ _ _ E)].
apply(YbYe Ybb2 st u a b 32);[intros single off In;cbn[Ybb2 List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;vm_compute;discriminate||reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body;
apply(YbYv st fin a b 0 32 M AS BS(N.le_0_l _)eq_refl(conj(YaS _ _ _)LS)Body).
Qed.
End QaCA.

Module QaCB.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP QaBQ QaBR QaBG.
Fixpoint streaming_word_checks(offs:list N) (d:N):prog 64:=
match offs with[]=>Assign Local ci(QU.increment ci(n2w d))
|off::tl=>Seq(YbYZ(panLang.Load One(YbYp(strlit "a")off))
(panLang.Load One(YbYp(strlit "b")off)))(streaming_word_checks tl d)end.
Example word_loop_shape:word_block YQa=streaming_word_checks[0]8.
Proof. reflexivity. Qed.
Example wide_loop_shape:wide_block YQa=streaming_word_checks[0;8;16;24]32.
Proof. reflexivity. Qed.
Lemma Ybb5 {F} offs(s t:state 64 F)a b d i size:
(forall off,List.In off offs ->off+8<=d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s ci(n2w i) ->
evaluate(streaming_word_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
induction offs as[|off tl IH];intros Fit Room Dom A B I Run.
- cbn[streaming_word_checks]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(is_valid_value _ _ _ _)in Run|];discriminate Run.
- destruct(YbYa _ _ _ _ _ Run)as[(x&y&X&Y&Ne)|Next].
+assert(O:off+8<=d)by(apply Fit;left;reflexivity).
exact(YbYY s a b size(i+off)false _ _ x y Dom ltac:(change(i+off+8<=size);lia)
(YbYq _ _ _ _ _ A I)(YbYq _ _ _ _ _ B I)X Y Ne).
+apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
Lemma Ybb6 {F} (body:prog 64)offs d full(s t:state 64 F)a b i size:
body=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->Ylx(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s)as fuel;revert s Heqfuel i.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
rewrite(YYF _ _ _ _ _ _ _ Cur Le Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Room|];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as(I&Len);pose proof(YoX _ _ _ Inc(dec_clock s)_ I)as Next.
pose proof(YoX _ _ _ Keep(dec_clock s)_ Len)as Same.
destruct(evaluate(body,dec_clock s))as[[rr|]u]eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(Ybb5 _(dec_clock s)_ _ _ _ _ _ Fits Room(proj2 Map)A B I Step).
- pose proof(@YB9 F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)body RO(dec_clock s)u _(proj1 Map)Step)as Frame.
apply(YbYt s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0)in Same.
eapply(IH(clock u)ltac:(lia)u eq_refl(i+d) (YQ _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+unfold Ya;rewrite(Ybk _ _ FA _ _ _ Step Logic.I);exact A.
+unfold Ya;rewrite(Ybk _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End QaCB.

Module QaCC.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP QaBQ QaBR QaBG QaCB.
Definition Ybb7:=Seq(chunk ci cn 32(wide_block YQa))(chunk ci cn 8(word_block YQa)).
Lemma Ybb8 {F}(s:state 64 F)size:
Ya s cn(n2w size) ->n2w size<>(n2w 20:word 64) ->n2w size<>(n2w 32:word 64) ->n2w size<>(n2w 52:word 64) ->
evaluate(YbYm,s)=evaluate(Ybb7,s).
Proof.
intros N A B C;unfold YbYm;rewrite account_comparison_shape,storage_comparison_shape.
change cmp32 with(If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
repeat(rewrite YbYk by(rewrite YUB;[rewrite(evaluate_eqn panLang.Skip);reflexivity|
rewrite(YbYl _ _ _ N);destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]])).
reflexivity.
Qed.
Lemma Ybb9 {F}(s u:state 64 F)block offs d i size a b r:
block=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
YaZg d block ->framed(strlit "a")block=true ->framed(strlit "b")block=true ->Ylx(fun _=>false)block=true ->
0<d ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=size ->cursor s ci cn i size ->
evaluate(chunk ci cn d block,s)=(r,u) ->
(r=Some(panSem.Return(ValWord(n2w 0))) ->Y60 s a b size) /\
(r=None ->mapped u/\Yl u=Yl s/\Ya u(strlit "a")a/\Ya u(strlit "b")b/\cursor u ci cn(YAE i size d)size).
Proof.
intros Shape Off Chunk Fa Fb Ro D Fit M A B Le Cur Run;split.
- intros ->;exact(Ybb6 block offs d true s u a b i size Shape Off(proj1 Chunk)(proj1(proj2 Chunk))
Fa Fb Ro ltac:(discriminate)Fit M A B Le Cur Run).
- intros ->;pose proof(YaZh i size d true block Le D Fit ltac:(discriminate)Chunk s Cur)as Post.
unfold chunk in Run;rewrite Run in Post. split;[exact(YQ _ _ _ _ Run M)|split].
+exact(@YB9 F _(fun y=>y)(fun _=>false)ltac:(intros f Bad;discriminate Bad) (While(chunk_guard ci cn d true)block)Ro s u _(proj1 M)Run).
+split;[unfold Ya;rewrite(Ybk(strlit "a")(While(chunk_guard ci cn d true)block)Fa _ _ _ Run Logic.I);exact A|].
split;[unfold Ya;rewrite(Ybk(strlit "b")(While(chunk_guard ci cn d true)block)Fb _ _ _ Run Logic.I);exact B|exact(proj2 Post eq_refl)].
Qed.
End QaCC.

Module QaCD.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP QaBQ QaBR QaBG QaCB QaCC QaBS QaCA.
Theorem YbbA {F}(s t:state 64 F)a b size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->cursor s ci cn 0 size ->size+32<dimword 64 ->
evaluate(Seq Ybb7(scan_suffix ci cn YQa),s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
intros M A B Cur Fit Run;destruct YaZj as(Wide&Word&_).
set(wide:=chunk ci cn 32(wide_block YQa));set(wordloop:=chunk ci cn 8(word_block YQa)).
change(evaluate(Seq(Seq wide wordloop)(scan_suffix ci cn YQa),s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Seq wide wordloop))in Run;
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(wide,s))as[[r|]u]eqn:WideRun.
- injection Run as -> <-.
apply(proj1(Ybb9 s u _[0;8;16;24]32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn[List.In]in Cases;intuition subst;lia)Wide eq_refl eq_refl eq_refl ltac:(lia)Fit M A B(N.le_0_l _)Cur WideRun));reflexivity.
- destruct(proj2(Ybb9 s u _[0;8;16;24]32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn[List.In]in Cases;intuition subst;lia)Wide eq_refl eq_refl eq_refl ltac:(lia)Fit M A B(N.le_0_l _)Cur WideRun)eq_refl)
as(Mu&Frame&Au&Bu&Cu);apply(YbYt s u _ _ _ Frame).
set(i:=YAE 0 size 32)in*;assert(Le:i<=size)by(apply Ya0X;lia).
destruct(evaluate(wordloop,u))as[[r|]z]eqn:WordRun.
+injection Run as -> <-;apply(proj1(Ybb9 u z _[0]8 i size a b _ word_loop_shape
ltac:(intros off[<-|Bad];[lia|contradiction])Word eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Mu Au Bu Le Cu WordRun));reflexivity.
+destruct(proj2(Ybb9 u z _[0]8 i size a b _ word_loop_shape
ltac:(intros off[<-|Bad];[lia|contradiction])Word eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Mu Au Bu Le Cu WordRun)eq_refl)as(Mz&Fz&Az&Bz&Cz).
apply(YbYt u z _ _ _ Fz);exact(YbYv z t a b(YAE i size 8)size Mz Az Bz(Ya0X _ _ _ Le)ltac:(lia)Cz Run).
Qed.
Theorem YbbB {F}(s t:state 64 F)a b size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w size) ->size+32<dimword 64 ->
evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
intros M A B Len Fit Run.
destruct(N.eq_dec size 20)as[->|A20];[exact(YbYw s t a b 20 M A B Len(or_introl eq_refl)Run)|].
destruct(N.eq_dec size 52)as[->|A52];[exact(YbYw s t a b 52 M A B Len(or_intror eq_refl)Run)|].
destruct(N.eq_dec size 32)as[->|A32];[exact(Ybb4 s t a b M A B Len Run)|].
assert(No:forall k,k=20 \/k=32 \/k=52 ->n2w size<>(n2w k:word 64)).
{ intros k Keys E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;intuition subst;lia);intuition subst;lia. }
rewrite<-YaZf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(z&fin& [= <-] &Body&_).
set(st:=set_var ci(ValWord(n2w 0))s)in*.
assert(AS:Ya st(strlit "a")a)by(apply Yat;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yat;[discriminate|exact B]).
assert(LS:Ya st cn(n2w size))by(apply Yat;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YQa)YbYm panLang.Skip)(scan_suffix ci cn YQa),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YbYt s st _ _ _ eq_refl);rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YQa))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- apply(YbbA st fin a b size M AS BS(conj(YaS _ _ _)LS)Fit).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(Ybb8 st size LS(No 20 ltac:(auto)) (No 32 ltac:(auto)) (No 52 ltac:(auto)))in Body;exact Body.
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
exact(YbYv st fin a b 0 size M AS BS(N.le_0_l _)ltac:(lia) (conj(YaS _ _ _)LS)Body).
Qed.
End QaCD.

Module QaCE.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaC3 QaC2 QLY Qjx QaC7 QaC9 QaBS QaBQ QaBL QaBr Qlp QaCA QaCD.
Definition YbbC size:=size+32<dimword 64/\size*8<dimword 64.
Theorem YbbD {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s Yoe=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->YbbC size ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0/\ evaluate(YPT,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin side,w2n d<size*8/\YcT s b d=Some side/\YcT s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->YcT s b q=YcT s a q) /\evaluate(YEM Yjy,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M B A Len[ByteFit BitFit]E;rewrite YacU in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite A,B,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Y0J entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s))by(apply YaXv;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s))in*.
unfold YacT in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body YacS eval]in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val)by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as[[w]| | ];try discriminate Tail.
cbn[ValWord word_cmp]in Tail;destruct(bool_decide(w=n2w 0))eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(YacR,pre)=(Some(panSem.Return ret),u))in Tail.
assert(Key:eval pre Yoe=Some(ValWord a))by(unfold pre,Yoe in*;cbn[eval extra.OPT_MMAP set_clock set_var set_locals locals]in*;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:Ya pre(strlit "key")b)by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply Yat;[discriminate|exact B]).
assert(Lp:Ya pre(strlit "klen")(n2w size))by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply Yat;[discriminate|exact Len]).
assert(D:Y60 entry a b size)by(exact(YbbB entry z a b size M eq_refl eq_refl eq_refl ByteFit Call)).
destruct(YbaT pre u(YEM Yjy)a b size ret M Bp Key Lp
BitFit(YbYt pre entry _ _ _ eq_refl D)Tail)as(d&g&fin&Small&_& (side&Side&Opp) &Prefix&Run&Fr).
right;exists(clock cont),g,d,fin,side;split;[exact Small|split;[exact Side|split;[exact Opp|split;[intros q Q;symmetry;exact(Prefix q Q)|auto]]]].
- cbn[negb]in Tail;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
destruct(evaluate(YPT,pre))as[[rr|]fin]eqn:Up;[injection Tail as -> <-|contradiction(YacV _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|auto].
Qed.
End QaCE.

Module Qdz.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaC3 QaC2 QLY Qjx QaC7 QaC9 QaBS QaBQ QaBL QaBr Qlp QaCA QaCE.
Definition Yky size:= (size=20 \/(size=52 \/size=28 \/size=60)) \/size=32.
Lemma YbbE size:Yky size ->YbbC size.
Proof. intros[[->|[->|[->| ->]]]| ->];split;reflexivity. Qed.
Lemma YbbF size:size=20 \/size=52 ->Yky size.
Proof. unfold Yky;tauto. Qed.
Theorem YbbG {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s Yoe=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->Yky size ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0/\ evaluate(YPT,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin side,w2n d<size*8/\YcT s b d=Some side/\YcT s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->YcT s b q=YcT s a q) /\evaluate(YEM Yjy,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M Key Address Len Width;apply(YbbD s t a b size ret M Key Address Len(YbbE _ Width)).
Qed.
End Qdz.

Module QaCF.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaC3 QaC2 QLY Qjx QaC7 QaC9 QaBS QaBQ QaBL QaBr Qlp Qdz.
Theorem YbbH {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s Yoe=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0/\ evaluate(YPT,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin side,w2n d<size*8/\YcT s b d=Some side/\YcT s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->YcT s b q=YcT s a q) /\evaluate(YEM Yjy,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M K A L Width Run;exact(YbbG s t a b size ret M K A L(YbbF _ Width)Run).
Qed.
End QaCF.

Module QaCG.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaC3 QaC2 QLY Qjx QaC7 QaC9 QaBS QaBQ QaBL.
Theorem YbbI {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s Yoe=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0/\ evaluate(YPT,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin,w2n d<size*8/\evaluate(YEM Yjy,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M B A Len Width E;rewrite YacU in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite A,B,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Y0J entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s))by(apply YaXv;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s))in*.
unfold YacT in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body YacS eval]in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val)by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as[[w]| | ];try discriminate Tail.
cbn[ValWord word_cmp]in Tail;destruct(bool_decide(w=n2w 0))eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(YacR,pre)=(Some(panSem.Return ret),u))in Tail.
assert(Key:eval pre Yoe=Some(ValWord a))by(unfold pre,Yoe in*;cbn[eval extra.OPT_MMAP set_clock set_var set_locals locals]in*;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:Ya pre(strlit "key")b)by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply Yat;[discriminate|exact B]).
assert(Lp:Ya pre(strlit "klen")(n2w size))by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply Yat;[discriminate|exact Len]).
pose proof(YbYw entry z a b size M eq_refl eq_refl eq_refl Width Call)as D.
destruct(Ybb1 pre u(YEM Yjy)a b size ret M Bp Key Lp
ltac:(destruct Width as[->| ->];reflexivity) (YbYt pre entry _ _ _ eq_refl D)Tail)as(d&g&fin&Small&Run&Fr).
right;exists(clock cont),g,d,fin;auto.
- cbn[negb]in Tail;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
destruct(evaluate(YPT,pre))as[[rr|]fin]eqn:Up;[injection Tail as -> <-|contradiction(YacV _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|auto].
Qed.
End QaCG.

Module QaCH.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac.

Import QQM QLY QgP Qjx Qjc Qsp.
Theorem YbbJ {F} (s:state 64 F)tab keys nodes order size stride cap:
1<=cap ->YbWe s tab keys nodes order(n2w 0) (n2w 1)size stride cap ->
YCz s tab nodes order(n2w 1) (n2w size) (n2w 1)cap(fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Ix((R&_&_&_&_&Len&_&_&Ns&Count&Ord) &_&Root&Tree&Entry&Back).
split;[exact R|split;[exact Ix|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
- split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;exact Ix|]]].
intros i ->_;split;[unfold Ykd,Yfq in*;rewrite Back;apply N.le_0_l|contradiction].
- intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia.
replace j with(n2w 0:word 64)by(rewrite<-(n2w_w2n j),E;reflexivity).
exists(n2w 1);auto.
Qed.
End QaCH.

Module QaCI.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0 QaBV Q8z QaBm Qjc Qlp QaBn Q5C QKe.
Lemma YbbK {F} (s:state 64 F)nodes tag bits i j:
tag i=bits ->below s nodes tag bits i j ->i=j.
Proof. intros End Path;inversion Path;subst;congruence. Qed.
Theorem YbbL {F} (s:state 64 F)nodes bits root stored:
YJ6 s nodes(fun i=>i=root)(fun _=>bits)stored bits.
Proof. intros i side leaf _ Internal;contradiction. Qed.
End QaCI.

Module QaCJ.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QN0 QaBV Q8z QaBm Qjc Qlp QaBn Q5C QKe QaCI QaBs.
Theorem YbbM {F} (s:state 64 F)nodes bits root stored:
YOP s nodes(fun i=>i=root)(fun _=>bits)stored bits.
Proof.
intros i x y _ _ _ X Y q _;pose proof(YbbK _ _ _ _ _ _ eq_refl X);
pose proof(YbbK _ _ _ _ _ _ eq_refl Y);congruence.
Qed.
End QaCJ.

Module QaCK.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac QaCG QaC7 QaCH QLY QIH QJn QaCF Q2O QaCI QaCJ Q5C QaBs Qlj Qlp.


Lemma YbbN {F} (s t:state 64 F)tab nodes order root size count cap live tag stored:
Yl t=Yl s ->YuM s tab nodes order root size count cap live tag stored ->
YuM t tab nodes order root size count cap live tag stored.
Proof.
intros Frame H;change(YuM(Yl t)tab nodes order root size count cap live tag stored);rewrite Frame;exact H.
Qed.
End QaCK.

Module QaCL.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QaAv Qlp QaBl QQM Qjc Q8z QgM QYL QcN Qay QaZ QaH.
Theorem YbbO {F} (s t:state 64 F)tab bytes nodes root live tag key ret:
Ya s(strlit "key")key ->
Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->
Yan s tab 56 root ->YqV s nodes(bytes*n2w 8)%w live tag ->live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i/\ live i/\ lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=(bytes*n2w 8)%w)root i.
Proof.
intros Key T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydg s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(Yez 40)=Some ptr)in Read;rewrite(Ydg one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(Yez 56)=Some i)in Read;rewrite(Ydg two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydq YAh(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y8D(strlit "t")YAh eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YbaG entry u nodes(bytes*n2w 8)%w live tag key root(YtN s nodes key tag)O
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Live ltac:(repeat(apply Yat;[discriminate|]);exact Key)eq_refl Loop)as(leaf&L&Valid&Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QaCL.

Module QaCM.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Q3Z Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O Q5C QaBs Qlj Qlp QKe Qjc QmX.
Definition YCb {F} (s:state 64 F)nodes bits live tag stored n witness d(side:bool):=
below s nodes tag bits n witness/\tag witness=bits/\
YJ6 s nodes live tag stored bits/\YOP s nodes live tag stored bits/\
forall x,tag x=bits ->below s nodes tag bits n x ->YcT s(stored x)d=Some(negb side).
Definition YSs {F} (s:state 64 F)nodes bits live tag stored n witness d nl key side:=
YCb s nodes bits live tag stored n witness d side/\YcT s key d=Some side/\
YcT s(stored nl)d=Some side/\forall q,w2n q<w2n d ->YcT s(stored nl)q=YcT s(stored witness)q.
Theorem YbbP {F G} (s:state 64 F)(t:state 64 G)nodes relocated bits live tag stored copied n witness d side:
YqV s nodes bits live tag ->YqV t relocated bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t nodes relocated bits live tag ->
(forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcT t(copied i)q=YcT s(stored i)q) ->
YCb s nodes bits live tag stored n witness d side ->
YCb t relocated bits live tag copied n witness d side.
Proof.
intros Old New Sub Small Links Keys(Path&Leaf&Part&Prefix&Opp).
assert(Back:link_frame t s relocated nodes bits live tag)by(intros i b V I;symmetry;exact(Links i b V I)).
destruct(Ybat t s relocated nodes bits live tag New n witness Back Path Sub)as(_&Located).
destruct(Ybau s t nodes relocated bits live tag Old stored copied Links Keys Part Prefix)as(P&C).
split;[exact Located|split;[exact Leaf|split;[exact P|split;[exact C|]]]].
intros x X Desc;destruct(Ybat s t nodes relocated bits live tag Old n x Links Desc Sub)as(Valid&Before).
rewrite(Keys x d Valid X Small);exact(Opp x X Before).
Qed.
End QaCM.

Module QaCN.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qec QiG QgP QaH QO0.
Lemma YbbQ {F} (s t:state 64 F)tab nodes free successor ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "f")free ->
Yan s tab 40 nodes ->YkI s nodes free 0 successor ->
evaluate(YabV,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ Yj t tab 72=panSem.Word successor.
Proof.
intros C T Fv[D N] [Link Valid]E;split;[exact(globals_check_sound _ YAF YabV eq_refl s t _ C E)|].
destruct(returned_decl _ _ _ _ _ _ _ E)as(ns&u&ReadNodes&Run& ->).
change(eval s(Yez 40)=Some ns)in ReadNodes;rewrite(Ydg _ _ _ _ T D N)in ReadNodes;injection ReadNodes as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Writes& ->).
change(eval one(panLang.Load One(YHf(strlit "f") (n2w 0)))=Some v)in Read.
rewrite(YaYY one nodes free 0(strlit "f")successor(YaS _ _ _)ltac:(apply Yat;[discriminate|exact Fv])Link Valid)in Read;injection Read as<-.
set(two:=set_var(strlit "nf") (ValWord successor)one)in*.
assert(T2:Ya two(strlit "t")tab)by(repeat(apply Yat;[discriminate|]);exact T).
destruct(YcO _ _ _ _ _ _ Writes)as(z&Put&End).
destruct(YbH two z _(Var Local(strlit "nf"))_ successor(Ybd two _ tab(n2w 72)T2) (YaS _ _ _)Put)as(_&Slot&_).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-;exact Slot|discriminate End].
Qed.
Lemma YbbR {F} (s t:state 64 F)tab nodes free successor ret:
code s=Yi ->Yan s tab 40 nodes ->YkI s nodes free 0 successor ->
Ya s(strlit "t")tab ->memaddrs s(tab+n2w 72)%w ->Yj s tab 72=panSem.Word free ->
free<>n2w 0 ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\ Yj t tab 72=panSem.Word successor.
Proof.
intros C Ns Link T Dom Cell Nonzero Run;rewrite YabY in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&last&Read&Body& ->).
rewrite(Ydg _ _ _ _ T Dom Cell)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(Fv:Ya one(strlit "f")free)by apply YaS.
assert(G:eval one YHK=Some(ValWord(n2w 1))).
{ cbn[YHK eval];rewrite Fv;cbn[ValWord word_cmp].
destruct(bool_decide(free=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
destruct(evaluate(YabV,one))as[[r|]endst]eqn:E;[injection Body as -> <-|exact(False_ind _(Yaba _ _ E))].
exact(YbbQ one endst tab nodes free successor ret C ltac:(apply Yat;[discriminate|exact T])Fv Ns Link E).
Qed.
End QaCN.

Module QaCO.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy QgP QaCN QO0 Q5B.
Theorem YbbS {F} (s t:state 64 F)tab nodes idx bit ret:
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->Yan s tab 40 nodes ->
evaluate(Y22,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\ (forall k,List.In k[0;8;16;24] ->memaddrs s(YbO nodes idx(n2w k))) /\
forall a,memory t a=initialized_word YbVy nodes idx bit a(memory s a).
Proof.
intros T I Bit[D Ns]Tail;destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->).
change(eval s(Yez 40)=Some v)in Get;rewrite(Ydg _ _ _ _ T D Ns)in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Dom:forall k,List.In k[0;8;16;24] ->memaddrs s(YbO nodes idx(n2w k))).
{ intros k In;exact(YbZC YbVy stores last nodes idx bit ret ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact Bit])Init k In). }
destruct(YbW6 YbVy stores last nodes idx bit ret ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact Bit])Init)as(-> &Mem);auto.
Qed.
End QaCO.

Module QaCP.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy QaAp QIX QkV QxG QaCO QyE.
Theorem YbbT {F} (s t:state 64 F)tab nodes order next cap bit ret:
YlW tab nodes order cap ->w2n next<=cap ->
Ya s(strlit "n")next ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yan s tab 40 nodes ->
evaluate(Y22,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\Yfq t nodes next 24 bit/\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Yfl order j)=memory s(Yfl order j)).
Proof.
intros Layout Next I T Bit Ns Run;pose proof Layout as(Lo&NR&OR).
destruct(YbbS s t tab nodes next bit ret T I Bit Ns Run)as(Id&Dom&Mem).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~YUF nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YTb by exact Out;reflexivity. }
split;[exact Id|split;[unfold Yfq;rewrite Mem,YbW8 by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+intro Eq;apply(proj1(Ydn tab off 64 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+intros(k&In&Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yy7 tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+intros i off Ix Diff O;apply Keep.
*intro Eq;apply(Yy7 tab nodes cap i(n2w off)64 Sep Ix ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
*intros(k&In&Eq);apply Diff;apply(proj1(YbXg nodes order cap i next off k NR Ix Next O ltac:(cbn[List.In]in In;lia)Eq)).
+intros j J;apply Keep.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64))with 64 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
*intros(k&In&Eq);apply(proj1(YbXE tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End QaCP.

Module QaCQ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7 QNA Q5N QaCO QaCP.
Definition YbbU {F} (s:state 64 F)tab keys nodes ord root size stride pos ni nl n p d cap live tag:=
Yzx s tab ni size stride keys nodes ord(pos+n2w 1)%w cap/\
YIR s tab nodes ord root(n2w size)pos nl cap live tag/\
insertion_parent live tag(Yk7 s nodes)root d p n/\ YkI s nodes ni 24 d/\
memaddrs s(YbO nodes ni(n2w 8)) /\memaddrs s(YbO nodes ni(n2w 16)).
Theorem YbbV {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag ret:
Yzx s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
YIR s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(Yk7 s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->
Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Y22,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni/\YbbU t tab keys nodes order root size stride pos ni nl n p d cap live tag.
Proof.
intros Layout(Root&Tree&TL&Back&Entries)Par Fresh Dist BL Id T Bit Run.
pose proof Layout as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
destruct(YbbS s t tab nodes ni d ret T Id Bit Ns Run)as(_&D&_).
destruct(YbbT s t tab nodes order ni cap d ret Ranges BI Id T Bit Ns Run)as(V&Internal&Header&Other&Order).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[exact V|split;[exact(YacE s t _ _ _ _ _ _ _ _ _ Dom Header Layout)|]].
pose proof Tree as(_&_&B&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off L Small;apply Other;[exact(B i L)|intro Eq;apply Fresh;rewrite<-Eq;exact L|exact Small]. }
split.
- split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|rewrite Header by lia;exact Cell]|split].
+apply(YZX s t nodes nodes root _ cap live tag Tree);intros i off L Small;split;[exact(Field i off L Small)|rewrite Dom;auto].
+split;[destruct TL as(Val&M);split;[unfold Yfq;rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact M]|].
split;[unfold Yfq;rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;destruct(Entries j J)as(i&E&Valid);exists i;split;[rewrite(Order j ltac:(lia));exact E|exact Valid].
- split.
+destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge.
+split;[split;[exact Internal|rewrite Dom;apply D;cbn;auto]|split;rewrite Dom;apply D;cbn;auto].
Qed.
End QaCQ.

Module QaCR.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE.
Import alignment.
Import QaC6 Q23 Q4J Qlj QjO Qlp.
Theorem YbbW {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->YcT t(slot_address keys next stride)bit=YcT s key bit/\
forall old,old<>next ->w2n old<=cap ->YcT t(slot_address keys old stride)bit=YcT s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yat;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->Yhn pre a=Yhn s a).
{ intros a Safe;change(Yhn z a=Yhn entry a);unfold Yhn,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom&_&End&_);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(Ybay pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(YaS _ _ _)Kp SR Sep Vp(YXG _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Width Tail bit B)as(New&Prior).
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(YcT fin(slot_address keys next stride)bit=YcT s key bit);rewrite New;unfold YcT;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes)by nia.
change(YcT fin(slot_address keys old stride)bit=YcT s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold YcT;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply Ybax;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 64)%w)in Eq;rewrite(Yq tab 64 ltac:(pose proof(w2n_lt keys);lia))in Eq;lia.
Qed.
End QaCR.

Module QaCS.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qlp QjO QuW Qbf QaBk QaBW QxG Q0E.
Definition YbbX:=site[right_seq;right_seq;right_seq;left_seq]YZS.
Definition YbbY:=match YbbX with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Lemma YbbZ {F} (s:state 64 F)key d:Ya s(strlit "key")key ->Ya s(strlit "d")d ->
eval s YbbY=option_map(fun bit:bool=>ValWord(if bit then(n2w 0:word 64)else n2w 1))(YcT s key d).
Proof.
intros K D;set(u:=set_var(strlit "b")(ValWord d)s).
pose proof(YbaE u key d ltac:(apply Yat;[discriminate|exact K]) (YaS _ _ _))as Old.
change(YcT u key d)with(YcT s key d)in Old;rewrite<-Old.
let guard:=eval cbv[YbbY YbbX site YZS Yut Yoq Yjy Yh guestFn_htab_set panLang.body]in YbbY in change YbbY with guard.
cbn[YbaB Yba9 Yba8 YbaA eval extra.OPT_MMAP].
assert(K':Ya u(strlit "key")key)by(apply Yat;[discriminate|exact K]).
assert(B':Ya u(strlit "b")d)by apply YaS.
rewrite K,D,K',B';reflexivity.
Qed.
Import Qej QaG QaAq QN QgP.
Definition Ybba off key:=Store(YHf(strlit "ni")(n2w off))(Var Local key).
Lemma Ybbb {F} (s t:state 64 F)nodes ni l h kl kh:
YbO nodes ni(n2w 8)<>YbO nodes ni(n2w 16) ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s kl l ->Ya s kh h ->
evaluate(Seq(Ybba 8 kl)(Ybba 16 kh),s)=(None,t) ->
Yfq t nodes ni 8 l/\Yfq t nodes ni 16 h.
Proof.
intros Apart B I L H Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybba 8 kl,s))as[[r|]u]eqn:First;[discriminate Run|].
destruct(YbH s u _(Var Local kl)_ _(YB4 s _ _ _ _ B I)L First)as(_&Hit&_).
pose proof(proj1(Ybj _ _ _ _ First))as Loc.
assert(Keep:forall k v,Ya s k v ->Ya u k v)by(unfold Ya;intros;rewrite Loc;assumption).
destruct(YbH u t _(Var Local kh)_ _(YB4 u _ _ _ _(Keep _ _ B)(Keep _ _ I)) (Keep _ _ H)Run)
as(_&High&Other);split;[unfold Yfq;rewrite Other by exact Apart;exact Hit|exact High].
Qed.
Theorem Ybbc {F} (s t:state 64 F)nodes ni nl n key d:
YbO nodes ni(n2w 8)<>YbO nodes ni(n2w 16) ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->
Ya s(strlit "key")key ->Ya s(strlit "d")d ->evaluate(YbbX,s)=(None,t) ->
exists side:bool,YcT s key d=Some side/\
Yfq t nodes ni 8(if side then n else nl) /\Yfq t nodes ni 16(if side then nl else n).
Proof.
intros Apart B I L N K D Run.
change(evaluate(If YbbY(Seq(Ybba 8(strlit "nl"))(Ybba 16(strlit "n")))
(Seq(Ybba 8(strlit "n"))(Ybba 16(strlit "nl"))),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YbbZ s key d K D)in Run.
destruct(YcT s key d)as[[|]|];[exists true|exists false|discriminate Run];split;try reflexivity.
- exact(Ybbb _ _ _ _ _ _ _ _ Apart B I N L Run).
- exact(Ybbb _ _ _ _ _ _ _ _ Apart B I L N Run).
Qed.
End QaCS.

Module QaCT.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QaAq QxG QaBW Q0E QIX QaCS Q3P Qhu.
Definition Ybbd:=sequence_prefix 3 YZS.
Lemma Ybbe {F} (s t:state 64 F)ret:
evaluate(YZS,s)=(Some(panSem.Return ret),t) ->
exists u v,evaluate(Ybbd,s)=(None,u) /\evaluate(YbbX,u)=(None,v) /\
evaluate(YbZ7,v)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite<-(YbZN 3 YZS s)in Run.
destruct(Ydq Ybbd(Seq YbbX YbZ7)s t ret
(YL3(fun _=>false)(fun _=>False)ltac:(intros;discriminate)Ybbd eq_refl)Run)as(u&Prep&Next).
destruct(Ydq YbbX YbZ7 u t ret
(YL3(fun _=>false)(fun _=>False)ltac:(intros;discriminate)YbbX eq_refl)Next)as(v&Orient&End).
exists u,v;auto.
Qed.
Theorem Ybbf {F} (s t:state 64 F)tab nodes ni nl n p:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Ybbd,s)=(None,t) ->locals t=locals s/\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(firstn 3(YPF tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)(firstn 3 YbWb) ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w/\List.In(dest,w)(firstn 3(YPF tab nodes ni nl n p))).
{
intros u a k Loc In;unfold YbWb in In;cbn[firstn List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:eexists;eexists;split;[first[eapply YB4;apply B;eassumption|apply Ybd;apply B;exact T]|split;[apply B;eassumption|unfold YPF;cbn[firstn List.In];tauto]].
}
destruct(YbWa Ybbd(firstn 3 YbWb)eq_refl s t _ _ Facts Run)as(Mem&Loc);auto.
Qed.
Theorem publication_frame {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YbZ7,s)=(Some(panSem.Return ret),t) ->(forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(skipn 7(YPF tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)(skipn 7 YbWb) ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w/\List.In(dest,w)(skipn 7(YPF tab nodes ni nl n p))).
{
intros u a k Loc In;unfold YbWb in In;cbn[skipn List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:eexists;eexists;split;[first[eapply YB4;apply B;eassumption|apply Ybd;apply B;exact T]|split;[apply B;eassumption|unfold YPF;cbn[skipn List.In];tauto]].
}
destruct(YbWa YbZ7(skipn 7 YbWb)eq_refl s t _ _ Facts Run)as(Mem&Loc);exact Mem.
Qed.
End QaCT.

Module QaCU.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QaAq QxG QaBW Q0E QIX QaCS Q3P Qhu.
Import alignment.
Import QaCT QaCS QjO Qlp QaP.
Definition Ybbg(key d:word 64):=byte_align(key+n2w(w2n d/8))%w.
Theorem Ybbh {F} (s t:state 64 F)tab nodes order cap ni nl n p key d ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->Ybbg key d<>YbO nodes j(n2w 0)) ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(YZS,s)=(Some(panSem.Return ret),t) ->
exists side:bool,YcT s key d=Some side/\Yfq t nodes ni 8(if side then n else nl) /\Yfq t nodes ni 16(if side then nl else n).
Proof.
intros(Hdr&Room&Lim)BI BP Diff Away T Ns I L N P K D Run.
destruct(Ybbe _ _ _ Run)as(u&v&Prep&Written&Pub).
destruct(Ybbf _ _ _ _ _ _ _ _ T Ns I L N P Prep)as(Loc&Frame).
assert(B:forall k w,Ya s k w ->Ya u k w)by(unfold Ya;intros;rewrite Loc;assumption).
assert(Same:memory u(Ybbg key d)=memory s(Ybbg key d)).
{ destruct(Frame(Ybbg key d))as[Eq|(w&Val&In)];[exact Eq|exfalso].
unfold YPF in In;cbn[firstn List.In]in In;repeat destruct In as[Eq|In];try contradiction;
apply(f_equal fst)in Eq;cbn[fst]in Eq;match type of Eq with YbO _ ?j _=_=>apply(Away j);[auto|symmetry;exact Eq]end. }
assert(Bit:YcT u key d=YcT s key d).
{ unfold YcT,Yhn,mem_load_byte;fold(Ybbg key d);rewrite Same.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dom&_&End&_);rewrite Dom,End;reflexivity. }
assert(Apart:YbO nodes ni(n2w 8)<>YbO nodes ni(n2w 16))
by(intro Eq;destruct(YbXg nodes order cap ni ni 8 16 Room BI BI eq_refl eq_refl Eq);discriminate).
destruct(Ybbc _ _ _ _ _ _ _ _ Apart(B _ _ Ns)(B _ _ I)(B _ _ L)(B _ _ N)(B _ _ K)(B _ _ D)Written)
as(side&Selected&Left&Right).
assert(Keep:forall k w,framed k YbbX=true ->Ya s k w ->Ya v k w).
{ intros k w Safe Val;unfold Ya;rewrite(Ybk _ _ Safe _ _ _ Written Logic.I);apply B;exact Val. }
pose proof(publication_frame _ _ _ _ _ _ _ _ _(Keep _ _ eq_refl T)(Keep _ _ eq_refl Ns)(Keep _ _ eq_refl I)
(Keep _ _ eq_refl L)(Keep _ _ eq_refl N)(Keep _ _ eq_refl P)Pub)as Last.
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Stable:forall off,off=8 \/off=16 ->memory t(YbO nodes ni(n2w off))=memory v(YbO nodes ni(n2w off))).
{ intros off Bound;destruct(Last(YbO nodes ni(n2w off)))as[Eq|(w&Val&In)];[exact Eq|exfalso].
unfold YPF in In;cbn[skipn List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
- apply(Yy7 tab nodes cap ni(n2w off)56 Sep BI);[destruct Bound as[->| ->];reflexivity|reflexivity|exact Eq].
- destruct(YbXg nodes order cap p ni 8 off Room BP BI eq_refl ltac:(lia)Eq);congruence.
- destruct(YbXg nodes order cap p ni 16 off Room BP BI eq_refl ltac:(lia)Eq);congruence. }
exists side;rewrite<-Bit;split;[exact Selected|unfold Yfq;rewrite !Stable by auto;auto].
Qed.
End QaCU.

Module QaCV.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Q3Z Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O QaBs Qlj Qlp QKe Qjc QLe Q5C.
Definition Ybbi ni nl n witness(i:word 64):=
if decide(i=ni)then n else if decide(i=nl)then witness else i.
Lemma Ybbj field tag bits i j k:
child_path field tag bits i j ->child_path field tag bits j k ->child_path field tag bits i k.
Proof. intros A;induction A;intro B;[exact B|eapply below_child;[eassumption|eassumption|apply IHA;exact B]]. Qed.
Section Projection.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=Ylb tag ni nl d bits.
Let proj:=Ybbi ni nl n witness.
Hypothesis tree:YqV s old bits live tag.
Hypothesis newtree:YqV t nodes bits(Yj5 live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=Ykd s old i off in let next:=Ykd t nodes i off in
next=c \/(next=ni/\c=n).
Hypothesis Ybbk:forall b:bool,let c:=Ykd t nodes ni(if b then 16 else 8)in c=n \/c=nl.
Lemma Ybbl i:live i ->proj i=i.
Proof. intros V;unfold proj,Ybbi;repeat destruct(decide _);subst;intuition. Qed.
Lemma Ybbm:proj ni=n.
Proof. unfold proj,Ybbi;destruct(decide _);congruence. Qed.
Lemma Ybbn:proj nl=witness.
Proof. unfold proj,Ybbi;repeat destruct(decide _);congruence. Qed.
Lemma Ybbo i:live i ->post i=tag i.
Proof. intros V;unfold post,Ylb;repeat destruct(decide _);subst;intuition. Qed.
Lemma Ybbp {H} (u:state 64 H)arr limit valid disc i(b:bool):
YqV u arr limit valid disc ->valid i ->disc i<>limit ->
let c:=Ykd u arr i(if b then 16 else 8)in valid c/\w2n(disc i)<w2n(disc c).
Proof.
intros O V N;destruct(O i V)as(_&_&E);destruct(E N)as(l&h&EL&EH&VL&VH&LL&LH).
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _(proj1 EH))|rewrite(link_value _ _ _ _ _(proj1 EL))];auto.
Qed.
Theorem Ybbq i j:below t nodes post bits i j ->Yj5 live ni nl i ->
Yj5 live ni nl j/\below s old tag bits(proj i)(proj j) /\(live i ->j=nl ->w2n(tag i)<w2n d).
Proof.
intro Path;induction Path as[v|v b c leaf Internal Edge Rest IH].
- intro V;split;[exact V|split;[apply below_self|intros L ->;contradiction]].
- intro V;pose proof(Ybbp t nodes bits _ post v b newtree V Internal)as(CV&Rise);rewrite Edge in CV,Rise.
destruct(IH CV)as(End&Project&Rank);split;[exact End|].
destruct V as[Old|[Eq|Eq]].
+assert(N:tag v<>bits)by(rewrite<-(Ybbo v Old);exact Internal).
pose proof(Ybbp s old bits live tag v b tree Old N)as(LC&OC).
destruct(edges v b Old N)as[Same|(New&From)].
*rewrite<-Edge,Same in Project,Rank;rewrite(Ybbl _ LC)in Project.
split;[rewrite(Ybbl _ Old);eapply below_child;[exact N|reflexivity|exact Project]|intros _ Last;specialize(Rank LC Last);lia].
*rewrite<-Edge,New,Ybbm in Project;split.
-- rewrite(Ybbl _ Old);eapply below_child;[exact N|exact From|exact Project].
-- intros _ _;rewrite<-Edge,New,(Ybbo _ Old)in Rise;unfold post,Ylb in Rise;destruct(decide(ni=ni));[exact Rise|congruence].
+subst v;split;[rewrite Ybbm|intros L;contradiction].
destruct(Ybbk b)as[E|E];rewrite<-Edge,E in Project.
*rewrite(Ybbl _ sub)in Project;exact Project.
*rewrite Ybbn in Project;eapply Ybbj;[exact located|exact Project].
+subst v;exfalso;apply Internal;unfold post,Ylb;repeat destruct(decide _);congruence.
Qed.
End Projection.
End QaCV.

Module QaCW.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Q3Z Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O QaBs Qlj Qlp QKe Qjc QLe Q5C QaCV.
Section Partitions.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=Ylb tag ni nl d bits.
Let proj:=Ybbi ni nl n witness.
Hypothesis tree:YqV s old bits live tag.
Hypothesis newtree:YqV t nodes bits(Yj5 live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=Ykd s old i off in let next:=Ykd t nodes i off in
next=c \/(next=ni/\c=n).
Hypothesis Ybbk:forall b:bool,let c:=Ykd t nodes ni(if b then 16 else 8)in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:YOP s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->YcT t(new_stored x)q=YcT s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->YcT t(new_stored nl)q=YcT s(stored witness)q.
Let image_path:=Ybbq s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges Ybbk.
Variable side:bool.
Hypothesis partition:YJ6 s old live tag stored bits.
Hypothesis new_bit:YcT t(new_stored nl)d=Some side.
Hypothesis opposing:forall x,tag x=bits ->below s old tag bits n x ->YcT s(stored x)d=Some(negb side).
Hypothesis orient:forall b:bool,Ykd t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n).
Lemma Ybbr field disc(limit i j:word 64):disc i=limit ->child_path field disc limit i j ->j=i.
Proof. intros Leaf Path;inversion Path;congruence. Qed.
Theorem Ybbs:YJ6 t nodes(Yj5 live ni nl)post new_stored bits.
Proof.
intros i b x V Internal Leaf Path.
pose proof(Ybbp t nodes bits _ post i b newtree V Internal)as(LC&Rise).
set(c:=Ykd t nodes i(if b then 16 else 8))in*.
destruct(image_path c x Path LC)as(LX&AX&RX).
assert(Tni:post ni=d)by(unfold post,Ylb;destruct(decide _);congruence).
assert(Tnl:post nl=bits)by(unfold post,Ylb;repeat destruct(decide _);congruence).
assert(Pni:proj ni=n)by exact(Ybbm ni nl n witness).
assert(Pnl:proj nl=witness)by(unfold proj,Ybbi;repeat destruct(decide _);congruence).
assert(TO:forall j,live j ->post j=tag j)by exact(Ybbo old bits ni nl n witness d live tag fresh free).
assert(PO:forall j,live j ->proj j=j)by exact(Ybbl old ni nl n witness live fresh free).
change(below s old tag bits(proj c)(proj x))in AX.
destruct V as[Old|[->| ->]].
- rewrite(TO i Old)in Internal,Rise|-*.
pose proof(Ybbp s old bits live tag i b tree Old Internal)as(CO&Inc).
assert(Port:proj c=Ykd s old i(if b then 16 else 8)).
{ destruct(edges i b Old Internal)as[Same|(New&From)];[fold c in Same|fold c in New].
- rewrite Same;apply PO;exact CO.
- rewrite New,Pni;congruence. }
rewrite Port in AX.
pose proof(proj1(proj2(newtree c LC)))as Limit.
assert(Rank:x=nl ->w2n(tag i)<w2n d).
{ intro Last;assert(Full:below t nodes post bits i nl)by(rewrite<-Last;eapply below_child;[rewrite(TO i Old);exact Internal|reflexivity|exact Path]).
exact(proj2(proj2(image_path i nl Full(or_introl Old)))Old eq_refl). }
destruct LX as[L|[->| ->]].
+rewrite(TO x L)in Leaf;rewrite(PO x L)in AX;rewrite(old_key x(tag i)L Leaf ltac:(lia));exact(partition i b x Old Internal Leaf AX).
+rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia.
+rewrite Pnl in AX;rewrite(new_key _(Rank eq_refl));exact(partition i b witness Old Internal witness_leaf AX).
- rewrite Tni;assert(C:c=(if Bool.eqb b side then nl else n))by apply orient.
destruct(Bool.eqb b side)eqn:Test.
+apply Bool.eqb_prop in Test;subst b;rewrite C in Path.
assert(X:x=nl)by(exact(Ybbr _ _ _ _ _ Tnl Path));subst x;exact new_bit.
+assert(B:b=negb side)by(destruct b,side;cbn in*;try reflexivity;discriminate).
assert(X:x<>nl)by(intro E;rewrite C in RX;specialize(RX sub E);lia).
destruct LX as[L|[E|E]];[|subst x;rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia|contradiction].
rewrite(TO x L)in Leaf;rewrite C,(PO n sub),(PO x L)in AX;pose proof(proj1(proj2(tree n sub)))as Limit.
rewrite(old_key x d L Leaf ltac:(lia)),B;exact(opposing x Leaf AX).
- contradiction.
Qed.
End Partitions.
End QaCW.

Module QaCX.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Q3Z Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O QaBs Qlj Qlp QKe Qjc QLe Q5C QaCV.
Section Prefix.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=Ylb tag ni nl d bits.
Let proj:=Ybbi ni nl n witness.
Hypothesis tree:YqV s old bits live tag.
Hypothesis newtree:YqV t nodes bits(Yj5 live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=Ykd s old i off in let next:=Ykd t nodes i off in
next=c \/(next=ni/\c=n).
Hypothesis Ybbk:forall b:bool,let c:=Ykd t nodes ni(if b then 16 else 8)in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:YOP s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->YcT t(new_stored x)q=YcT s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->YcT t(new_stored nl)q=YcT s(stored witness)q.
Let image_path:=Ybbq s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges Ybbk.
Lemma Ybbt x q:Yj5 live ni nl x ->post x=bits ->w2n q<w2n bits ->(x=nl ->w2n q<w2n d) ->
tag(proj x)=bits/\YcT t(new_stored x)q=YcT s(stored(proj x))q.
Proof.
intros[V|[->| ->]]Leaf Small Limit.
- assert(P:proj x=x)by(apply(Ybbl old ni nl n witness live fresh free);assumption).
assert(T:post x=tag x)by(apply(Ybbo old bits ni nl n witness d live tag fresh free);assumption).
rewrite P;rewrite T in Leaf;split;[exact Leaf|apply old_key;assumption].
- pose proof(proj1(proj2(tree n sub)))as N;unfold post,Ylb in Leaf;destruct(decide(ni=ni));[rewrite Leaf in cut;lia|contradiction].
- assert(P:proj nl=witness)by(unfold proj,Ybbi;repeat destruct(decide _);congruence).
rewrite P;split;[exact witness_leaf|apply new_key;apply Limit;reflexivity].
Qed.
Theorem Ybbu:YOP t nodes(Yj5 live ni nl)post new_stored bits.
Proof.
intros i x y V X Y PX PY q Q.
destruct(image_path i x PX V)as(LX&AX&RX);destruct(image_path i y PY V)as(LY&AY&RY).
pose proof(proj1(proj2(newtree i V)))as Bound.
destruct V as[Old|[->| ->]].
- assert(T:post i=tag i)by(apply(Ybbo old bits ni nl n witness d live tag fresh free);assumption).
rewrite T in Q;assert(P:proj i=i)by(apply(Ybbl old ni nl n witness live fresh free);assumption).
change(below s old tag bits(proj i)(proj x))in AX;change(below s old tag bits(proj i)(proj y))in AY;rewrite P in AX,AY.
destruct(Ybbt x q LX X ltac:(rewrite T in Bound;lia)ltac:(intros E;specialize(RX Old E);lia))as(TX&KX).
destruct(Ybbt y q LY Y ltac:(rewrite T in Bound;lia)ltac:(intros E;specialize(RY Old E);lia))as(TY&KY).
rewrite KX,KY;exact(old_prefix i(proj x)(proj y)Old TX TY AX AY q Q).
- assert(T:post ni=d)by(unfold post,Ylb;destruct(decide _);congruence).
rewrite T in Q,Bound;change(below s old tag bits(proj ni)(proj x))in AX;change(below s old tag bits(proj ni)(proj y))in AY;
assert(P:proj ni=n)by(unfold proj,Ybbi;destruct(decide _);congruence);rewrite P in AX,AY.
destruct(Ybbt x q LX X ltac:(lia)ltac:(auto))as(TX&KX);destruct(Ybbt y q LY Y ltac:(lia)ltac:(auto))as(TY&KY).
rewrite KX,KY;apply(old_prefix n(proj x)(proj y)sub TX TY AX AY q);lia.
- assert(T:post nl=bits)by(unfold post,Ylb;repeat destruct(decide _);congruence).
assert(Same:forall z,below t nodes post bits nl z ->z=nl)by(intros z Path;inversion Path;subst;congruence).
rewrite(Same x PX),(Same y PY);reflexivity.
Qed.
End Prefix.
End QaCX.

Module QaCY.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx Qjc Q3Z Q3P QaBT QaBa QaBY QKe QY7 QgP.
Theorem Ybbv {F} (s t:state 64 F)tab nodes order cap ni nl n p bits live tag ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
YqV s nodes bits live tag ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->~live ni ->
(live p ->Yk7 s nodes p n) ->Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=Ykd s nodes i off in let next:=Ykd t nodes i off in next=c \/(next=ni/\c=n).
Proof.
intros Range BI BL BN BP Tree Bound NZ Fresh Parent T Read I L N P Run i b Live Internal.
destruct(Tree i Live)as(_&_&Children);destruct(Children Internal)as(l&h&Left&Right&_).
assert(O:forall off c,(off=8 \/off=16) ->YkI s nodes i off c ->
Ykd t nodes i off=c \/(Ykd t nodes i off=ni/\ c=n)).
{ intros off c Port V;destruct(N.eq_dec(w2n i)(w2n p))as[E|Other].
- assert(Eq:i=p)by(apply word_eq_w2n;exact E);subst i.
destruct(YbZV s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(intros Eq;apply Fresh;rewrite<-Eq;exact Live)
(NZ p Live)T Read I L N P Left Run)as(_&Written).
specialize(Written off Port);destruct(decide(off=YbZS l n))as[Hit|Miss].
+right;split;[apply(link_value _ _ _ _ _ Written)|].
destruct(Parent Live)as[EL|EH];unfold YbZS in Hit;
destruct(decide(l=n))as[Same|Diff];subst off;unfold YkI,Yfq in*;intuition congruence.
+left;apply(link_value _ _ _ _ _);unfold Yfq;rewrite Written;exact(proj1 V).
- destruct(YbZG s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP(Bound i Live)ltac:(intro Eq;apply Fresh;rewrite<-Eq;exact Live)Port V T Read I L N P Run)as[Same|(Eq&_)].
+left;exact(link_value _ _ _ _ _(proj1 Same)).
+contradiction Other;rewrite Eq;reflexivity. }
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _(proj1 Right));apply O;[auto|exact Right]|rewrite(link_value _ _ _ _ _(proj1 Left));apply O;[auto|exact Left]].
Qed.
End QaCY.

Module QaCZ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QaAq QxG QaBW Q0E QIX QaCS Q3P Qhu.
Import alignment.
Import QaCT QaCS QjO Qlp QaP QaCU.
Theorem Ybbw {F} (s t:state 64 F)tab nodes order cap ni nl n p key d ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->Ybbg key d<>YbO nodes j(n2w 0)) ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
exists side:bool,YcT s key d=Some side/\Yfq t nodes ni 8(if side then n else nl) /\Yfq t nodes ni 16(if side then nl else n).
Proof.
intros Range BI BP Fresh Away T Read I L N P K D Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(Yez 40))YZS,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(Ybbh mid t tab nodes order cap ni nl n p key d ret Range BI BP Fresh Away
ltac:(apply Yat;[discriminate|exact T])ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact L])
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])
ltac:(apply Yat;[discriminate|exact K])ltac:(apply Yat;[discriminate|exact D])Run).
Qed.
End QaCZ.

Module QaCa.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Q3Z Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj QaBp QYL Qwd Qac.




Import Q2O QaBs Qlj Qlp QKe Qjc QLe Q5C QaCV QaCW QaCX QY7 QaCY QaCU QaCZ QaBC Q4J.
Theorem Ybbx {F} (s t:state 64 F)tab nodes ord cap bits ni nl n p witness d key live tag stored side ret:
let post:=Ylb tag ni nl d bits in
YqV s nodes bits live tag ->YqV t nodes bits(Yj5 live ni nl)post ->
~live ni ->~live nl ->ni<>nl ->ni<>p ->live n ->below s nodes tag bits n witness ->tag witness=bits ->w2n d<w2n(tag n) ->
(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->(live p ->Yk7 s nodes p n) ->
YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->
YcT s key d=Some side ->YcT s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->YcT s(stored nl)q=YcT s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->YcT s(stored x)d=Some(negb side)) ->
YlW tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
YbY1 tab nodes cap(Ybbg key d) ->
(forall i q,w2n i<=cap ->w2n q<w2n bits ->YbY1 tab nodes cap(Ybbg(stored i)q)) ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->
Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YJ6 t nodes(Yj5 live ni nl)post stored bits/\YOP t nodes(Yj5 live ni nl)post stored bits.
Proof.
intros post Tree New Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Parent Part Prefix Query NewBit Earlier Opp Range BI BL BP Away Safe T Read I L N P K D Run.
pose proof(Bounds n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as Limit.
pose proof(Ybbv s t tab nodes ord cap ni nl n p bits live tag ret Range BI BL BN BP Tree Bounds NZ Fresh Parent T Read I L N P Run)as Edges.
destruct(Ybbw s t tab nodes ord cap ni nl n p key d ret Range BI BP NP
ltac:(intros j Cases;apply(proj2 Away j 0);[destruct Cases as[->|[->| ->]];assumption|reflexivity])
T Read I L N P K D Run)as(b&Val&Left&Right);rewrite Query in Val;injection Val as<-.
assert(Orient:forall b:bool,Ykd t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n)).
{ intros b;destruct b,side;cbn;apply link_value;assumption. }
assert(Split:forall b:bool,let c:=Ykd t nodes ni(if b then 16 else 8)in c=n \/c=nl).
{ intro b;cbn zeta;rewrite Orient;destruct(Bool.eqb b side);auto. }
assert(Keep:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q).
{ intros i q B Q;unfold YcT;rewrite(YbY5 s t tab nodes cap ni nl n p ret BI BL BN BP T Read I L N P Run _(Safe i q B Q));reflexivity. }
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q)by(intros;apply Keep;auto).
assert(NewPrefix:forall q,w2n q<w2n d ->YcT t(stored nl)q=YcT s(stored witness)q)by(intros q Q;rewrite Keep by lia;auto).
split.
- exact(Ybbs s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Cut Leaf Old NewPrefix side Part ltac:(rewrite Keep by lia;exact NewBit)Opp Orient).
- exact(Ybbu s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Prefix Cut Leaf Old NewPrefix).
Qed.
End QaCa.

Module QaCb.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C Qdj QaCR QyD Qxy Q7o QaCU QfB QaCa QaCZ.
Theorem Ybby {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YbbU s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->
YcT s key d=Some side ->YcT s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->YcT s(stored nl)q=YcT s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->YcT s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size(pos+n2w 1)%w cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored(Layout& (Root&Tree&TL&Back&Entries) &Parent&TI&D8&D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(Ykd s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YbZW s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&_&Bounds&_);pose proof Done as(_&_&_&_&_&_&_& (NewTree&_) &_).
pose proof Ranges as(Hdr&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> &_)|(V&_)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->Yk7 s nodes p n)by(intro V;destruct Parent as[(Z&_)|(_&_&H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YbY1 tab nodes cap(Ybbg(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzq;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply Yzq;pose proof(w2n_lt nodes);nia).
change(YbY1 tab nodes cap(byte_align(byte_offset(stored i)j)));apply(YbY2 _ _ _ _ _ Ranges);lia. }
assert(Away:YbY1 tab nodes cap(Ybbg key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(YbZ1 tab nodes order cap key size Ranges Above SR(w2n d/8)B))). }
split;[exact Done|rewrite<-word_mul_n2w;exact(Ybbx s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem Ybbz {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->Ydf s tab(n2w 0)nl cap stride ->
YIM s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YSs t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzq by(pose proof(w2n_lt nodes);nia);unfold YzG,YbYx in Above;nia. }
pose proof(YbbW s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(YbZ1 tab nodes order cap key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run)as Copy.
destruct(YbZE s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YIM t nodes root bits cap live tag).
{ apply(YZX s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ykd;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbbP s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(YbZ2 s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybat s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QaCb.

Module QaCc.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C.
Theorem Ybc0 {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzx s tab ni size stride keys nodes order count cap ->YIR s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YSs s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->
YDT s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbO nodes ni(n2w off))).
{ intros off Test;apply(YbZD entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(YbXi entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzx pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbbU pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YbY4 entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcT pre(stored i)q=YcT s(stored i)q).
{ intros i q B Q;change(YcT pre)with(YcT z);unfold YcT;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzq;pose proof(w2n_lt nodes);nia).
apply(YbY2 _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzq by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ykd;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbbP s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybat pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored).
apply(Ybby pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(YcT z key d=Some side);unfold YcT;rewrite Bytes;[exact Query|apply(proj1(proj2(YbZ1 tab nodes order cap key size Ranges Above SR(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(YcT pre(stored nl)q=YcT pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End QaCc.

Module QaCd.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn.
Theorem Ybc1 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWd entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZE entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YIR pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZF entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybbz entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored).
exact(Ybc0 pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YXG pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
End QaCd.

Module QaCe.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O.
Theorem Ybc2 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists p,YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored).
{ apply(Ybc1 u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdE(Yl u)tab keys nodes order pos size stride cap)|change(YCz(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydf(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yk7(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCb(Yl u)nodes bits live tag stored i leaf d side)|change(YcT(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
exists p;change(YuM(Yl t)tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored);rewrite<-Final;exact Post.
Qed.
End QaCe.

Module QaCf.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O.
Definition Ybc3 {F} (s:state 64 F)tab keys nodes order root size stride pos next cap live tag:=
YuM s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) \/
exists p d,YuM s tab nodes order(YpI p(next+n2w 1)%w root)size(pos+n2w 1)%w cap
(Yj5 live(next+n2w 1)%w next)(Ylb tag(next+n2w 1)%w next d(n2w size*n2w 8)%w)(fun i=>slot_address keys i stride).
Theorem Ybc4 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->size=20 \/size=52 ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Ybc3 t tab keys nodes order root size stride pos next cap live tag.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbH s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;apply(YbbN fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb0 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
+rewrite<-word_mul_n2w;exact Tag.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[->| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Ybc2 pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p&Post).
exists p,d;change(YuM(Yl t)tab nodes order(YpI p(next+n2w 1)%w root)size(pos+n2w 1)%w cap(Yj5 live(next+n2w 1)%w next)(Ylb tag(next+n2w 1)%w next d bits)stored);rewrite Frame;exact Post.
Qed.
End QaCf.

Module QBa.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7 Qdj QaAp QaAk QkV QaC2.
Definition fresh_layout {F} (s:state 64 F)tab keys nodes order pos size stride cap next:=
YdE s tab keys nodes order pos size stride cap/\Ydf s tab(n2w 0)next cap stride.
Lemma Ybc5 {F} (s t:state 64 F)tab keys nodes order pos size stride cap next:
(forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan t tab off w) ->
fresh_layout s tab keys nodes order pos size stride cap next ->fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Keep((R&Low&Hi&P&W&Len&Str&K&Ns&Count&Ord) &Head).
split;[unfold YdE;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|].
intros off w Cases;change(Yan t tab off w);apply Keep;[| |apply Head;exact Cases];destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia.
Qed.
Lemma Ybc6 {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni/\fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros(Layout&Head)BI Code T Bit Run;pose proof Layout as(R&Low&Hi&Pos&W&Len&Str&K&Ns&Count&Ord).
pose proof R as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(Ix:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]).
assert(H:YDT s tab ni(n2w cap))by(intros off w Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
destruct(YbWY s t tab nodes ni(n2w cap)d ret Code T Bit H Ix Ns Run)as(-> &Cells).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Raw:forall off,off<88 ->Yj t tab off=if decide(off=64)then Word(ni+n2w 1)%w else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Cells,YTb.
- destruct(decide(off=64))as[->|Ne];destruct(decide _);try congruence;exfalso;apply Ne;apply Ydn in e;[exact e|change(off<18446744073709551616);lia|reflexivity].
- intros(k&In&Eq);apply(Yy7 tab nodes cap ni(n2w k)off Sep BI ltac:(cbn[List.In]in In;rewrite w2n_n2w,N.mod_small;[lia|change(k<18446744073709551616);lia])ltac:(lia));exact Eq. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Keep:forall off w,off<88 ->off<>64 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff(D&Old);split;[rewrite Dom;exact D|rewrite Raw by lia;destruct(decide _);congruence]. }
split;[reflexivity|split;[unfold YdE;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|]].
intros off w Cases;change(Yan t tab off w);destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Keep;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dom;exact(proj1(Head 64 ni(or_intror(or_introl eq_refl))))|rewrite Raw by lia;reflexivity].
Qed.
End QBa.

Module QaCg.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7 QBa Qdj.
Theorem Ybc7 {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybc6 entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> &New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes))by(exact(Ydg pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbW9 ->exists i,Ya pre k i/\w2n i<=cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|exact BI].
- exists nl;split;[apply Yat;[discriminate|exact L]|exact BL].
- exists n;split;[apply Yat;[discriminate|exact N]|exact BN].
- exists p;split;[apply Yat;[discriminate|exact P]|exact BP]. }
change(fresh_layout fin tab keys nodes order pos size stride cap(ni+n2w 1)%w).
apply(Ybc5 pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWI pre fin tab nodes order cap w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End QaCg.

Module QaCh.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaC2 QLY QBa QaCg.
Theorem Ybc8 {F} (s t:state 64 F)tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order(pos+n2w 1)%w size stride cap((next+n2w 1)+n2w 1)%w.
Proof.
intros(Lay&Head)Room Pos BN BP M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Ybc7 pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail).
Qed.
Lemma Ybc9 {F} (s t:state 64 F)tab keys nodes order pos size stride cap next leaf value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n leaf<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->
eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Layout B T L V Run;pose proof Layout as((R&_&_&_&_&_&_&_&Ns&_) &_).
destruct(Ybap s t tab nodes order cap leaf value ret R B(Ydg s tab 40 nodes T(proj1 Ns)(proj2 Ns))L V Run)as(Dom&H).
apply(Ybc5 s t);[|exact Layout];intros off w Small _(D&Slot);split;[rewrite Dom;exact D|rewrite H by lia;exact Slot].
Qed.
End QaCh.

Module QaCi.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh.
Theorem YbcA {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w/\ YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored).
{ apply(Ybc1 u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdE(Yl u)tab keys nodes order pos size stride cap)|change(YCz(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydf(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yk7(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCb(Yl u)nodes bits live tag stored i leaf d side)|change(YcT(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(Ybc8 u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yl u));rewrite Fr;exact M)Tu Du Vu I P Tail)as Allocator.
exists p;split.
- change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite<-Final;exact Allocator.
- change(YuM(Yl t)tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored);rewrite<-Final;exact Post.
Qed.
End QaCi.

Module QfK.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O QaCi QaCh QBa.
Definition YvD {F} (s:state 64 F)tab keys nodes order size stride cap pos next:=
fresh_layout s tab keys nodes order pos size stride cap next/\
exists root live tag,YuM s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
forall i,live i ->0<w2n i<w2n next.
Definition YbcB {F} (t:state 64 F)tab keys nodes order size stride cap pos next:=
YvD t tab keys nodes order size stride cap pos next \/
YvD t tab keys nodes order size stride cap(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w.
Import Qdz.
Theorem YbcC {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->YbcB t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybc9 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(YbbN fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb0 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YbcA pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p&Layout&Post).
set(ni:=(next+n2w 1)%w)in*;set(count:=(pos+n2w 1)%w)in*.
split;[change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists(YpI p ni root),(Yj5 live ni next),(Ylb tag ni next d bits);split.
+change(YuM(Yl t)tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored);rewrite Frame;exact Post.
+pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
End QfK.

Module QhN.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa Qdz.
Theorem YbcD {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YvD s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbcB t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YbcB last tab keys nodes order size stride cap pos next).
apply(YbcC st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
Theorem YbcE {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YvD s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbcB t tab keys nodes order size stride cap pos next.
Proof.
intros;eapply YbcD;try eassumption;apply YbbF;assumption.
Qed.
End QhN.

Module Qlt.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaB7 QyE.
Definition Y1s(tab order:word 64)cap(cell:word 64):=
w2n cell+8<=w2n tab \/w2n order+(cap+1)*8<=w2n cell.
Lemma YbcF tab nodes order cap idx pos cell:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Y1s tab order cap cell ->
~YUF nodes idx cell/\cell<>Yfl order pos/\cell<>(tab+n2w 24)%w.
Proof.
intros(H&N&O)Ix Pos Sep;change(w2n Yz)with 2952790016 in O.
assert(Ord:w2n(Yfl order pos)=w2n order+w2n pos*8).
{ unfold Yfl,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Cnt:w2n(tab+n2w 24)%w=w2n tab+24)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[|split;intro E;apply(f_equal w2n)in E;destruct Sep;lia].
intros(off&Off&E);apply(f_equal w2n)in E.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite(Yq7 nodes idx _ cap)in E by(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);lia]);rewrite w2n_n2w in E;change(dimword 64)with 18446744073709551616 in E;rewrite N.mod_small in E by lia;destruct Sep;lia.
Qed.
Lemma YbcG {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:
code s=Yi ->Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w ->Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->
evaluate(Y7v,s)=(None,t) ->
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YZm=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YZm;cbn[eval extra.OPT_MMAP];rewrite(Ydg _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YZm(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
intros a Low;apply O;left;rewrite Address;lia.
Qed.
Theorem YbcH {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall a,Y1s tab order cap a ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside;destruct(YbcF tab nodes order cap idx pos a Ranges Ix Bound Outside)as(Out&Dist&CountDist).
transitivity(memory u a).
2:{ destruct Outside as[LowCell|HighCell].
- exact(YbcG two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy a LowCell).
- apply Upper;destruct Ranges as(_&Width&_);lia. }
exact(YbXk u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
End Qlt.

Module QaCj.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy Q23 Qlt.
Theorem YbcI {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,Y1s tab order cap a ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell Apart.
pose proof(YXG pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
transitivity(memory pre cell);[exact(YbcH pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell Apart)|].
change(memory z cell=memory entry cell);apply Outside.
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;destruct Ranges as(HeaderRoom&NodeRoom&OrderRoom);change(w2n Yz)with 2952790016 in OrderRoom;lia).
destruct Ranges as(HeaderRoom&NodeRoom&OrderRoom);destruct Apart;lia.
Qed.
End QaCj.

Module Qqr.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac Qsp Qxy QaCj Qlt.
Lemma YbcJ {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbH pre post _(Var Local(strlit "nl"))_ _(Ybd pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- exact(YbcI entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell Apart).
- intro Eq;apply(f_equal w2n)in Eq;destruct Layout as((HR&NR&OR) &_);change(w2n Yz)with 2952790016 in OR;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);destruct Apart;lia.
Qed.
Theorem YbcK {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyK entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ymm YrC panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrC,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab(n2w 0)idx cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab keys nodes order pos size stride cap)by
(change(YdE z tab keys nodes order pos size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(YbcJ st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qqr.

Module QaCk.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QxG Q2V QIX Qjx QgP Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QBa Qdj QLY QaAp Qlt QaCj QaC3 Q0E Q2F QyE.
Lemma outside_header tab nodes order cap cell off:
YlW tab nodes order cap ->Y1s tab order cap cell ->off<88 ->cell<>(tab+n2w off)%w.
Proof.
intros(A&B&C)Sep Small E;apply(f_equal w2n)in E;change(w2n Yz)with 2952790016 in C.
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);destruct Sep;lia.
Qed.
Lemma YbcL tab nodes order cap cell i off:
YlW tab nodes order cap ->Y1s tab order cap cell ->w2n i<=cap ->
List.In off[0;8;16;24] ->cell<>YbO nodes i(n2w off).
Proof.
intros R Sep I Off E;apply(proj1(YbcF tab nodes order cap i i cell R I I Sep));exists off;auto.
Qed.
Lemma YbcM {F}(s t:state 64 F)tab nodes order cap idx value ret cell:
YlW tab nodes order cap ->Y1s tab order cap cell ->w2n idx<=cap ->
eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof. intros R A I B L V E;apply(proj2(Ybaq _ _ _ _ _ _ B L V E));exact(YbcL _ _ _ _ _ _ 8 R A I(or_intror(or_introl eq_refl))). Qed.
Lemma YbcN {F}(s t:state 64 F)tab nodes order cap ni nl n p ret cell:
YlW tab nodes order cap ->Y1s tab order cap cell ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yut,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R A BI BL BN BP T Read I L N P Run.
destruct(YbXn _ _ _ _ _ _ _ _ _ T Read I L N P Run cell)as[Same|(w&_&In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->cell<>YbO nodes i(n2w off))by(intros;eapply YbcL;eassumption).
pose proof(outside_header _ _ _ _ _ 56 R A ltac:(lia))as Header.
cbn[YPF List.In]in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem YbcO {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybc6 entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> &New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes))by(exact(Ydg pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(YbcN pre fin tab nodes order cap ni nl n p ret cell Range Apart BI BL BN BP Tp Read(YaS _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- destruct Layout as((R&_&_&_&_&_&_&_&Ns0&_) &Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_&NR&OR);change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia]).
assert(H:YDT entry tab ni(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(YbWY entry z tab nodes ni(n2w cap)d _ Code eq_refl eq_refl H Bound Ns0 Call)as(_&Writes).
change(memory z cell=memory entry cell);rewrite Writes,YTb by exact(proj1(YbcF _ _ _ _ _ _ _ R BI BI Apart));destruct(decide _);[exfalso;exact(outside_header _ _ _ _ _ 64 R Apart ltac:(lia)ltac:(congruence))|reflexivity].
Qed.
End QaCk.

Module QaCl.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaC2 QLY QBa QaCg QaCk QaCj Qlt.
Theorem YbcP {F} (s t:state 64 F)tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Room Pos BN BP M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(YbcO pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell Apart).
- exact(YbcI entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call cell Apart).
Qed.
End QaCl.

Module QaCm.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh QaCl Qlt.
Theorem YbcQ {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(Yl t)cell=memory(Yl s)cell);rewrite<-Final,<-Fr.
exact(YbcP u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yl u));rewrite Fr;exact M)Tu Du Vu I P Tail cell Apart).
Qed.
End QaCm.

Module QpF.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa QaCm Qlt QaCk Qdz.
Theorem YbcR {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell Apart;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(YbcM pre fin tab nodes order cap leaf value ret cell Range Apart ltac:(pose proof(Before leaf Live);lia)).
+apply(Ydg pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros cell Apart;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(YbcQ pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New cell Apart).
Qed.
Theorem YbcS {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YvD s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell Apart;change(memory last cell=memory(Yl s)cell);rewrite<-F0.
apply(YbcR st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Apart.
Qed.


Theorem YbcT {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YvD s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1s tab order cap cell ->memory t cell=memory s cell.
Proof.
intros;eapply YbcS;try eassumption;apply YbbF;assumption.
Qed.
End QpF.

Module Qg0.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa Qa38 QLY Qa37 QiG Qnv Qdj QhN QaCH Qsp QaCI QaCJ.
Lemma YbcU {F} (s:state 64 F)tab keys nodes order size stride cap:
1<=cap ->YbWe s tab keys nodes order(n2w 0)(n2w 1)size stride cap ->
YvD s tab keys nodes order size stride cap(n2w 1)(n2w 2).
Proof.
intros Cap Ready;pose proof Ready as(Lay&Head&_);split;[exact(conj Lay Head)|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _=>n2w(size*8));split;[|intros i ->;change(0<1<2);lia].
split;[exact(YbbJ s tab keys nodes order size stride cap Cap Ready)|split;[apply YbbL|apply YbbM]].
Qed.
Section Calls.
Context {F:Type} (tab order:word 64)(size cap:N).
Inductive setter_calls:state 64 F ->state 64 F ->N ->N ->Prop:=
|setters_done s:setter_calls s s 0 0
|setters_step s entry t final value key heap ret work calls rest:
Yl entry=Yl s ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->
Yo entry heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
Ya entry(strlit "t")tab ->FLOOKUP(locals entry)(strlit "value")=Some(Val value) ->Ya entry(strlit "key")key ->
evaluate(Yh guestFn_htab_set,entry)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)entry=Some work ->
setter_calls t final calls rest ->setter_calls s final(1+calls)(work+rest).


End Calls.
End Qg0.

Module QaCn.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad.
Import alignment.
Import QiZ QdI QaAn Qxy Qdo.
Lemma YbcV {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi ->Yo s p ->w2n p<=w2n Yz ->eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,next=Yab p bytes/\locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\
code entry=Yi/\ Yo entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yz/\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\globals final=globals t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdT st z bytes val C ltac:(reflexivity)Alloc)
as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yab p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Theorem YbcW {F} (s t:state 64 F)tab nodes cap ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->
Yo s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yz -> (cap+1)*32<dimword 64 ->
evaluate(YaZM,s)=(Some(panSem.Return ret),t) ->
exists order stop,Yj t tab 40=panSem.Word nodes/\Yj t tab 48=panSem.Word order/\
Yo t stop/\aligned 3 order/\aligned 3 stop/\w2n order+(cap+1)*8<=w2n stop/\w2n stop<=w2n Yz.
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbcV _ _ _ _ _ _ _ _ C Hp Fit(YaZL _ _ 32 Cap)E)
as(u&final&order&OrderExact&Lu&Mu&Cu&Ou&Room&Limit&Run&Out&Gout).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(YcO _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbH _ _ _(Var Local(strlit "nodes"))_ _(Ybd u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybj _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yo v order)by(unfold Yo;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbcV _ _ _ _ _ _ _ _ Cv Ov Limit(YaZL v cap 8 Kv)Tail)as(w&z&stop&StopExact&Lw&Mw&Cw&Hstop&OrdRoom&End&Init&Mfinal&Gfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAU w w z _ _ _ YaZN ret eq_refl(YaZP _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order,stop.
assert(Read:forall off,off<dimword 64 ->Yj t tab off=offset_value(YaZO order(n2w cap))off(Yj v tab off)).
{ intros off Bound;unfold Yj;rewrite<-Out,<-Mfinal,Writes,YTz;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
split;[rewrite Read by reflexivity;exact Node|split;[rewrite Read by reflexivity;reflexivity|]].
assert(G:globals z=globals w)by(exact(globals_check_sound _ YAF YaZN eq_refl w z _ Cw Init)).
split;[unfold Yo;rewrite<-Gout,<-Gfinal,G;exact Hstop|].
split;[rewrite OrderExact;apply aligned_align|split;[rewrite StopExact;apply aligned_align|lia]].
Qed.
End QaCn.

Module QlV.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad QvH Qgs QaZ QaAo QaAn.
Definition table_stride(len:word 64):=word_and(len+(n2w 7+n2w 0))%w(n2w 0-n2w 8)%w.
Definition initial_node_array tab len(raw:word 64):=Yab(Yab tab(n2w 88))(n2w(N.max 2(w2n raw)+1)*table_stride len)%w.
Import alignment.
Import QaCn QvH.
Definition YNW {F}(s:state 64 F)tab cap:=exists keys nodes order stop,
Yj s tab 32=Word keys/\Yj s tab 40=Word nodes/\Yj s tab 48=Word order/\
aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\Yo s stop/\aligned 3 stop/\w2n order+(cap+1)*8<=w2n stop.
Lemma YbcX {F}(s t:state 64 F)tab cap:memory s=memory t ->globals s=globals t ->YNW s tab cap ->YNW t tab cap.
Proof. unfold YNW,Yj,Yo;intros<- <-;trivial. Qed.
Theorem YbcY {F} (s t:state 64 F)tab keys len stride raw cap ret:
aligned 3 keys ->code s=Yi ->Yo s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yz ->
Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YaZY,s)=(Some(panSem.Return ret),t) ->YNW t tab cap.
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZV(YaZZ len stride raw)).
{ unfold YaZV,YaZZ;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZU s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZW=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZW eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YbcV _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v&last&nodes&Exact&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End&GE).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcO _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbH _ _ _(Var Local(strlit "keys"))_ _(Ybd v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybj _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
destruct(YaZQ z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(ord&_&_&_&_&_&_&_&_&Lower).
destruct(YbcW z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(order&stop&No&Or&H&AO&AS&Space&Lim).
apply(YbcX last t tab cap End GE);exists keys,nodes,order,stop;split;[rewrite Lower by lia;exact KeySlot|].
split;[exact No|split;[exact Or|split;[exact AK|split;[rewrite Exact;apply aligned_align|auto 8]]]].
Qed.
Theorem YbcZ {F} (s t:state 64 F)tab len raw ret:
code s=Yi ->Yo s tab ->w2n tab<=w2n Yz ->
Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
YNW t tab(N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbcV _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End&GE).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:YNW z tab(N.max 2(w2n raw))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YbcY _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YbcY before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
exact(YbcX _ _ _ _ End GE Result).
Qed.
End QlV.

Module QlA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import Parameters.
Import QaS Qdo QbK Qgh QlV Qdj Qad QaG Qak QN QT QQ Qav QLY.
Open Scope N_scope.
Definition Ybca:=fold_left Yqa(map strlit["trap_with";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set"])YL4.
Lemma Ybcb {F} low:@Yso(YaJ low)F Ybca.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)_ _(YbJC low)). Qed.
Definition Ybcc {F}(s:state 64 F)(keys nodes order:word 64)cap:=
aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\YaJ(w2n order+(cap+1)*8)(globals s).
Lemma Ybcd {F}(s:state 64 F)tab keys nodes order pos size stride cap:
YdE s tab keys nodes order pos size stride cap ->YNW s tab cap ->
YaJ 0(globals s) ->Ybcc s keys nodes order cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O))
(k&n&o&hp&K0&N0&O0&Ak&An&Ao&Hp&_&End) (h&Ptr&_&Lim).
rewrite K in K0;injection K0 as<-;rewrite N in N0;injection N0 as<-;rewrite O in O0;injection O0 as<-.
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj End Lim)))))).
Qed.
Lemma Y14 {F}(s t:state 64 F)p r low:
arena_check Ybca p=true ->mapped s ->YaJ low(globals s) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->YaJ low(globals t).
Proof.
intros Check M Floor Run[->|(v& ->)];eapply(YpB _(YsE low)_(Ybcb low)p Check s t _ M Floor Run);exact Logic.I.
Qed.
Lemma Ybce {F}(s t:state 64 F)p r keys nodes order cap:
arena_check Ybca p=true ->mapped s ->Ybcc s keys nodes order cap ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->Ybcc t keys nodes order cap.
Proof. intros Check M(Ak&An&Ao&Bound)Run Ok;exact(conj Ak(conj An(conj Ao(Y14 s t p r _ Check M Bound Run Ok)))). Qed.
End QlA.

Module QsS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QlA QlV.
Definition warm_sender:=Call(Some(None,None))(strlit "htab_set")[loc "aa";loc "sender";Const(n2w 1)].
Definition Y37:=match Y8b with Seq _(DecCall _ _ _ _(Seq _(Seq _ cont)))=>cont|_=>panLang.Skip end.
Definition Ybcf:=match Y8b with Seq _ c=>c|_=>panLang.Skip end.
Definition Ybcg:=Store(increment(strlit "m")(n2w 56))(panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w 160))).
Example address_constructor_syntax:Y8b=Seq Ybcg Ybcf/\
Ybcf=DecCall(strlit "aa")One(strlit "htab_new")[Const(n2w 20);Const(n2w 64)](Seq panLang.Skip(Seq warm_sender Y37)).
Proof. split;reflexivity. Qed.
Lemma Ybch:arena_check Ybca(Yh guestFn_htab_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybci args:arena_check Ybca(Call(Some(None,None))(strlit "htab_set")args)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ybcj {F}(s:state 64 F) (m:word 64):=exists tab keys nodes order,
Ya s(strlit "aa")tab/\w2n m+176<=w2n tab/\ YvD s tab keys nodes order 20 24 64(n2w 1)(n2w 2) /\Ybcc s keys nodes order 64.


Local Opaque Yi guestAst evaluate.
Lemma Ybck {F}(s t:state 64 F)tab keys nodes order m:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->
fresh_layout s tab keys nodes order(n2w 0)20 24 64(n2w 1) ->Yd6 s tab ->Ybcc s keys nodes order 64 ->
evaluate(warm_sender,s)=(None,t) ->Ybcj t m/\Yj t m 40=Yj s m 40.
Proof.
intros M Aa Low(Lay&H)Empty Back Run;pose proof(Ybce s t warm_sender None keys nodes order 64(Ybci _)M Back Run(or_introl eq_refl))as BackT;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa in Args;destruct(FLOOKUP(locals s)(strlit "sender"));[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbWh en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body)as(_&Ready).
split;[exists tab,keys,nodes,order;split;[exact Aa|split;[exact Low|exact(conj(YbcU mid tab keys nodes order 20 24 64 ltac:(lia)Ready)BackT)]]|].
apply(YbcK en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body).
left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
Qed.
Definition Ybcl(p:prog 64):=match p with
|Seq panLang.Skip(Seq(Assign Local _ _) (Seq(While(Cmp Less _(Const w)) (Seq(Call _ f _)_))_))=>bool_decide(w=n2w 18)&&bool_decide(f=strlit "htab_set")
|_=>false end.
Definition sender_path:=[seq_second;binding_tail;seq_second;seq_second].
Example sender_path_checked:unique_route sender_path Ybcl Y8b Y37.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QsS.

Module QqZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Definition YDa:=strlit "precompile_addrs".
Definition setter_family:=Ydr(List.map strlit["htab_set";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"memcpy";"memeq";"alloc";"trap_with"]).
Example protected_precompiles:forallb(entry_ok YDa setter_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y4j(e:exp 64):=Call(Some(None,None))(strlit "htab_set")[loc "aa";e;Const(n2w 1)].
Import QlA.
Definition Ybcm {F}(s:state 64 F)tab keys nodes order j:=exists pos next,
Ybcc s keys nodes order 64/\YvD s tab keys nodes order 20 24 64 pos next/\0<w2n next<=2+2*j/\w2n pos<=1+j/\w2n next=2*w2n pos.
Lemma Ybcn {F}(s t:state 64 F)tab keys nodes order m j e key:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Ybcm s tab keys nodes order j ->
eval s e=Some(ValWord key) ->w2n key+27<=w2n tab ->
evaluate(Y4j e,s)=(None,t) ->Ybcm t tab keys nodes order(j+1) /\Yj t m 40=Yj s m 40/\
locals t=locals s/\FLOOKUP(globals t)YDa=FLOOKUP(globals s)YDa.
Proof.
intros M Aa Low J(pos&next&Back&Ready&Positive&Slots)K Sep E.
pose proof(Ybce s t(Y4j e)None keys nodes order 64(Ybci _)M Back E(or_introl eq_refl))as Bt.
pose proof(Yap _ _ protected_precompiles(Y4j e,s) (proj1 M)eq_refl _ _ E)as Global.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Query:YzG tab order 64 key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
pose proof(YbcE en mid tab keys nodes order pos 20 24 64 next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Out.
split.
- destruct Out as[Unchanged|Inserted].
+exists pos,next;split;[exact Bt|];split;[exact Unchanged|lia].
+exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Bt|];split;[exact Inserted|].
rewrite !Yq by(change(dimword 64)with 18446744073709551616;try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);lia.
- split;[|split;[reflexivity|exact Global]].
apply(YbcT en mid tab keys nodes order pos 20 24 64 next _ key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QqZ.

Module QvE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU.
Definition YuQ:=strlit "i".
Definition Ybco:=Op asm.Add[Var Global YDa;Panop Mul[Var Local YuQ;Const(n2w 20)]]:exp 64.
Definition Ybcp:=Assign Local YuQ(increment YuQ(n2w 1)):prog 64.
Definition Ybcq:=Seq(Y4j Ybco)Ybcp.
Definition Ybcr:=Cmp Less(Var Local YuQ)(Const(n2w 18)):exp 64.
Definition warm_loop:=While Ybcr Ybcq.
Definition YPY:=match Y37 with Seq _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Example warming_commands:Y37=Seq panLang.Skip(Seq(Assign Local YuQ(Const(n2w 0)))(Seq warm_loop YPY)).
Proof. reflexivity. Qed.
Lemma Ybcs {F}(s t:state 64 F)tab keys nodes order m base j:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Ybcm s tab keys nodes order j ->
FLOOKUP(globals s)YDa=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s YuQ(n2w j) ->
evaluate(Ybcq,s)=(None,t) ->
Ya t YuQ(n2w(j+1)) /\Ya t(strlit "aa")tab/\Ybcm t tab keys nodes order(j+1) /\Yj t m 40=Yj s m 40/\FLOOKUP(globals t)YDa=Some(ValWord base).
Proof.
intros M Aa Low J Ready Ptr Space I Run;rewrite evaluate_eqn in Run;cbn[Ybcq evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y4j Ybco,s))as[[r|]u]eqn:Insert in Run;[discriminate|].
assert(Key:eval s Ybco=Some(ValWord(base+n2w(j*20))%w)).
{ cbn[Ybco eval extra.OPT_MMAP];rewrite Ptr,I.
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(Fit:w2n(base+n2w(j*20))%w+27<=w2n tab)by(rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
destruct(Ybcn s u tab keys nodes order m j Ybco _ M Aa Low J Ready Key Fit Insert)as(A&G&L&P).
assert(Iu:Ya u YuQ(n2w j))by(unfold Ya;rewrite L;exact I).
rewrite evaluate_eqn in Run;cbn[Ybcp evaluate_body]in Run;rewrite(Ybd u YuQ _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split].
- apply Yat;[discriminate|unfold Ya;rewrite L;exact Aa].
- split;[exact A|split;[exact G|exact(eq_trans P Ptr)]].
Qed.
Theorem Ybct {F}(s t:state 64 F)tab keys nodes order m base j:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<=18 ->Ybcm s tab keys nodes order j ->
FLOOKUP(globals s)YDa=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s YuQ(n2w j) ->
evaluate(warm_loop,s)=(None,t) ->Yj t m 40=Yj s m 40.
Proof.
remember(18-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Aa Low Range Ready Ptr Space I Run.
rewrite evaluate_eqn in Run;cbn[warm_loop evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ybcr)as[[[w]| | ]|]eqn:Guard in Run;try discriminate.
destruct(negb _)eqn:On in Run;[|injection Run as<-;reflexivity].
assert(J:j<18).
{ destruct(N.eq_dec j 18)as[->|Ne];[|lia].
cbn[Ybcr eval]in Guard;rewrite I in Guard;change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(Ybcq,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfQ Ybcq eq_refl(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(Ybcs(dec_clock s)u tab keys nodes order m base j M Aa Low J Ready Ptr Space I Step)as(Iu&Au&R&Gas&P).
transitivity(Yj u m 40);[exact(IH(18-(j+1))ltac:(lia) (j+1)u eq_refl(YQ _ _ _ _ Step M)Au Low ltac:(lia)R P Space Iu Run)|exact Gas].
Qed.
End QvE.

Module QMm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax.
Section Observer.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YTD root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(YaG observe writer_family)(functions guestAst)=true.
Theorem Ybcu:Ygd start ->YhI root=true ->
forall p s,reached root start p s ->observe p=true ->lower<=clock s ->Ygd s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:(YhI p=true/\(lower<=clock s ->Ygd s)) \/(excludes_site observe writer_family p=true)).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(Yb2S _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbL1 root start lower Code Base Releases _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(Yeq observe writer_family Table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+right;exact(YC7 observe writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT observe writer_family Table p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Observer.
Definition Ybcv(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example output_allocation_exclusion:forallb(YaG Ybcv writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_init_exclusion:forallb(YaG Ybcv Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybcw {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ybcv p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT Ybcv Yje output_init_exclusion YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel Ybcv output_allocation_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Import SourceSemantics.
Import Qa7 QY Qaa.
Import HostMemory.
Local Transparent Yi.
Local Opaque guestAst evaluate.
End QMm.

Module Qq2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import Qp8 Qbl Qgq QqZ QsS.
Fixpoint init_spine(mark:prog 64->bool)(allow:funname->bool)(n:nat)(p:prog 64):bool:=
match n with O=>true|S k=>match p with Seq a b=>negb(mark p) &&excludes_site mark allow a&&init_spine mark allow k b|_=>false end end.
Lemma Ybcx {F} mark allow n p(s:state 64 F)q t:
forallb(YaG mark allow)(functions guestAst)=true ->code s=Yi ->
init_spine mark allow n p=true ->mark q=true ->reached p s q t ->
exists u,evaluate(fst(split_sequence n p),s)=(None,u) /\reached(snd(split_sequence n p))u q t.
Proof.
intros Closed;revert p s;induction n as[|n IH];intros p s C Checked Mark Visit.
- exists s;split;[rewrite evaluate_eqn;reflexivity|exact Visit].
- destruct p;cbn[init_spine]in Checked;try discriminate Checked.
apply andb_true_iff in Checked as(Pair&Next);apply andb_true_iff in Pair as(Off&Left).
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(r&v&Edge&More)];[rewrite Mark in Off;discriminate|].
inversion Edge;subst.
+pose proof(YaT _ _ Closed _ _ _ _ C Left More);congruence.
+lazymatch goal with E:evaluate(p1,s)=(None,?mid) |- _=>pose proof E as First;destruct(IH _ mid(eq_trans(evaluate_code_invariant _ _ _ _ E)C)Next Mark More)as(u&Bind&Path)end.
cbn[split_sequence];lazymatch type of Bind with evaluate(fst(split_sequence _ ?tail),_)=_=>destruct(split_sequence n tail)as[a b]eqn:Parts in*end;cbn[fst snd]in*;exists u;split;[|exact Path].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,First;exact Bind.
Qed.
Definition YPk:=Ydr YaiA.
Definition YCJ:=snd(split_sequence 14 Yo7).
Definition YDY(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "fork_init")).
Example fork_site_checked:
forallb(YaG Ybcl YPk)(functions guestAst)=true/\init_spine Ybcl YPk 14 Yo7=true/\
forallb(entry_ok YDa YDY)(functions guestAst)=true/\keeps_key YDa YDY YCJ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qau.
End Qq2.

Module QaCo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 Qcb QaS Qgh ProtectedGlobal Qdo Qys.
Definition YAe:=Yh guestFn_fork_init.
Definition Ybcy:=fst(split_sequence 2 YAe).
Definition Ybcz:=Call(Some(Some(Global,YDa),None))(strlit "alloc")[Panop Mul[Const(n2w 18);Const(n2w 20)]]:prog 64.
Definition Ybd0:=snd(split_sequence 3 YAe).
Definition Ybd1:=fold_left Yqa(map strlit["bswap64";"st_be32";"st_be64";"addr_from_words"])Yb6Z.
Lemma Ybd2 {F} low:@Yso(YaJ low)F Ybd1.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)_ _(YbJD low)). Qed.
Example fork_effects:arena_check Ybd1 Ybcy=true/\arena_check Ybd1 Ybd0=true/\keeps_key YDa YDY Ybd0=true/\falls_through Ybcy=true/\snd(split_sequence 2 YAe)=Seq Ybcz Ybd0.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybd3 {F}(s:state 64 F):=exists base,FLOOKUP(globals s)YDa=Some(ValWord base) /\YaJ(w2n base+360)(globals s).
Theorem Ybd4 {F}(s t:state 64 F)ret:mapped s ->YaJ 0(globals s) ->
evaluate(YAe,s)=(Some(panSem.Return ret),t) ->Ybd3 t.
Proof.
intros M Floor Run;rewrite(Ya0i 2 YAe s)in Run;change(evaluate(Seq Ybcy(snd(split_sequence 2 YAe)),s)=(Some(panSem.Return ret),t))in Run.
destruct fork_effects as(P&Suf&Safe&Flow&Shape);rewrite Shape in Run.
destruct(YaD _ _ _ _ _ Flow Run)as(u&Before&Rest).
destruct(YaD Ybcz Ybd0 u t ret eq_refl Rest)as(v&Alloc&Tail).
destruct(YpB _(YsE 0)_(Ybd2 0)_ P s u None M Floor Before Logic.I)as(base&Hp&_&Limit).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Before M).
assert(A:evaluate(Ylk YDa 360,u)=(None,v)).
{ rewrite evaluate_eqn in Alloc|-*;exact Alloc. }
destruct(Ysj u v YDa 360 base(proj1 Mu)Hp Limit ltac:(reflexivity)A)as(Room&End&_&G).
assert(Ptr:FLOOKUP(globals v)YDa=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(FloorV:YaJ(w2n base+360)(globals v)).
{ exists(Yab base(n2w 360));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|auto]. }
assert(Mv:mapped v)by exact(YQ _ _ _ _ Alloc Mu).
exists base;split;[rewrite(Yap _ _(proj1(proj2(proj2 fork_site_checked)))(Ybd0,v) (proj1 Mv)Safe _ _ Tail);exact Ptr|].
exact(YpB _(YsE _)_(Ybd2 _)_ Suf v t _ Mv FloorV Tail Logic.I).
Qed.
End QaCo.

Module QaCp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 Qcb QaS Qgh ProtectedGlobal Qdo Qys.
Import QaCo QjX Qvt Qyi.
Definition Ybd5:=fst(split_sequence 12 YbKj).
Definition Y48:prog 64:=Call(Some(None,None))(strlit "fork_init")[].
Example fork_call_position:snd(split_sequence 12 YbKj)=Seq Y48 panLang.Skip/\arena_check Yy0 Ybd5=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem Ybd6 {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(Ya1X,s)=(None,t) ->Ybd3 t.
Proof.
intros M Base Run;change(evaluate(Seq YfX YbKj,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(YfX,s))as[[stop|]u]eqn:First in Run;[discriminate|].
pose proof(YxV s u M Base First)as Init;pose proof(YQ _ _ _ _ First M)as Mu.
rewrite(Ya0i 12 YbKj u)in Run;change(evaluate(Seq Ybd5(Seq Y48 panLang.Skip),u)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(Ybd5,u))as[[stop|]v]eqn:Initializers in Run;[discriminate|].
destruct(YvZ Yy0 YIj _(proj2 fork_call_position)u v None Mu Init Initializers Logic.I)as(hp&fp&sp&Ptr&Ord).
pose proof(YQ _ _ _ _ Initializers Mu)as Mv.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(Y48,v))as[[stop|]z]eqn:Fork in Run;[discriminate|].
rewrite evaluate_eqn in Run;injection Run as<-.
destruct(YbC _ _ _ _ _ Fork Logic.I)as(vs&p&ls&rt&ret&mid&A&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([], (YAe,One)))by(vm_compute;reflexivity).
pose proof(Yai v _ _ _ _ _ _ _ _(proj1 Mv)Fn L)as ->.
change(Ybd3 mid);apply(Ybd4(set_locals ls(dec_clock v))mid ret Mv);[|exact Body].
exists hp;split;[exact(proj1 Ptr)|change(0<=w2n hp<=scratchStart);unfold YbI in Ord;lia].
Qed.
End QaCp.

Module Qdx.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv Qcs Qqh Qao QiY QaM.
Section Property.
Variable property:option(panSem.v 64)->Prop.
Definition YjA {F}(s:state 64 F):=property(FLOOKUP(globals s)(strlit "heap_ptr")).
Definition Ybd7 {F} lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
Y7e r ->lower<=clock t ->YjA s ->YjA t.
Definition Ybd8 {F} lower p(s:state 64 F):=forall q u,child_run p s q u ->Ybd7 lower q u.
Lemma Ybd9 {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
YjA s ->YjA t.
Proof. unfold YjA;intros ->;trivial. Qed.
Lemma YbdA {F} kind k v(s:state 64 F):Yayz(strlit "heap_ptr")(Some(kind,k))=true ->
YjA s ->YjA(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn[Yayz];intro Ne;apply bool_decide_spec in Ne.
apply Ybd9;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate Yi YjA.
Theorem YbdB {F} lower kind f args(s:state 64 F):
YhI(Call kind f args)=true ->Ybd8 lower(Call kind f args)s ->
Ybd7 lower(Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(called_run kind _ _ _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
destruct kind as[[[[k key]|]h]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
apply YbdA;[unfold YhI in Q;change((true&& (Yayz(strlit "heap_ptr")(Some(k,key)) &&match h with Some(_,(_,b0))=>YhI b0|None=>true end))%bool=true)in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:H in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem YbdC {F} lower key shape f args q(s:state 64 F):
Ybd8 lower(DecCall key shape f args q)s ->Ybd7 lower(DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(bound_run key shape _ _ q _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Child I Lower Range)].
destruct(_&&_)%bool eqn:H;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[res z]eqn:Tail;injection E as<- <-.
refine(Children _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T)_ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail)as Bound;change(clock z<=clock u)in Bound.
change(lower<=clock z)in Lower;lia.
Qed.
Local Opaque Yi evaluate.
Lemma YbdD {F} lower p(s:state 64 F):
code s=Yi ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->Ybd7 lower p s.
Proof. intros C Q r t E _ _;apply Ybd9;exact(Yap _ _(Yb2C _) (p,s)C Q _ _ E). Qed.
Theorem YbdE {F} lower p(s:state 64 F):
code s=Yi ->YhI p=true ->Ybd8 lower p s ->Ybd7 lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply YbdD;[exact C|exact Q]|apply YbdB;assumption|apply YbdC;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+injection E as<- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Body I Low Range)].
all:refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

End Property.
End Qdx.

Module QcG.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax.
Definition heap_observer(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yb21).
Example observer_table:forallb(YaG heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f Yb21 ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yi.
Import Qdx.
Section ReachProperty.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N)(property:option(panSem.v 64)->Prop).
Hypothesis Code:code start=Yi.
Hypothesis ApplyWriter:forall p s q u,reached root start p s ->Yb2P p s q u ->Ybd7 property lower q u.
Theorem YbdF x:reached root start(fst x)(snd x) ->YhI(fst x)=true ->Ybd7 property lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YP _ _ Code _ _ Site)as CurrentCode;apply(YbdE property lower p s CurrentCode Normal).
intros q u Edge;destruct(Yb2S p s q u Edge CurrentCode Normal)as[Safe|W].
- exact(IH(q,u)(YL9 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(ApplyWriter _ _ _ _ Site W).
Qed.
Let Valid p(s:state 64 F):=YhI p=true/\(lower<=clock s ->YjA property s).
Variable observer:prog 64->bool.
Hypothesis Table:forallb(YaG observer writer_family)(functions guestAst)=true.
Let Closed p:=excludes_site observer writer_family p=true.
Lemma YbdG p s q u:reached root start p s ->YhI p=true ->child_run p s q u ->
Ybd7 property lower q u.
Proof.
intros Site Pure Edge;destruct(Yb2S p s q u Edge(YP _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YbdF(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(ApplyWriter p s q u Site Writer).
Qed.
Lemma YbdH p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->YjA property u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YAD _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YbdG _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbdG _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbdG _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbdG _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YbdI:YjA property start ->YhI root=true ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->YjA property s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(Yb2S _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbdH _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(Yeq observer writer_family Table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+right;exact(YC7 observer writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT observer writer_family Table p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End ReachProperty.
End QcG.

Module QcY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qav.
Open Scope N_scope.

Import Qdy Qae Qr4 QbJ Qlm Qla QbN QJ.
Local Opaque evaluate Yi.
Import Qcv Qdx Qor Qcs QaS.
Definition Yks low(value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n Yz.
Lemma YbdJ {F} low(s t:state 64 F)w v:Ya s(strlit "m")w ->
low<=w2n w<=w2n Yz ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->YjA(Yks low)t.
Proof.
intros W B R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma YbdK {F} low(s t:state 64 F)f ps p rt tag v:
List.In f Yb21 ->FLOOKUP Yi f=Some(ps,(p,rt)) ->code s=Yi ->YjA(Yks low)s ->
evaluate(p,s)=(Some(Exception tag v),t) ->YjA(Yks low)t.
Proof.
intros In Decl C(hp&Ptr&Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yaz9)by(cbv[Yb21 Yaz9 List.map List.In]in*;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold YazA in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(Yaz8 _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma YbdL {F} low lower f args b ls sh(s:state 64 F):
List.In f Yb21 ->f<>strlit "mem_init" ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n Yz) ->
Ybd7(Yks low)lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(Yb2K body false(Yb2L f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn[Yb21 List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];[contradiction| |].
+assert(A:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ A Lookup)as(n&_&Arg& ->).
destruct(YdT(set_locals ls s)t n v C Arg E)as(hp&P&Room&Fit&_&_&G).
destruct Range as(w&Ptr&Below&Upper);rewrite P in Ptr;injection Ptr as ->.
exists(Yab w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
+destruct(Yd1 _ _ _ _ _ _ _ _ YafI Lookup)as(w&_&W& ->).
refine(YbdJ low(set_locals ls s)t w v W(Marks _ eq_refl w W)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(YbdK low(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End QcY.

Module Ql3.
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
Import Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu QaM QcY Qdx QcG Qor Qao QiY Qax Qav.
Import Parameters.
Import Qcs QbJ Qae.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition YbdM lower:=forall p s args b ls sh w,
reached root start p s ->Yb2F p args ->lower<=clock s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n Yz.
Definition YbdN lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->YjA(Yks low)s.
Lemma YbdO lower:code start=Yi ->YjS[]root=true ->
YbdN(lower+1) ->YbdM lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Yb1m root start(clock s)(ValWord w)).
{ destruct p;cbn[Yb2F]in Release;try contradiction;destruct Release as[-> ->].
- eapply Yb1y;eassumption.
- eapply Yb1z;eassumption. }
destruct Old as(st&k&mark_shape&tail&Earlier&Before&Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia))as(hp&P&Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem YbdP:
code start=Yi ->YjS[]root=true ->
(forall lower,YbdM lower ->YbdN lower) ->
YbdM 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->YbdM lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(YaE _ _ _ _ Site);lia.
- apply(YbdO lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
Hypothesis Code:code start=Yi.
Hypothesis NoInit:forall p s args,reached root start p s ->YN p(strlit "mem_init")args ->False.
Lemma YZL lower(Saved:YbdM lower)p s q u:
reached root start p s ->Yb2P p s q u ->Ybd7(Yks low)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here& (vs&Args&L&Clock) & ->).
pose proof(YP _ _ Code _ _ Site)as C;pose proof L as Lookup;rewrite C in Lookup.
refine(YbdL low lower f vs q ls sh(dec_clock s)In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low ->w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+destruct p;exact Here.
+change(lower<=clock s-1)in Low;lia.
+exists vs;auto.
Qed.
Theorem Ym9 observer:
forallb(YaG observer writer_family)(functions guestAst)=true ->
YjS[]root=true ->YhI root=true ->YjA(Yks low)start ->
forall p s,reached root start p s ->observer p=true ->YjA(Yks low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:YbdM 0).
{ apply(YbdP Code Marks);intros lower Old k sh tail s Site Bound.
exact(YbdI root start lower(Yks low)Code(YZL lower Old)
heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity)Bound). }
intros p s Site Mark;exact(YbdI root start 0(Yks low)Code
(YZL 0 Saved)observer Table Init Pure p s Site Mark(N.le_0_l _)).
Qed.
End Floor.
End Ql3.

Module Qft.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qao Qax QaM QbN Qla Qlm Qcs Qqh QcG Ql3 Qdx QcY Qcv Qdn Qq2 Qk2 QsS Qah.
Import string.
Open Scope N_scope.
Definition output_body:=match YCJ with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition address_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition YlQ:=invokes_name(strlit "mem_init").
Example output_floor_checks:
YCJ=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body/\
forallb(YaG YlQ YDY)(functions guestAst)=true/\
excludes_site YlQ YDY output_body=true/\
YjS[]output_body=true/\YhI output_body=true/\
forallb(YaG address_mark writer_family)(functions guestAst)=true/\
forallb(YaG address_mark YPk)(functions guestAst)=true/\
init_spine address_mark YPk 14 Qp8.Yo7=true/\
address_mark Ybcf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YbdQ {F} low(u s:state 64 F):
code u=Yi ->YjA(Yks low)u ->
reached output_body u Ybcf s ->YjA(Yks low)s.
Proof.
destruct output_floor_checks as(_&Closed&Ex&Marks&Pure&Table&_&_&Site).
intros C Init Path;refine(Ym9 output_body u low C _ address_mark Table Marks Pure Init _ _ Path Site).
intros p st args At Here;pose proof(YaT _ _ Closed _ _ _ _ C Ex At)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
End Qft.

Module QaCq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 Qcb QaS Qgh ProtectedGlobal Qdo.
Import QaCo QjX Qvt Qyi QaCp Qft Ql3 QcY Qdx QcG QiY Qcv Qax Qau QbJ Qys Qab Qbl.
Local Opaque YCJ output_body Ybcf.
Lemma YbdR {F}(s t:state 64 F)body ls rt ret low:
code s=Yi ->YaJ low(globals s) ->
QJ.entry_call s(strlit "alloc")[Const(n2w 256)]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YaJ(low+256)(globals t).
Proof.
intros C(hp&P&L&H) (vs&Args&Lookup&_)E;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite C in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ Yew Lookup)as(n&Ns&Word& ->).
injection Ns as Eq;subst n.
destruct(YdT(set_locals ls(dec_clock s))t _ ret C Word E)as(p&B&Room&Fit&_&_&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in B;rewrite P in B;injection B as<-.
specialize(Room H);change(w2n hp+256<=w2n(Yab hp(n2w 256)))in Room.
eexists;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
Qed.
Lemma YbdS {F}(s t:state 64 F)low:
code s=Yi ->YaJ low(globals s) ->reached YCJ s Ybcf t ->
YaJ(low+256)(globals t).
Proof.
intros C Floor Path;destruct output_floor_checks as(Shape&_&_&_&_&Table&_&_&Mark).
rewrite Shape in Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&u&Edge&More)].
- assert(Off:address_mark(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body)=false)by reflexivity;congruence.
- inversion Edge;subst.
+lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq address_mark writer_family Table _ _ _ _ _ _ C E ltac:(reflexivity))as Ex end.
pose proof(YaT _ _ Table q(set_locals ls(dec_clock s))_ _ C Ex More);congruence.
+lazymatch goal with B:evaluate(_,_)=(Some(panSem.Return _),?z),E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(YbdR s z _ _ _ _ low C Floor E B)as Grow;
lazymatch type of More with reached _ ?st _ _=>refine(YbdQ(low+256)st t(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Grow More)end end.
Qed.
Theorem YbdT {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Yo7 s Ybcf t ->
exists base,FLOOKUP(globals t)YDa=Some(ValWord base) /\YaJ(w2n base+360+256)(globals t).
Proof.
intros M Base Visit;destruct output_floor_checks as(_&_&_&_&_&_&Table&Spine&Mark).
destruct(Ybcx _ _ 14 Yo7 s Ybcf t Table(proj1 M)Spine Mark Visit)as(u&E&Path).
destruct(Ybd6 s u M Base E)as(base&Ptr&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)(proj1 M))as C.
destruct fork_site_checked as(_&_&Safe&Post);exists base;split.
- rewrite(proj2(Yak _ _ Safe _ _ _ _ C Post Path));exact Ptr.
- exact(YbdS u t _ C Floor Path).
Qed.
Theorem YbdU {F}(start t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Ybcf t ->
exists base,FLOOKUP(globals t)YDa=Some(ValWord base) /\YaJ(w2n base+360+256)(globals t).
Proof.
intros M Base Path;pose proof(proj1 M)as C;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(b&main&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
exact(YbdT(set_locals ls(dec_clock start))t M Base More).
Qed.
End QaCq.

Module QwM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM.
Local Opaque Yi guestAst evaluate.
Theorem YbdV {F} mark fn body arg sites(start en:state 64 F)msg:
YbRp mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->Ya en(strlit "msg")msg ->
exists p s,clock en<clock s/\List.In p sites/\reached QG.entry_call start p s/\Ya s arg msg/\Yy en=Yy s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R Ptr.
destruct(Yf8 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRl in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc5 _ _ _ _ _ C At Marked)as Member;change(List.In p(YTH fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate].
unfold Ya in Ptr;cbn[set_locals locals]in Ptr;change(Some v=Some(ValWord msg))in Ptr;injection Ptr as ->.
exists p,s;split;[change(clock s-1<clock s);lia|auto].
Qed.
Theorem YbdW {F}(start x:state 64 F)msg:code start=Yi ->
reached QG.entry_call start root_open x ->Ya x(strlit "msg")msg ->
exists en,clock x=clock en/\reached QG.entry_call start Ych en/\Ya en(strlit "msg")msg/\Yy x=Yy en.
Proof.
intros C Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(Yki _ _ _ _ _ A C Site eq_refl)as(s1&At1&E1).
destruct(Yki _ _ _ _ _ B C At1 eq_refl)as(s2&At2&E2).
destruct(Yki _ _ _ _ _ D C At2 eq_refl)as(s3&At3&E3).
destruct(Yki _ _ _ _ _ G C At3 eq_refl)as(en&At&E).
change(child_run(Seq YbQO YbQM)en YbQM s3)in E.
inversion E;subst;match goal with R:evaluate(YbQO,_)=(None,_) |- _=>apply YbQS in R;subst end.
unfold YbQM in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQL in E2;inversion E2;subst;unfold YbQK in E1;inversion E1;subst.
exists en;split;[reflexivity|];split;[exact At|split;[|reflexivity]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem YbdX {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycg x ->exists s z,clock x<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf8 _ _ _ D P QG.entry_call start x Ycg Code eq_refl eq_refl X eq_refl)
as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Edge)as T1.
apply YbMz in Mark;subst p;unfold YbMq in Edge;inversion Edge;subst.
destruct(Yf8 _ _ _ D1 P1 QG.entry_call start z YbMq Code eq_refl eq_refl At eq_refl)
as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Step)as T2.
apply YbN0 in Mark;subst p.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMr in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Ye9 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf8 _ _ _ D2 P2 QG.entry_call start v YbMr Code eq_refl eq_refl R eq_refl)
as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Before)as T3.
apply YbN1 in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|auto].
Qed.


Theorem YbdY {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start prepared s ->exists x u en z ret,clock s<=clock x/\
reached QG.entry_call start root_open x/\
reached QG.entry_call start(Yh guestFn_frame_open)en/\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
Ya en(strlit "kind")(n2w 0) /\ (exists msg,Ya en(strlit "msg")msg/\Ya x(strlit "msg")msg) /\Yy en=Yy x/\ Yy u=Yy z/\
reached QG.entry_call start after_open_site u/\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A&B&D).
destruct(Yki _ _ _ _ _ A C R eq_refl)as(u&Ready&Step);pose proof(YAD _ _ _ _ Step)as T1;unfold after_open_site in Step;inversion Step;subst.
destruct(Yki _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);pose proof(YAD _ _ _ _ Next)as T2;unfold YPG in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yki _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YAD _ _ _ _ Call)as T3.
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye9 msg(eq_sym Sh))as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|];split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End QwM.

Module Q17.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QlR QcS Qa7 Qdn QaY QeB Qdi Qbx Q5L Qhu.
Definition YbdZ:=match split_launch launch_tail with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Ybda(p:prog 64):=match p with Dec k One(Op asm.Sub[Const w;RField 0 _])_=>bool_decide(k=strlit "regular_budget")&&bool_decide(w=n2w 16777216)|_=>false end.
Definition validated_tail:=match YaeM with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Ybdb:=spine_route Ybda YaeM.
Definition Ybdc:=spine_route Ybda validated_tail.
Definition Ybdd:=Yads Y8b.
Definition Ybde:=match YbdZ with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Ybdf:=match Ybde with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.






Example validation_budget_checked:unique_route Ybdb Ybda YaeM YbdZ/\slot_route(strlit "intrinsic")Ybdc validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma Ybdg:unique_route Ybdc Ybda validated_tail YbdZ.
Proof. exact(proj2(proj1 validation_budget_checked)). Qed.
End Q17.

Module QaCr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeJ Q22 Qat QaE Qa7 QaN Qbr Qch Qbu Qc5 QbX QN QT QJ QY QU Qak Qag.
Open Scope N_scope.

Definition Ybdh:=before_mark Ym0 Y8b.









Local Opaque evaluate Yi Y8b Yeu Yh.
Local Lemma single_binding table(fn key:mlstring) (body:prog 64) (m:word 64)pc ls rt:
FLOOKUP table fn=Some([(key,One)],(body,One)) ->
lookup_code table fn[ValWord m]=Some(pc,(ls,rt)) ->
pc=body/\FLOOKUP ls key=Some(ValWord m).
Proof.
intros D;unfold lookup_code;rewrite D;cbn[List.length];destruct(_&&_)%bool;
[intros[= <- <- <-];split;[reflexivity|change(FLOOKUP(FEMPTY|+ (key,ValWord m))key=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]|discriminate].
Qed.
End QaCr.

Module QaCs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa Qc5 QaN Qag QcI QlR QcS Qa7 Qdn QaY QeB Qdi Qbx Q5L Qhu Q17 QbD.
Import lemmas.
Lemma Ybdi {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YbdZ s ->
exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMp regular floor) /\w2n regular<=16777216.
Proof.
intros C At;pose proof(proj1 validation_budget_checked)as Plan.
destruct(YeF _ _ _ _ _ _ Plan C At)as(pre&R&Steps).
change(follows_route(binding_tail::Ybdc)YaeM pre YbdZ s)in Steps.
destruct Steps as(q&u& [= <-] &Edge&More).
assert(Cp:code pre=Yi)by exact(YP _ _ C _ _ R).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ Plan Cp Edge)as(pc&ls&rt&value&z&Enter&B& ->).
destruct Enter as(vs&A&L&_).
assert(Fn:FLOOKUP Yi(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(Yh guestFn_validate_transaction,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cp Fn L)as ->.
destruct(YaMq(set_locals ls(dec_clock pre))_ _ Cp B)as(gas&reg&floor&_& -> &_&Cap&_).
exists reg,floor;split;[|lia].
lazymatch type of More with follows_route _ _ ?st _ _=>set(cv:=st)in More end.
rewrite(Yl6 _ _ _ _(strlit "intrinsic")cv s Ybdg(proj2 validation_budget_checked) (eq_trans(evaluate_code_invariant _ _ _ _ B)Cp)More).
unfold cv;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaCs.

Module QaCt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM.
Local Opaque guestAst Yi evaluate.
Import QxO QEW QxI Qaf QAr Qdi.
Definition Ybdj(p:prog 64):=match p with DecCall k One f[]_=>bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")|_=>false end.
End QaCt.

Module Qud.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC QaM QwM Q17 Qzt QaCr QaCs Qpy.
Local Opaque Yi guestAst evaluate Yhm creation_body Ye1.
Lemma YMo {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->clock t<=clock s.
Proof. intro R;exact(YaE _ _ _ _(YdO _ _ _ _ _ R)). Qed.
Lemma Ybdk {F}(start last:state 64 F)msg:
code start=Yi ->reached QG.entry_call start Yhe last ->Ya last(strlit "m")msg ->
(forall s,reached QG.entry_call start YbSK s ->clock last<=clock s ->mapped s/\Y8 s) ->
YWV last msg/\Yj last msg 40=panSem.Word(n2w 30000000).
Proof.
intros C Site M Source;destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
destruct(Source en At(YMo _ _ _ _ _ Steps))as(Map&Arena);rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;
destruct(YbSA st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Fact:YbSN false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|discriminate]]]).
destruct(YbSX entry last m Fact Rest)as(_&Ml&R&G).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;specialize(G eq_refl);split;[apply YbS9;[exact R|unfold Ybi;rewrite G;vm_compute;discriminate]|exact G].
Qed.
Lemma Ybdl {F}(start s:state 64 F)msg:mapped start ->
(forall en,reached QG.entry_call start YYs en ->clock s<=clock en ->Y8 en) ->
reached QG.entry_call start YcS s ->Ya s(strlit "m")msg ->Ypq s msg.
Proof.
intros Map Source Site Msg;destruct(YeF _ _ _ _ _ _ transaction_constructor_route(proj1 Map)Site)as(en&At&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
assert(Me:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ At)|rewrite(YbD _ _ _ _ At);exact(proj2 Map)]).
change(follows_route(binding_tail::YbVl)YYs en YcS s)in Steps.
destruct Steps as(q&u& [= <-] &Edge&Tail).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ transaction_constructor_route(proj1 Me)Edge)as(pc&ls&rt&val&z&Enter&B& ->).
destruct Enter as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
destruct(YbSA(set_locals ls(dec_clock en))z val(proj1 Me)(Source en At Earlier)B)as(m& -> &hp&fp&sp&Ptr&Ord&Below).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
assert(Mb:mapped bound)by exact(YQ _ _ _ _ B Me).
destruct priced_heap_prefix as(AC&HC&SC&LC).
pose proof(Yl6 _ _ _ _(strlit "m")bound s YbVp LC(proj1 Mb)Tail)as LocalM.
unfold Ya in Msg;rewrite LocalM in Msg;unfold bound in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg;injection Msg as ->.
pose proof(Ytx _ _ _ _ _ bound s YbVp SC(proj1 Mb)Tail)as Path.
assert(Ab:Y8 bound)by(exists hp,fp,sp;split;[exact Ptr|exact Ord]).
destruct(YbCb _ _ _ _ _ _ YbVo Path AC Mb Ab)as(hp2&fp2&sp2&P2&O2).
destruct(YfH _ _ _ _ _ Path)as(last&E&Same);change(evaluate(YbVm,bound)=(None,last))in E.
set(low:=w2n msg+176).
assert(Low:YaJ low(globals bound))by(exists hp;split;[exact(proj1 Ptr)|change(low<=w2n hp<=scratchStart);unfold YbI in Ord;lia]).
destruct(YpB _(YsE low)_(YbVj low)_ HC bound last None Mb Low E Logic.I)as(out&G&Limit).
pose proof(f_equal snd Same)as Gl;change(globals last=globals s)in Gl;rewrite Gl,(proj1 P2)in G;injection G as<-.
exists hp2,fp2,sp2;auto;unfold low in*;tauto.
Qed.


Lemma Ybdm {F}(start last:state 64 F)msg:code start=Yi ->
reached QG.entry_call start(YqY(strlit "process_message"))last ->
Ya last(strlit "msg")msg ->
(forall s ptr,clock last<=clock s ->reached QG.entry_call start Yhm s ->Ya s(strlit "msg")ptr ->YWV s ptr) ->
YbQT last msg.
Proof.
intros C At Msg Source;destruct(YeF _ _ _ _ _ _ ordinary_route_checked C At)as(entry&R&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_no])Yhm entry(YqY(strlit "process_message"))last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YUP entry u p(YP _ _ C _ _ R)Prefix)as eq_slot.
destruct eq_slot as(L& ->);apply YbS8 in Suffix;subst last.
assert(Me:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-L;exact Msg).
destruct(YbS7 entry u _ msg(YP _ _ C _ _ R)Me(Source entry msg Earlier R Me)Prefix)as(_&_&Fund).
exact(YbS1 _ _ Fund).
Qed.




Import QaCt Qw0.
Definition Y9i {F}(start:state 64 F)threshold:=forall p s,
(p=YbSK \/p=YYs) ->reached QG.entry_call start p s ->
threshold<=clock s ->Y8 s.
End Qud.

Module Q8p.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx Qud QDl.
Definition Ybdn(p:prog 64):=match p with Seq(Store(Op asm.Add[Var Local k;Const w])_) (DecCall name _ f _ _)=>
bool_decide(k=strlit "m") &&bool_decide(w=n2w 56) &&bool_decide(name=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition Ybdo:=spine_route Ybdn YbVk.
Definition Ybdp:=before_mark Ybdn YbVk.
Example paid_region_route:unique_route(binding_tail::Ybdo)Ybdn YYs Y8b.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybdq:unique_route Ybdo Ybdn YbVk Y8b.
Proof. exact(proj2 paid_region_route). Qed.
Example paid_region_checks:arena_check YbVn Ybdp=true/\arena_check YbVi Ybdp=true/\
spine_check Ybdo Ybdn Ybdn YbVk=true/\slot_route(strlit "m")Ybdo YbVk=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
End Q8p.

Module QT0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC QaM QwM Q17 Qzt QaCr QaCs Qpy.
Local Opaque Yi guestAst evaluate Yhm creation_body Ye1.
Import Qud QsS Q8p.








Example sender_keeps_message:slot_route(strlit "m")sender_path Y8b=true.
Proof. reflexivity. Qed.
End QT0.

Module Q1V.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE QT0.




Definition Ybdr:=[seq_second;seq_second;seq_second].


Definition Ybds {F}(start:state 64 F):=forall s tab,
reached QG.entry_call start Y37 s ->Ya s(strlit "aa")tab ->
exists base,FLOOKUP(globals s)YDa=Some(ValWord base) /\w2n base+367<=w2n tab.


Lemma Ybdt {F}(s t:state 64 F)m base tab:
mapped s ->Ybcj s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YDa=Some(ValWord base) ->w2n base+367<=w2n tab ->
follows_route Ybdr Y37 s YPY t ->Yj t m 40=Yj s m 40.
Proof.
intros M(a&keys&nodes&order&Aa&Low&Ready&Back)A Ptr Space Path;unfold Ya in Aa;rewrite A in Aa;injection Aa as<-.
rewrite warming_commands in Path;destruct Path as(q&x& [= <-] &E1&b&y& [= <-] &E2&r&z& [= <-] &E3&_& <-).
inversion E1;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion E2;subst;match goal with E:evaluate(Assign Local YuQ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
inversion E3;subst.
lazymatch goal with E:evaluate(warm_loop,?st)=(None,_) |- _=>
apply(Ybct st _ tab keys nodes order m base 0 M ltac:(apply Yat;[discriminate|exact A])Low ltac:(lia)ltac:(exists(n2w 1),(n2w 2);split;[exact Back|];split;[exact Ready|change(0<2<=2/\1<=1/\2=2*1);lia])Ptr Space(YaS _ _ _)E)end.
Qed.
End Q1V.

Module Q18.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 Qcb QaS Qgh ProtectedGlobal Qdo.
Import QaCo QjX Qvt Qyi QaCp Qft Ql3 QcY Qdx QcG QiY Qcv Qax Qau QbJ Qys Qab QaCq QLq Q1V.
Local Opaque Yi guestAst evaluate.
Theorem Ybdu {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybds start.
Proof.
intros M Base last tab Path Word.
pose proof(proj2 sender_path_checked)as Route.
destruct(YeF[binding_tail;seq_second;seq_second]Ybcl Ybcf Y37 start last Route(proj1 M)Path)as(u&At&Steps).
destruct(YbdU start u M Base At)as(base&Ptr&hp&Hp&Below&Fit).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(YdO _ _ _ _ _ Steps)as Visit.
destruct fork_site_checked as(_&_&Safe&_).
assert(G:FLOOKUP(globals last)YDa=Some(ValWord base)).
{ rewrite(proj2(Yak _ _ Safe Ybcf u Y37 last C ltac:(vm_compute;reflexivity)Visit));exact Ptr. }
exists base;split;[exact G|].
rewrite(proj2 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Rest).
destruct(Yl4 _ _ _ _ _ _ _ _ u v Route C Edge)as(pc&ls&rt&val&z& (vs&A&L&Tick) &B& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as BP LS RT;subst pc ls rt.
lazymatch type of B with evaluate(_,?st)=_=>set(en:=st)in B end.
destruct(YaaG en z hp(n2w 20)(n2w 64)val C Hp Fit eq_refl eq_refl ltac:(vm_compute;reflexivity)B)as(-> &_).
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst;match goal with E:evaluate(warm_sender,_)=(None,_) |- _=>destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&_&_&_&_& ->)end.
unfold Ya in Word;cbn[set_locals locals set_var]in Word;rewrite FLOOKUP_UPDATE in Word;cbn in Word;injection Word as<-;lia.
Qed.
End Q18.

Module QyH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF.
Definition Ybdv:=match YPY with Seq _(Seq(While g _)_)=>g|_=>Const(n2w 0)end.
Definition Ybdw:=match YPY with Seq _(Seq(While _ body)_)=>body|_=>panLang.Skip end.
Definition access_key:=match Ybdw with Seq(Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition access_loop:=While Ybdv Ybdw.
Definition Ybdx:=match YPY with Seq _(Seq _ tail)=>tail|_=>panLang.Skip end.
Example access_commands:YPY=Seq(Assign Local YuQ(Const(n2w 0)))(Seq access_loop Ybdx) /\
Ybdw=Seq(Y4j access_key)Ybcp/\ordinary_with_bytes Ybdw=true.
Proof. repeat split;reflexivity. Qed.
Import QlA.
Definition Ybdy {F}(s:state 64 F)tab cap keys nodes order pos next:=
YvD s tab keys nodes order 20 24 cap pos next/\Ybcc s keys nodes order cap/\2<=cap/\0<w2n next<=cap+1/\w2n pos<=cap/\w2n next=2*w2n pos/\exists half,cap=2*half.
Definition access_layout {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,
Ybdy s tab cap keys nodes order pos next.


Local Opaque Yi guestAst evaluate.
End QyH.
