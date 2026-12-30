From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0003.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src.list Require extra.

Module QaBv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import QaDd Qa2F QpH QaJ QaF QaY QbN.
Import lemmas.
Import QaFN QaBQ QiC.
Import words.
Open Scope N_scope.

 
Definition YcJK(mem:word 64->word_lab 64)top limit f :=
match f with ExtensionFrame=>True | BranchFrame _=>
exists br,mem(top+n2w 16)%w=Word br /\ w2n br+176<=limit end.
Fixpoint branch_owners(mem:word 64->word_lab 64) (top:word 64)fs limit :=
match fs with[]=>True | f::tail=>YcJK mem top limit f /\
exists prev,mem top=Word prev /\ branch_owners mem prev tail limit end.

Lemma Yaxa mem mem' lo hi top fs limit limit' :
witness_chain mem lo hi top fs -> branch_owners mem top fs limit -> hi<=dimword 64 -> limit<=limit' ->
(forall a,lo<=w2n a<hi -> mem' a=mem a) -> branch_owners mem' top fs limit'.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch Owners Cap Le Same;[exact I|].
destruct Ch as(_ & Low & High & _ & prev & Link & Tail).
destruct Owners as(Node & other & Ptr & T);rewrite Link in Ptr;injection Ptr as <-.
split.
- destruct f;[exact I|];destruct Node as(br & Br & Room);exists br;split;[|lia].
rewrite Same;[exact Br|rewrite Yq by lia;lia].
- exists prev;split;[rewrite Same by lia;exact Link|].
apply(IH prev(w2n top+88)Tail T Cap Le);intros a[A B];apply Same;lia.
Qed.

Lemma YeOu mem mem' lo hi top f fs limit limit' off :
off<88 -> off<>0 -> off<>16 -> witness_chain mem lo hi top(f::fs) ->
branch_owners mem top(f::fs)limit -> hi<=dimword 64 -> limit<=limit' ->
(forall a,lo<=w2n a -> a<>(top+n2w off)%w -> mem' a=mem a) ->
branch_owners mem' top(f::fs)limit'.
Proof.
intros Small NZ Diff(_ & Low & High & _ & prev & Link & Chain) (Node & other & Ptr & Rest)Cap Le Same.
rewrite Link in Ptr;injection Ptr as <-.
assert(At:forall i,i<88 -> w2n(top+n2w i)%w=w2n top+i)by(intros i I;rewrite Yq by lia;reflexivity).
split.
- destruct f;[exact I|];destruct Node as(br & Br & Room);exists br;split;[|lia];rewrite Same;[exact Br|rewrite At by lia;lia|].
intro H;apply(f_equal w2n)in H;rewrite !At in H by lia;lia.
- exists prev;split.
+ rewrite Same;[exact Link|lia|intro H;apply(f_equal w2n)in H;rewrite At in H by lia;lia].
+ apply(Yaxa mem mem' (w2n top+88)hi prev fs limit limit' Chain Rest Cap Le).
intros a A;apply Same;[lia|intros ->;rewrite At in A by lia;lia].
Qed.

Theorem Ye0K {F} (s t:state 64 F)hp fp sp hi root f fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s Yhp(n2w 2) -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(f::fs) -> branch_owners(memory s)root(f::fs) (w2n hp) ->
evaluate(snd YmS,s)=(None,t) ->
exists hp' mode,w2n hp<=w2n hp' /\ YaL t hp' fp sp /\ YbK hp' fp sp /\
Ya t YbF root /\ Ya t Yhp(n2w mode) /\ witness_chain(memory t) (w2n sp)hi root(f::fs) /\
branch_owners(memory t)root(f::fs) (w2n hp') /\ Yb6m t mode hp' /\
Ynk free(f::fs)mode<Ynk free(f::fs)2.
Proof.
intros M P O Top Mode Cap Chain Owners E.
destruct(YdSo s t hp fp sp hi root f fs free M P O Top Mode Cap Chain E)
as(hp' & mode & Le & P' & O' & T & M' & Ch & Foot & Child & Rank).
exists hp',mode;split;[exact Le|split;[exact P'|split;[exact O'|split;[exact T|split;[exact M'|split;[exact Ch|split]]]]]].
- apply(YeOu _ _ _ _ _ _ _(w2n hp)_ 80 ltac:(lia)ltac:(lia)ltac:(lia)Chain Owners Cap Le Foot).
- auto.
Qed.

Lemma Yjs2 {F} (s t:state 64 F)addr rhs q top lo hi fs f limit :
eval s addr=Some(ValWord q) -> eval s rhs=Some(ValWord top) ->
w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
YcJK(memory s)q limit f -> witness_chain(memory s)lo hi top fs ->
branch_owners(memory s)top fs limit ->
evaluate(Store addr rhs,s)=(None,t) -> branch_owners(memory t)q(f::fs)limit.
Proof.
intros A B Room Lo Cap Node Chain Owners E.
destruct(YbE s t addr rhs q top A B E)as(_ & Link & Other).
split.
- destruct f;[exact I|destruct Node as(br & N & Fits);exists br;split;[|exact Fits]].
rewrite Other;[exact N|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
- exists top;split;[exact Link|];apply(Yaxa _ _ lo hi top fs limit limit Chain Owners Cap(N.le_refl _)).
intros a Bounds;apply Other;intros ->;lia.
Qed.

Theorem YcUz {F} (s t:state 64 F)tag q top lo hi fs f limit :
FLOOKUP(locals s) (strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
Ya s YbF top -> q<>n2w 0 -> w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
YLn(memory s)q f -> YcJK(memory s)q limit f ->
witness_chain(memory s)lo hi top fs -> branch_owners(memory s)top fs limit ->
evaluate(Ybs9,s)=(None,t) -> branch_owners(memory t)q(f::fs)limit.
Proof.
intros D T nz Room Lo Cap Fields Owner Chain Owners E.
destruct(Ya3 _ _ _ _ E)as(u & Link & U);destruct(Ya3 _ _ _ _ U)as(v & SetT & V);
destruct(Ya3 _ _ _ _ V)as(z & Choose & SetM).
assert(A:eval s(Op asm.Add[YaYt;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaYt eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yjs2 s u _(Var Local YbF)q top lo hi fs f limit A T Room Lo Cap Owner Chain Owners Link)as New.
pose proof(YgiL s u _(Var Local YbF)q top lo hi fs f A T nz Room Lo Cap Fields Chain Link)as Linked.
destruct(Ybi _ _ _ _ Link)as[L G].
destruct(YcU _ _ _ _ SetT)as(p & P & ->);cbn[eval]in P;rewrite L,D in P;injection P as <-.
set(entry:=set_var _ _ u)in Choose.
assert(Top:Ya entry YbF q)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc8z entry z q f Top(proj1(proj2(proj2(proj2 Linked))))Choose)as ->.
destruct(YcU _ _ _ _ SetM)as(mode & _ & ->);exact New.
Qed.
End QaBv.

Module QaFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import Qgk Qae Q48.
Import Parameters.
Import QhD QpH.
Import QaEQ Qdr QaEo QhP Qa7 QaBv QiC.
Lemma Ya9e {F} key(s t:state 64 F)hp fp sp out(property:state 64 F->word 64->Prop) :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
(forall(z u:state 64 F)q,let entry:=set_var key(ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p key,entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ property u q /\ (forall a,YwE q 88 a -> memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
exists q u,out=Yvq q /\ memory t=memory u /\ property u q /\ Yuy s t(w2n sp).
Proof.
intros C Ptr Ord Ready E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & b & ls & rt & v & z & u & [= <-] & L & Run & Tail & ->).
rewrite C in L;destruct(Yf48 _ _ _(dec_clock s)z v C L Run)as(sp0 & fp0 & q & S & Fp & _ & Room & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite(proj2(proj2 Ptr))in S;injection S as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in Fp;rewrite(proj1(proj2 Ptr))in Fp;injection Fp as <-.
destruct Ord as(_ & _ & _ & Order & _);specialize(Room Order).
destruct(Ready z u q ltac:(pose proof(w2n_lt sp);lia)Tail)as(Val & Field & Other).
exists q,u;split;[exact Val|split;[reflexivity|split;[exact Field|]]].
intros a Above;change(memory u a=memory s a);rewrite Other by(right;lia);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Lemma YhPf {F} (s t:state 64 F)hp fp sp top fs br arr p n out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
w2n br+176<=w2n hp -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
Ycs2 t out hp fp sp fs top(BranchFrame 0) /\
exists q,out=Yvq q /\ YcJK(memory t)q(w2n hp) (BranchFrame 0) /\ branch_owners(memory t)top fs(w2n hp).
Proof.
intros C Ptr O Chain Owners Room B A P Narg E;split.
- exact(YhOP s t hp fp sp top fs br arr p n out C Ptr O Chain B A P Narg E).
- assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ memory u(q+n2w 16)%w=Word br /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q /\ Ya entry(strlit "br")br /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as(Q & Br & Arr & Src & Len).
destruct(Yb1h entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val & _ & _ & High).
split;[exact Val|split;[exact(YdAC entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct(Ya9e(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 16)%w=Word br)C Ptr O Ready E)as(q & u & Val & Mem & Node & High).
exists q;split;[exact Val|split;[exists br;rewrite Mem;auto|]].
apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[L _];exact(High a L)].
Qed.

Definition Ya6Y {F} (t:state 64 F)out hp fp sp fs top f :=
Ycs2 t out hp fp sp fs top f /\
exists q,out=Yvq q /\ YcJK(memory t)q(w2n hp)f /\ branch_owners(memory t)top fs(w2n hp).

Theorem YemF {F} (s t:state 64 F)hp fp sp top fs arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
Ya6Y t out(Yaa hp(n2w 176))fp sp fs top(BranchFrame 0).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(Yaqk input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaBj input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_ & _ & Low & Order & _);lia).
pose proof(Yf1G input z hp 176 _(w2n sp)scratchEnd top fs Fresh Floor ltac:(vm_compute;discriminate)Chain)as Live.
destruct Fresh as(-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Owners':branch_owners(memory entry)top fs(w2n(Yaa hp(n2w 176)))).
{ eapply(Yaxa(memory s) (memory entry) (w2n sp)scratchEnd top fs(w2n hp));[exact Chain|exact Owners|vm_compute;discriminate|clear -Room;lia|].
intros addr Range;apply Other;right;clear -Room Limit Floor Range;lia. }
assert(Fields:Ya entry(strlit "br")hp /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as(B & Arr & Src & Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact(YhPf entry u _ fp sp top fs hp arr p n out C Pt Ot Live Owners' Room B Arr Src Len Frame).
Qed.

Lemma YdKe {F} (s t:state 64 F)out hp fp sp fs top f :
globals t=globals s -> memory t=memory s -> Ya6Y s out hp fp sp fs top f ->
Ya6Y t out hp fp sp fs top f.
Proof. unfold Ya6Y,Ycs2,YaL;intros G M;rewrite G,M;auto. Qed.

Theorem YfMz {F} (s t:state 64 F)hp fp sp top fs p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
Ya6Y t out(Yaa(Yaa hp(n2w 272)) (n2w 176))fp sp fs top(BranchFrame 0) \/
exists entry final,Yc9V s entry hp fp sp 2 /\ mapped entry /\
Ya entry(strlit "arr")hp /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n /\
globals t=globals final /\ memory t=memory final /\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YdqP s t hp fp sp out M Ptr O E)as(count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> & Pair)|(-> & Branch)].
- right;exists entry,final;split;[exact Frame|];auto 8.
- left;destruct Frame as(Size & Alloc & Ord & _ & High).
change(w2n hp+272<=w2n(Yaa hp(n2w 272)))in Size.
assert(Live:witness_chain(memory entry) (w2n sp)scratchEnd top fs).
{ eapply(YIZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Bound _];exact(High a Bound)|exact Chain]. }
assert(Keep:branch_owners(memory entry)top fs(w2n(Yaa hp(n2w 272)))).
{ apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Size;lia|intros a[Bound _];exact(High a Bound)]. }
eapply(YdKe final t);[exact G|exact Mem|].
exact(YemF entry final(Yaa hp(n2w 272))fp sp top fs hp p n out Me Alloc Ord Live Keep Arr Pe Ne Branch).
Qed.
End QaFw.

Module Qaon.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import Qbho QaFw QaBv Qa7.
Lemma YduJ {F} (s t:state 64 F)hp fp sp top fs arr p n np nl flag out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(Ybrs,s)=(Some(panSem.Return out),t) -> Ya6Y t out hp fp sp fs top ExtensionFrame.
Proof.
intros C Ptr O Chain Owners A P Narg Cn E;apply after_mpt_guard in E;[|exact C];split.
- exact(YiHs s t hp fp sp top fs arr p n np nl flag out C Ptr O Chain A P Narg Cn E).
- assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ True /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:Yb8m entry u q out ExtensionFrame).
{ apply(Yb1l entry u q arr p n np nl flag out);try assumption;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as(Val & _ & _ & High);auto. }
destruct(Ya9e _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E)as(q & u & Val & Mem & _ & High).
exists q;split;[exact Val|split;[exact I|]].
apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[Low _];apply High,Low].
Qed.

Definition YbXn {F} (t:state 64 F)out hp fp sp top fs :=
exists node:word 64,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\ w2n node+64<=w2n hp /\
YaL t hp fp sp /\ YbK hp fp sp /\
witness_chain(memory t) (w2n sp)scratchEnd top fs /\ branch_owners(memory t)top fs(w2n hp).
Theorem YfMA {F} (s t:state 64 F)hp fp sp top fs arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\
(YbXn t out next fp sp top fs \/ Ya6Y t out next fp sp fs top ExtensionFrame).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct(YemH s t hp fp sp arr p n out M Ptr O A P Narg E)
as(u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Src & Size & Cn & G & Mem & Finish).
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YIZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n next)).
{ apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|exact Rise|intros a[Low _];apply High,Low]. }
destruct(Yb5R u final out Finish)as[Leaf|Ext].
- destruct(YbFj u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf)as(Val & Room & Pt & Ot & Kept).
exists(Yaa next(n2w 64));split;[clear -Rise Room;lia|left;exists next].
split;[exact Val|split;[exact Room|split;[unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]]].
rewrite Mem;split.
+ eapply(YIZ _(memory u)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply Kept,Low|exact Ch].
+ apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n next)_ Ch Own);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply Kept,Low].
- exists next;split;[exact Rise|right];eapply(YdKe final t);[exact G|exact Mem|].
exact(YduJ u final next fp sp top fs arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Ch Own Au Src Size Cn Ext).
Qed.

Import alignment.
Import lemmas.
Lemma Yb9M hp(k:N) :
w2n hp+k+7<dimword 64 ->
w2n hp+k<=w2n(Yaa hp(n2w k))<=w2n hp+k+7.
Proof.
intro Fit;unfold Yaa;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change(w2n(n2w 7:word 64))with 7;rewrite(N.mod_small k(dimword 64))by lia;change(7 mod dimword 64)with 7;rewrite(N.mod_small(k+7) (dimword 64))by lia;rewrite N.mod_small by lia;change(2^3)with 8.
pose proof(N.div_mod(w2n hp+(k+7))8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n hp+(k+7))8 ltac:(discriminate));lia.
Qed.
Corollary Yimt {F} (s t:state 64 F)hp fp sp top fs p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\
(YbXn t out next fp sp top fs \/ exists f,Ya6Y t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YfMz s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)
as[Br|(u & final & Frame & Mu & A & Src & Size & G & Mem & Pair)].
- exists(Yaa(Yaa hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);exact Br].
destruct O as(_ & Heap & _);change(w2n hp<=2952790016)in Heap.
pose proof(Yb9M hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1.
pose proof(Yb9M(Yaa hp(n2w 272))176 ltac:(change(w2n(Yaa hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room & Pu & Ou & _ & High).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YIZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yaa hp(n2w 32)))).
{ apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YfMA u final(Yaa hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)
as(next & Rise & [Leaf|Ext]).
+ exists next;split;[clear -Rise Room;lia|left];unfold YbXn,YaL in *;rewrite G,Mem;exact Leaf.
+ exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame];exact(YdKe final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
End Qaon.

Module QaK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Lemma YaOc {F} : @frame_call F(strlit "rlp_decode_fully").
Proof. eapply YajG;[apply full_lookup|];unfold Yh;cbn[guestFn_rlp_decode_fully body];rlp_frame_effect(@YXO F). Qed.

Definition YfS8(g test:exp 64) :=
Seq(If g(Seq(If test(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)
(panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)]))panLang.Skip)list_site.
Definition YcZi : panSem.v 64 := panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Lemma YbUr {F} g test(s t:state 64 F)out :
code s=Yi -> evaluate(YfS8 g test,s)=(Some(panSem.Return out),t) ->
(out=YcZi /\ t=empty_locals s) \/ evaluate(list_site,s)=(Some(panSem.Return out),t).
Proof.
intros C E;unfold YfS8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s test)as[[[w2]| | ]|];try discriminate E;destruct(negb _).
+ rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in E.
match type of E with context[if ?cond then _ else _]=>destruct cond end;[injection E as <- <-;left;split;reflexivity|discriminate E].
+ rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
destruct(evaluate(panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s))as[[r|]u]eqn:Bad;[injection E as -> ->|];exfalso;exact(Y8e _ _ _ _ C Bad I).
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;right;exact E.
Qed.

Definition YfMC {F} (t:state 64 F)out hp fp sp top fs :=
(out=YcZi /\ YaL t hp fp sp /\ YbK hp fp sp /\
witness_chain(memory t) (w2n sp)scratchEnd top fs /\ branch_owners(memory t)top fs(w2n hp)) \/
YbXn t out hp fp sp top fs \/ exists f,Ya6Y t out hp fp sp fs top f.

Theorem YimA {F} (s t:state 64 F)hp fp sp top fs p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\ YfMC t out next fp sp top fs.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0 & u & It & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaMa _ _ _ _ entry v _(proj1 M)R2)as(args & block & ls & rt & val & z & Args & L & Run & Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaOc _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in * end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YIZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(Yaxa _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YbUr _ _ body_entry v out(proj1 Mz)Tail)as[(Val & ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p /\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(Yimt body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next & Rise & Result).
exists next;split;[exact Rise|right];exact Result.
Qed.

Corollary YbFk {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out :
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs -> branch_owners(memory s)top fs(w2n hp) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\ YfMC t out next fp sp top fs.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(YimA _ _ hp fp sp top fs p n out)in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all: match goal with |- Ya _ ?key ?w => change(FLOOKUP(FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaK0.

Module QaK1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN QaFN Qa2F QaP Qa7.
Definition YbdC := match snd YmS with If _ p _ => p | _=>panLang.Skip end.
Definition decode_tail := match YbdC with DecCall _ _ _ _ q=>q | _=>panLang.Skip end.
Lemma YaU7 {F} (s:state 64 F) : Ya s Yhp(n2w 1) ->
evaluate(snd YmS,s)=evaluate(YbdC,s).
Proof. intro M;apply Yrz;rewrite(branch_guard _ _ _ _ M);reflexivity. Qed.

Lemma YaTU {F} (s t:state 64 F)child :
FLOOKUP(locals s) (strlit "d")=Some(panSem.RStruct[ValWord(n2w 0);ValWord child]) ->
evaluate(decode_tail,s)=(None,t) ->
t=set_var Yhp(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)s).
Proof.
intros D E;unfold decode_tail,YbdC in E.
match type of E with evaluate(?p,s)=_=>change p with(If(Cmp Equal(RField 0(Var Local(strlit "d"))) (panLang.Const(n2w 0)))
(Seq(Assign Local(strlit "result") (RField 1(Var Local(strlit "d")))) (Assign Local Yhp(panLang.Const(n2w 0))))Ybs9)in E end.
rewrite Yrz in E by(cbn[eval];rewrite D;reflexivity).
destruct(Ya3 _ _ _ _ E)as(u & First & Second).
destruct(YcU _ _ _ _ First)as(v & Read & ->);cbn[eval]in Read;rewrite D in Read;injection Read as <-.
destruct(YcU _ _ _ _ Second)as(v & [= <-] & ->);reflexivity.
Qed.

Lemma Ybju {F} (s t:state 64 F)q :
FLOOKUP(locals s) (strlit "d")=Some(Yvq q) ->
evaluate(decode_tail,s)=(None,t) -> evaluate(Ybs9,s)=(None,t).
Proof.
intros D E;unfold decode_tail,YbdC in E.
match type of E with evaluate(?p,s)=_=>change p with(If(Cmp Equal(RField 0(Var Local(strlit "d"))) (panLang.Const(n2w 0)))
(Seq(Assign Local(strlit "result") (RField 1(Var Local(strlit "d")))) (Assign Local Yhp(panLang.Const(n2w 0))))Ybs9)in E end.
rewrite Yn1 in E by(cbn[eval];rewrite D;reflexivity);exact E.
Qed.

Theorem YemG {F} (s t:state 64 F)hp fp sp root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s Yhp(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs -> branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd YmS,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaL t hp' fp sp' /\ YbK hp' fp sp' /\ Ya t YbF root' /\
Ya t Yhp(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
((mode=2 /\ fs'<>[]) \/ Yb6m t mode hp') /\
Ynk(w2n sp'-w2n fp)fs' mode < Ynk(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaU7 s Mode)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YbFk _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next & Rise & Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbF root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with |- ?goal => assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] -> w2n child+32<=w2n next ->
YaL z next fp sp -> YbK next fp sp ->
witness_chain(memory z) (w2n sp)scratchEnd root fs -> branch_owners(memory z)root fs(w2n next) -> goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaTU entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k -> Ya(set_var Yhp(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->
Ya(YcP s(set_var Yhp(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)
by(intros;apply YcI;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold Ynk;lia. }
destruct Post as[(Val & Pt & Ot & Ch & Own)|[(child & Val & Room & Pt & Ot & Ch & Own)|(f & New & q0 & V0 & Owner & Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor & _);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in V0;injection V0 as <-;rewrite Val in D.
pose proof(Ybju entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_ & _ & _ & _ & B & _);exact B).
destruct(Ybge entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(Live & Top' & Mode' & Slot & G & Rank).
pose proof(YcUz entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaL u next fp q);unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact Rank]]]]].
Qed.
End QaK1.

Module QaPI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Lemma Ydvw {F} key(s t:state 64 F)root node prev lo :
Ya s key node -> Ya s YbF root -> memory s root=Word prev ->
w2n node+24<=lo -> lo<=w2n root ->
evaluate(YbeL key,s)=(None,t) ->
Ya t YbF prev /\ Yuy s t lo.
Proof.
intros N T Link Room Low E;destruct(Ya3 _ _ _ _ E)as(u & First & Tail).
destruct(Ya3 _ _ _ _ Tail)as(v & Second & Pop).
destruct(Ybc3 key 8 48 s u node root N T First)as(L1 & _ & _ & O1).
assert(U:forall k w,Ya s k w -> Ya u k w)by(intros k w H;unfold Ya;rewrite L1;exact H).
destruct(Ybc3 key 16 56 u v node root(U _ _ N) (U _ _ T)Second)as(L2 & _ & _ & O2).
assert(High:Yuy s v lo).
{ intros a Bound;rewrite O2,O1;try reflexivity;intro Eq;subst a;rewrite Yq in Bound by(pose proof(w2n_lt root);lia);lia. }
destruct(Ya3 _ _ _ _ Pop)as(z & Read & Write).
assert(Tv:Ya v YbF root)by(unfold Ya;rewrite L2,L1;exact T).
assert(Saved:memory v(root+n2w 0)%w=Word prev)by(rewrite(proj1 WORD_ADD_0),High by exact Low;exact Link).
pose proof(Yc57 v z YbF 0 root prev Tv Saved Read)as ->.
destruct(YcU _ _ _ _ Write)as(value & _ & ->).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact High].
Qed.

Lemma YcmG {F} (s t:state 64 F)hp fp sp root prev :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> memory s root=Word prev -> w2n sp<=w2n root ->
evaluate(YaZi,s)=(None,t) ->
Ya t YbF prev /\ Yuy s t(w2n sp).
Proof.
intros M Ptr O Top Link Low E.
destruct(Ya3 _ _ _ _ E)as(u & Guard & Rest).
pose proof(YMq _ _ s u(proj1 M)Guard)as ->.
destruct(YdH _ _ _ _ _ _ Rest)as(ck & z & Read & B & ->).
set(start:=set_var(strlit "ck")ck s)in B.
destruct(Ya3 _ _ _ _ B)as(v & Guard2 & Build).
pose proof(YMq _ _ start v(proj1 M)Guard2)as ->.
destruct(Yhj _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "node_new_ext")args=Some(pc,(ls,rt)))in L;rewrite C in L.
pose proof(YduH _ _ _ _(dec_clock start)alloc hp fp sp value L C Ptr O Run)as Fresh.
destruct(YaBj _ _ _ _ _ _ _ Ptr O Fresh)as(NewPtr & NewOrder).
assert(Floor:w2n Yy<=w2n sp).
{ change(w2n Yy)with scratchStart;destruct O as(_ & _ & low & ok & _);lia. }

destruct Fresh as(-> & Room & Ceiling & _ & Outside).
set(entry:=set_var(strlit "ex") (ValWord hp) (set_locals(locals start)alloc))in Tail.
assert(Keys:Ya entry(strlit "ex")hp /\ Ya entry YbF root).
{ unfold Ya,entry,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(High:Yuy s entry(w2n sp)).
{ intros a Bound;change(memory alloc a=memory s a);rewrite Outside by(right;clear -Room Ceiling Floor Bound;lia);reflexivity. }
destruct(Ydvw(strlit "ex")entry y root hp prev(w2n sp) (proj1 Keys) (proj2 Keys)
ltac:(rewrite High by exact Low;exact Link)ltac:(clear -Room Ceiling Floor;lia)Low Tail)as(Ty & Above).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Ty]]|].
intros a Bound;change(memory y a=memory s a);rewrite Above,High by exact Bound;reflexivity.
Qed.

Theorem YfWM {F} (s t:state 64 F)hp fp sp hi root rv fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
branch_owners(memory s)root(ExtensionFrame::fs) (w2n hp) ->
evaluate(snd YmS,s)=(None,t) ->
forall prev,Ya t YbF prev ->
branch_owners(memory t)prev fs(w2n(Yaa hp(n2w 56))).
Proof.
intros M Ptr O Top R Md Safe Cap Chain Owners E prev End.
pose proof(YbYP s t hp fp sp hi root rv fs 0 M Ptr O Top R Md Safe Cap Chain E)as(result & _ & _ & _ & _ & _ & Room & _).
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YcmE z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

destruct Chain as(_ & Low & Hi & _ & old & Link & Ch).
destruct Owners as(_ & other & Other & Own);rewrite Link in Other;injection Other as <-.
assert(Saved:memory z root=Word old)by(rewrite Above by exact Low;exact Link).
destruct(YcmG z u hp fp sp root old(YP _ _ _ _ Update M)Pz O Tz Saved Low Run)as(Tu & H).
assert(Prev:Ya(YcP s u(strlit "hash"))YbF old)by(apply YcI;[discriminate|exact Tu]).
unfold Ya in Prev,End;rewrite Prev in End;injection End as <-.
apply(Yaxa(memory s) (memory u) (w2n root+88)hi old fs(w2n hp)_ Ch Own Cap);[clear -Room;lia|].
intros a[Lw Up];rewrite H,Above by lia;reflexivity.
Qed.
End QaPI.

Module QbMw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Lemma Yjoj {F} (s t:state 64 F)br root prev lo ptr len tag total :
code s=Yi -> Ya s YbF root -> memory s root=Word prev -> lo<=w2n root ->
Yaz2 s br ptr len tag total -> w2n br+176<=lo ->
evaluate(YbtF,s)=(None,t) -> Ya t YbF prev /\ Yuy s t lo.
Proof.
intros Code Top Link Low Bind Room E.
destruct(QaC.YdH _ _ _ _ _ _ E)as(occ & z & Read & Body & ->).
set(start:=set_var Ya6I occ s)in *.
destruct(Ya3 _ _ _ _ Body)as(u & Update & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Guard & Save).
assert(Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(B':Yaz2 start br ptr len tag total)by(apply(YcEX s start);assumption).
pose proof(value_prefix_sound YbtG YcSe start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia)B' Update)as Effect.
pose proof(Yd3U s start u br Tmp Effect)as[L G Other].
assert(CodeU:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof(YMq _ _ u v CodeU Guard)as ->.

assert(T:Ya u YbF root)by(unfold Ya;rewrite L by discriminate;exact Top).
assert(Br:Ya u Yw6 br)by(unfold Ya;rewrite L by discriminate;exact(proj1 Bind)).
assert(LinkU:memory u root=Word prev)by(rewrite Other by lia;exact Link).
destruct(Ydvw Yw6 u z root br prev lo Br T LinkU ltac:(lia)Low Save)as(Tz & High).
split;[apply YcI;[discriminate|exact Tz]|intros a Bound;change(memory z a=memory s a);rewrite High,Other by lia;reflexivity].
Qed.

Lemma YeDQ {F} (s t:state 64 F)hp fp sp hi br root prev fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s Yw6 br -> Ya s YbF root -> memory s root=Word prev ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(Ybgz,s)=(None,t) -> Ya t YbF prev /\ Yuy s t(w2n sp).
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct(YdH _ _ _ _ _ _ E)as(arr & u & Read & B & ->).
set(start:=set_var(strlit "arr2")arr s)in *.
destruct(Yhj _ _ _ _ _ _ _ B)as(args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "rlp_item")args=Some(pc,(ls,rt)))in L;rewrite C in L.
set(entry:=set_locals ls(dec_clock start))in *.
destruct(YaRj _ _ _ _ entry z _ L C Run)as(tag & ptr & len & total & ->).
destruct(YeCb _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run)as((Ptrs & _ & High) & Frames).
set(after:=set_var Yafg(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals start)z))in *.
assert(Local:forall key w,key<>Yafg -> key<>strlit "arr2" -> Ya s key w -> Ya after key w).
{ intros key w D D' H;unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Bind:Yaz2 after br ptr len(ValWord tag) (ValWord total)).
{ split;[exact(Local Yw6 br ltac:(discriminate)ltac:(discriminate)Br)|unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert(Cz:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
change(evaluate(YbtF,after)=(None,y))in Rest.

assert(Low:w2n sp<=w2n root)by exact(proj1(proj2 Chain)).
assert(LinkZ:memory after root=Word prev)by(change(memory z root=Word prev);rewrite High by exact Low;exact Link).
destruct(Yjoj after y br root prev(w2n sp)ptr len _ _ Cz
(Local YbF root ltac:(discriminate)ltac:(discriminate)T)LinkZ Low Bind Room Rest)as(Ty & Kept).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Ty]]|].
intros a A0;change(memory y a=memory s a);rewrite Kept by exact A0;apply High,A0.
Qed.
End QbMw.

Module QbMx.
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
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Fixpoint slot_advance_site(p:prog 64) : option(prog 64) :=
match p with
| If(Cmp Less(Var Local name) (Const limit))yes no=>
if bool_decide(name=strlit "i" /\ limit=n2w 16)then Some yes else
match slot_advance_site yes with Some r=>Some r|None=>slot_advance_site no end
| Seq l r|If _ l r=>match slot_advance_site l with Some q=>Some q|None=>slot_advance_site r end
| Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>slot_advance_site q
| _=>None end.
End QbMx.

Module Qcfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Lemma YjP3 {F} (s t:state 64 F)root lo hi f fs limit guard :
Ya s YbF root -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
branch_owners(memory s)root(f::fs)limit ->
evaluate(If guard(panLang.Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
branch_owners(memory t)root(f::fs)limit.
Proof.
intros Top Bound Chain Owners Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(v & Val).
destruct(YDM _ _ _ _ Val)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Run)as(_ & _ & Other).
apply(YeOu(memory s) (memory t)lo hi root f fs limit limit 40);try assumption;try lia;auto.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Owners.
Qed.

Lemma YhyK {F} (s t:state 64 F)root lo hi slot fs limit :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
branch_owners(memory s)root(BranchFrame slot::fs)limit ->
evaluate(YalX,s)=(None,t) -> branch_owners(memory t)root(BranchFrame(slot+1)::fs)limit.
Proof.
intros Small Top Index Cap Chain Owners Run.
destruct(Ya3 _ _ _ _ Run)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false /\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya3 _ _ _ _ Test)as(v & Store & Assigns).
assert(TU:Ya u YbF root).
{ unfold u,Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybc u _ _(n2w 32)TU)as Addr;unfold increment,YbF in Addr.
destruct(YbE u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_ & W & Other).
pose proof(YcEP(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybi _ _ _ _ Store)as(L & G).
destruct(Ya3 _ _ _ _ Assigns)as(z & S & M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YMQ _ _ _ _ _ IV S)as ->.
destruct(YcU _ _ _ _ M)as(m & [= <-] & ->).
change(branch_owners(memory v)root(BranchFrame slot::fs)limit).
apply(YeOu(memory u) (memory v)lo hi root(BranchFrame slot)fs limit limit 32);try assumption;try lia;auto.
Qed.

Lemma Yjn7 {F} (s t:state 64 F)hp fp sp hi br root fs limit :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w 15) ->
Ya s Yw6 br -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
branch_owners(memory s)root(BranchFrame 15::fs)limit ->
evaluate(YalX,s)=(None,t) -> exists prev,Ya t YbF prev /\ branch_owners(memory t)prev fs limit.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain Owners E.
destruct(Ya3 _ _ _ _ E)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(Ybgz,start)=(None,t))in Test.
assert(Words:Ya start YbF root /\ Ya start Yw6 br /\ Ya start Yhp(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].

destruct Owners as(_ & prev & Link & Own).
destruct(YeDQ start t hp fp sp hi br root prev fs M P O B T Link Room Cap Chain Test)as(Prev & High).
exists prev;split;[exact Prev|].
destruct Chain as(_ & Low & Hi & _ & other & Saved & Ch);rewrite Link in Saved;injection Saved as <-.
apply(Yaxa(memory s) (memory t) (w2n root+88)hi prev fs limit limit Ch Own Cap);[lia|].
intros a[L U];apply High;lia.
Qed.
End Qcfn.

Module Qa7S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Import Qcfn.
Definition YdwK slot fs := if slot <? 15 then BranchFrame(slot+1)::fs else fs.
Definition YdKk {F} (s:state 64 F)slot fs limit :=
exists top,Ya s YbF top /\ branch_owners(memory s)top(YdwK slot fs)limit.

Lemma YhPu {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w slot) -> Ya s Yw6 br ->
Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
branch_owners(memory s)root(BranchFrame slot::fs) (w2n hp) ->
evaluate(YbDc,s)=(None,t) -> YdKk t slot fs(w2n hp).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain Owners E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya3 _ _ _ _ E)as(u & Child & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & Occ & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _(Ybcy s br slot Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as(L & G).
assert(High:Yuy s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Ou:branch_owners(memory u)root(BranchFrame slot::fs) (w2n hp)).
{ apply(Yaxa _ _(w2n sp)hi root _ _ _ Chain Owners Cap);[lia|intros a[B _];apply High,B]. }
assert(Tu:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
pose proof(YjP3 u v root(w2n sp)hi _ fs(w2n hp)_ Tu Cap Cu Ou Occ)as Ov.
destruct(Ycdo u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv & Gv & Cv).
assert(Keep:forall key w,Ya s key w -> Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
unfold YdKk,YdwK;destruct(N.ltb_spec slot 15)as[Small|Last].
- exists root;split.
+ exact(proj1(Yd9d v t root(w2n sp)hi slot fs 0 Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor)).
+ exact(YhyK v t root(w2n sp)hi slot fs _ Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Ov Cursor).
- assert(slot=15)by lia;subst slot.
apply(Yjn7 v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply YP;[exact Occ|eapply YP;[exact Child|exact M]].
+ unfold YaL;rewrite Gv,G;exact P.
Qed.
Lemma YkLX {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
branch_owners(memory s)root(BranchFrame slot::fs) (w2n hp) ->
evaluate(Yax4,s)=(None,t) -> YdKk t slot fs(w2n hp).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain Owners E.
destruct(YdH _ _ _ _ _ _ E)as(b & u & Loaded & B & ->).
rewrite(YPb _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdH _ _ _ _ _ _ B)as(i & v & Read & Updates & ->).
assert(T:Ya start YbF root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YPb start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbF root /\ Ya entry(strlit "i") (n2w slot) /\
Ya entry Yw6 br /\ Ya entry(strlit "result")rv /\ Ya entry Yhp(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as(T' & I & Br & R & Md).

destruct(YhPu entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Owners Updates)as(endtop & End & Own).
exists endtop;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact End]]|exact Own].
Qed.

Theorem Yfxa {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
branch_owners(memory s)root(BranchFrame slot::fs) (w2n hp) ->
evaluate(snd YmS,s)=(None,t) -> YdKk t slot fs(w2n hp).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain Owners E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YbDb z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

assert(Oz:branch_owners(memory z)root(BranchFrame slot::fs) (w2n hp)).
{ apply(Yaxa _ _(w2n sp)hi root _ _ _ Chain Owners Cap);[lia|intros a[B _];apply Above,B]. }
destruct(YkLX z u hp fp sp hi br root rv slot fs(YP _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Yhp(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Oz Run)as(endtop & End & Own).
exists endtop;split;[apply YcI;[discriminate|exact End]|exact Own].
Qed.
End Qa7S.

Module QaHN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Fixpoint body_without_continue(p:prog 64) := match p with
| Seq a b | If _ a b => body_without_continue a && body_without_continue b
| Dec _ _ _ b | DecCall _ _ _ _ b => body_without_continue b
| _=>no_loop_control p || ordinary_code p end.
Lemma Yd5F {F} p : body_without_continue p=true ->
forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn[body_without_continue];intros Good st t E;
try solve[apply Bool.orb_true_iff in Good as[A|A];[exact(Ya6A _ A _ _ E)|exact(Yaod _ A _ _ _ E)]].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[o u]eqn:L;injection E as -> _;exact(IHp Good _ _ L).
- apply Bool.andb_true_iff in Good as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:L;[injection E as -> ->;exact(IHp1 A _ _ L)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in Good as[A B];destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u];[destruct r|];try discriminate E;destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:B;injection E as -> _;exact(IHp Good _ _ B).
Qed.
Lemma YcFQ {F} (s t:state 64 F) : evaluate(snd YmS,s)<>(Some panSem.Continue,t).
Proof. apply Yd5F;vm_compute;reflexivity. Qed.

Definition YeGa {F} (s:state 64 F)hp fs mode :=
((mode=2 /\ fs<>@nil witness_frame) \/ Yb6m s mode hp).
Definition YEq {F} (s:state 64 F)hp fp sp root fs mode :=
mapped s /\ YaL s hp fp sp /\ YbK hp fp sp /\
Ya s YbF root /\ Ya s Yhp(n2w mode) /\
witness_chain(memory s) (w2n sp)scratchEnd root fs /\ branch_owners(memory s)root fs(w2n hp) /\
YeGa s hp fs mode.
Definition YW2 {F} (s:state 64 F)rank :=
(rank=0 /\ Ya s go_key(n2w 0)) \/
exists hp fp sp root fs mode,YEq s hp fp sp root fs mode /\
rank=Ynk(w2n sp-w2n fp)fs mode.

Lemma YkPs {F} (s t:state 64 F)hp fp sp root rv slot fs :
YEq s hp fp sp root(BranchFrame slot::fs)0 ->
Ya s(strlit "result")rv -> w2n rv+32<=w2n hp ->
evaluate(snd YmS,s)=(None,t) ->
exists rank,rank<Ynk(w2n sp-w2n fp) (BranchFrame slot::fs)0 /\ YW2 t rank.
Proof.
intros(M & P & O & Top & Md & Ch & Own & _)Child Bound Run.
destruct(proj1 Own)as(br & Br & Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YcgY s t hp fp sp scratchEnd br root rv slot fs(w2n sp-w2n fp)
M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop & frames & mode & T & Mode & Pt & Live & Rank & Cases).
destruct(Yfxa s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner & H & Kept).
unfold Ya in H;rewrite T in H;injection H as <-.
exists(Ynk(w2n sp-w2n fp)frames mode);split;[exact Rank|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
split;[exact(YP _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YdwK in Kept;destruct Cases as[(Lt & _ & -> & ->)|(-> & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.

Lemma YbmI {F} (s t:state 64 F)hp fp sp root fs mode :
YEq s hp fp sp root fs mode -> evaluate(snd YmS,s)=(None,t) ->
exists rank,rank<Ynk(w2n sp-w2n fp)fs mode /\ YW2 t rank.
Proof.
intros Config Run;pose proof Config as(M & P & O & Top & Md & Ch & Own & Kind).
assert(Mt:mapped t)by exact(YP _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(Ye0K s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)
as(next & mode & _ & Pt & Ot & T & Mode & Ct & Ow & Pending & Rank).
eexists;split;[exact Rank|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold YEq;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst root;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & [= <-] & ->).
exists 0;split;[unfold Ynk;lia|left;split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+ destruct f as[|slot];[|exact(YkPs s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
destruct(YbYP s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)
M P O Top Res Md Safe Cap Ch Run)as(prev & T & R & Mode & Pt & Ot & Size & Ct & Rank).
pose proof(YfWM s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
eexists;split;[exact Rank|right;exists(Yaa hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold YEq;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(YemG s t hp fp sp root fs M P O Top Md Ch Own Run)
as(next & sp' & top & fs' & mode & _ & Pt & Ot & T & Mode & Ct & Ow & Next & Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold YEq;repeat first[assumption|split].
Qed.

Theorem YlQq {F} (s:state 64 F)rank :
YW2 s rank -> YcJQ s witness_scan((1+Ydfa)*rank).
Proof.
intros Start r t Run Good;refine(YbiZ _ _ YW2(1+Ydfa)_ rank s r t Start Run Good).
intros z n v res u I Guard NZ Clock Body Nt.
destruct I as[(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- pose proof(YlPM(dec_clock z)res u(proj1 Config)Body Nt)as Charge.
cbn[dec_clock set_clock clock]in Charge;split;[lia|].
destruct res as[exit|].
+ destruct exit;try(unfold Ynk;lia);exfalso;exact(YcFQ _ _ Body).
+ exact(YbmI(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.

Definition YeM8 := (1+Ydfa)*(scratchEnd-scratchStart+2).
Theorem YjUm {F} (s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>YcJQ u witness_scan YeM8).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- YcJQ ?st _ _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t E Nt;pose proof(YlQq entry _ Rank _ _ E Nt)as Price.
assert(Bound:Ynk(w2n sp-w2n fp) []1 <= scratchEnd-scratchStart+2).
{ unfold Ynk;cbn[chain_work];destruct O as(_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];apply N.add_le_mono_r,N.mul_le_mono_l,Bound.
Qed.
End QaHN.

Module QaH.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qay Qa5.
Open Scope N_scope.

Import option.
Import extra.
Section Run.
Context {F : Type}.
Variable charge : prog 64 -> N.
Definition subrun := prog 64 -> state 64 F -> option N.

 
Definition Yi4(lower : subrun) (s : state 64 F)name args
(after_call : shape -> option(result 64) -> state 64 F -> option N) :=
match OPT_MMAP(eval s)args with
| Some vs => match lookup_code(code s)name vs with
| Some(body,(ls,sh)) =>
if clock s =? 0 then Some 0 else
let entry := set_locals ls(dec_clock s)in
let '(r,t) := evaluate(body,entry)in
Yto(lower body entry) (after_call sh r t)
| None => Some 0 end
| None => Some 0 end.

Fixpoint work_layer(lower : subrun) (p : prog 64) (s : state 64 F) {struct p} : option N :=
Ylp(charge p) (
match p with
| Dec x sh e b => match eval s e with
| Some v => if bool_decide(sh=shape_of v)then work_layer lower b(set_locals(locals s |+ (x,v))s)else Some 0
| None => Some 0 end
| Seq l r => match evaluate(l,s)with
| (None,t) => Yto(work_layer lower l s) (work_layer lower r t)
| _ => work_layer lower l s end
| If e l r => match eval s e with
| Some(Val(Word w)) => if negb(bool_decide(w=n2w 0))then work_layer lower l s else work_layer lower r s
| _ => Some 0 end
| While e b => if Yal e s then
let t := dec_clock s in let '(r,u) := evaluate(b,t)in
Yto(work_layer lower b t) (if YmW r then lower p u else Some 0)
else Some 0
| Call kind name args => Yi4 lower s name args(fun _ r t =>
match r,kind with
| Some(Exception eid exn),Some(_,Some(tag,(v,h))) =>
if bool_decide(eid=tag)then match FLOOKUP(eshapes s)eid with
| Some sh => if bool_decide(shape_of exn=sh) && is_valid_value s Local v exn
then lower h(set_var v exn(set_locals(locals s)t))else Some 0
| None => Some 0 end else Some 0
| _,_ => Some 0 end)
| DecCall v sh name args q => Yi4 lower s name args(fun ret r t =>
match r with
| Some(panSem.Return val) => if bool_decide(shape_of val=sh) && bool_decide(shape_of val=ret)
then lower q(set_var v val(set_locals(locals s)t))else Some 0
| _ => Some 0 end)
| _ => Some 0 end).

Fixpoint YbV(depth : nat) : subrun :=
match depth with
| O => work_layer(fun _ _ => None)
| Datatypes.S n => work_layer(YbV n)
end.
Definition source_work p(s : state 64 F) := YbV(N.to_nat(clock s))p s.
Definition priced(x : option N) := exists n,x=Some n.
Lemma YkgB n x : priced x -> priced(Ylp n x).
Proof. intros[k ->];eexists;reflexivity. Qed.
Lemma YeS7 x y : priced x -> priced y -> priced(Yto x y).
Proof. intros[k ->] [j ->];eexists;reflexivity. Qed.

Lemma Yfzp lower s name args after_call cap :
clock s <= cap ->
(forall p t,clock t < cap -> priced(lower p t)) ->
(forall sh r t,clock t < cap -> priced(after_call sh r t)) ->
priced(Yi4 lower s name args after_call).
Proof.
intros cap_ok sub k. unfold Yi4.
destruct(OPT_MMAP _ _)as[vs|]; [|eexists;reflexivity].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]; [|eexists;reflexivity].
destruct(clock s =? 0)eqn:C; [eexists;reflexivity|].
apply N.eqb_neq in C. set(entry:=set_locals ls(dec_clock s)).
assert(less : clock entry < cap)by(change(clock s-1 < cap);lia).
destruct(evaluate(p,entry))as[r t]eqn:E. apply YeS7; [apply sub,less|].
apply k. pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.

Lemma YhrA cap lower :
(forall p t,clock t < cap -> priced(lower p t)) ->
forall p st,clock st <= cap -> priced(work_layer lower p st).
Proof.
intros rec p. induction p;intros st lim;cbn[work_layer];apply YkgB;
try solve[eexists;reflexivity].
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(eexists;reflexivity).
apply IHp,lim.
- destruct(evaluate(p1,st))as[[r|]t]eqn:E; [apply IHp1,lim|].
apply YeS7; [apply IHp1,lim|apply IHp2]. pose proof(evaluate_clock _ _ _ _ E);lia.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(eexists;reflexivity).
destruct(negb _);auto.
- destruct(Yal e st)eqn:G; [|eexists;reflexivity].
unfold Yal in G. destruct(eval st e)as[[[w]|fs|name fs]|];try discriminate.
apply Bool.andb_true_iff in G as[_ C]. apply Bool.negb_true_iff,N.eqb_neq in C.
destruct(evaluate(p,dec_clock st))as[r t]eqn:E. apply YeS7.
+ apply IHp. change(clock st-1<=cap);lia.
+ destruct(YmW r); [apply rec|eexists;reflexivity].
pose proof(evaluate_clock _ _ _ _ E)as L. change(clock t<=clock st-1)in L;lia.
- apply(Yfzp _ _ _ _ _ cap);auto.
intros sh r t small. destruct r as[[]|];try(destruct o as[[rt[[tag[var h]]|]]|]);try(eexists;reflexivity).
repeat match goal with |- context[if ?b then _ else _] => destruct b end;
repeat match goal with |- context[FLOOKUP ?m ?k] => destruct(FLOOKUP m k)end;
repeat match goal with |- context[if ?b then _ else _] => destruct b end;
first[eexists;reflexivity | apply rec,small].
- apply(Yfzp _ _ _ _ _ cap);auto.
intros sh r t small. destruct r as[[]|];try(eexists;reflexivity).
destruct(andb _ _); [apply rec,small|eexists;reflexivity].
Qed.

Theorem YlRp depth p s :
(N.to_nat(clock s)<=depth)%nat -> priced(YbV depth p s).
Proof.
revert p s. induction depth as[|depth IH];intros p s enough;cbn[YbV].
- apply(YhrA 0); [intros;lia|lia].
- apply(YhrA(N.of_nat(S depth))); [intros;apply IH;lia|lia].
Qed.
Theorem YaQ p s : exists k,source_work p s=Some k.
Proof. apply YlRp;lia. Qed.

Lemma Yfka lower p s k :
block_run charge p s=Some k -> work_layer lower p s=Some k.
Proof.
revert s k. induction p;intros st k H;cbn[block_run work_layer]in *;
try discriminate;try exact H.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try exact H.
destruct(block_run charge p _)eqn:B; [rewrite(IHp _ _ B);exact H|discriminate].
- destruct(evaluate(p1,st))as[[r|]t];
destruct(block_run charge p1 st)eqn:A;try discriminate;rewrite(IHp1 _ _ A);try exact H.
destruct(block_run charge p2 t)eqn:B; [rewrite(IHp2 _ _ B);exact H|discriminate].
- destruct(eval st e)as[[[w]|fs|name fs]|];try exact H. destruct(negb _);
match type of H with context[block_run charge ?q ?t] =>
destruct(block_run charge q t)eqn:B; [|discriminate];
match goal with IH : forall _ _,block_run charge q _ = _ -> _ |- _ =>
rewrite(IH _ _ B);exact H end end.
Qed.

Theorem Ye9r p s k :
block_run charge p s=Some k -> source_work p s=Some k.
Proof. unfold source_work;destruct(N.to_nat(clock s));apply Yfka. Qed.

Theorem YlRo g b s k : loop_work charge g b s k ->
forall depth, (N.to_nat(clock s)<=depth)%nat -> YbV depth(While g b)s=Some k.
Proof.
intro W. induction W;intros depth enough.
- destruct depth;cbn[YbV work_layer];rewrite H;unfold Ylp;cbn[option_map];now rewrite N.add_0_r.
- destruct depth;cbn[YbV work_layer];rewrite H,H0,H2;
rewrite(Yfka _ _ _ _ H1);unfold Yto,Ylp;cbn;now rewrite N.add_0_r.
- assert(less:clock t < clock s).
{ pose proof(evaluate_clock _ _ _ _ H0)as L. change(clock t<=clock s-1)in L.
unfold Yal in H. destruct(eval s g)as[[[w]|fs|name fs]|];try discriminate.
apply Bool.andb_true_iff in H as[_ C]. apply Bool.negb_true_iff,N.eqb_neq in C;lia. }
destruct depth as[|d]; [lia|]. cbn[YbV work_layer];rewrite H,H0,H2.
rewrite(Yfka _ _ _ _ H1), (IHW d ltac:(lia)).
unfold Yto,Ylp;cbn;f_equal;lia.
Qed.

Theorem YcBV g b s k : loop_work charge g b s k ->
source_work(While g b)s=Some k.
Proof. intros W;apply YlRo; [exact W|lia]. Qed.
End Run.
End QaH.

Module QdG.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qay Qa5.
Open Scope N_scope.

Import option.
Import extra.
Import QaH.
Section Equations.
Context {F : Type}.
Variable charge : prog 64 -> N.
Definition extends(x y : option N) := forall n,x=Some n -> y=Some n.
Lemma YaNO x : extends x x.
Proof. firstorder. Qed.
Lemma YiHq a x y : extends x y -> extends(Ylp a x) (Ylp a y).
Proof. intros R n H;destruct x; [rewrite(R _ eq_refl);exact H|discriminate]. Qed.
Lemma Yesp x y u v : extends x u -> extends y v -> extends(Yto x y) (Yto u v).
Proof. intros L R n H;destruct x,y;try discriminate;rewrite(L _ eq_refl),(R _ eq_refl);exact H. Qed.

Lemma Yfzo(a b : @subrun F)s name args k h :
(forall p t,extends(a p t) (b p t)) ->
(forall sh r t,extends(k sh r t) (h sh r t)) ->
extends(Yi4 a s name args k) (Yi4 b s name args h).
Proof.
intros A K. unfold Yi4. destruct(OPT_MMAP _ _); [|apply YaNO].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]; [|apply YaNO].
destruct(clock s =? 0); [apply YaNO|]. destruct(evaluate _)as[r t].
now apply Yesp.
Qed.
Lemma Yfkb(a b : @subrun F) :
(forall p t,extends(a p t) (b p t)) ->
forall p t,extends(work_layer charge a p t) (work_layer charge b p t).
Proof.
intros rec p. induction p;intro st;cbn[work_layer];apply YiHq;try apply YaNO.
- destruct(eval st e); [destruct(bool_decide _)|];auto using YaNO.
- destruct(evaluate(p1,st))as[[r|]t];auto using Yesp.
- destruct(eval st e)as[[[w]|fs|name fs]|];try apply YaNO.
destruct(negb _);auto.
- destruct(Yal e st); [|apply YaNO]. destruct(evaluate _)as[r t].
apply Yesp;auto. destruct(YmW r);auto using YaNO.
- apply Yfzo;auto. intros sh r t. destruct r as[[]|];try(destruct o as[[rt[[tag[var h]]|]]|]);try apply YaNO.
repeat match goal with |- context[if ?b then _ else _] => destruct b end;
repeat match goal with |- context[FLOOKUP ?m ?k] => destruct(FLOOKUP m k)end;
repeat match goal with |- context[if ?b then _ else _] => destruct b end;auto using YaNO.
- apply Yfzo;auto. intros sh r t. destruct r as[[]|];try apply YaNO.
destruct(andb _ _);auto using YaNO.
Qed.

Lemma YlRq d : forall p(s : state 64 F),
extends(YbV charge d p s) (YbV charge(S d)p s).
Proof.
induction d;intros;apply Yfkb; [intros q t n H;discriminate|exact IHd].
Qed.

Lemma Yhrz d e : (d<=e)%nat -> forall p(s : state 64 F),
extends(YbV charge d p s) (YbV charge e p s).
Proof.
intro L. induction L;intros p s; [apply YaNO|].
intros k H. apply YlRq,IHL,H.
Qed.

Lemma YlRn d p(s : state 64 F) :
extends(YbV charge d p s) (source_work charge p s).
Proof.
unfold source_work. destruct(Nat.le_ge_cases d(N.to_nat(clock s)))as[L|L].
- apply Yhrz,L.
- destruct(YaQ charge p s)as[k K]. unfold source_work in K.
intros j J. pose proof(Yhrz _ _ L p s k K);congruence.
Qed.

Theorem Ybn p(s : state 64 F) :
source_work charge p s = work_layer charge(source_work charge)p s.
Proof.
destruct(YaQ charge p s)as[k K]. rewrite K.
symmetry. unfold source_work in K. destruct(N.to_nat(clock s))as[|d].
- eapply(Yfkb(fun _ _=>None)); [intros q t n H;discriminate|exact K].
- eapply(Yfkb(YbV charge d)); [apply YlRn|exact K].
Qed.
End Equations.
End QdG.

Module QbP.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qaw QiZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YaFp {F} p := forall(s t:state 64 F)r,mapped s -> Y7 s ->
evaluate(p,s)=(r,t) -> successful r -> Y7 t.
Definition Ybbp {F} f := forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->
forall(s t:state 64 F)v,mapped s -> Y7 s -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> Y7 t.
Definition YMP {F} allow := forall f,allow f=true -> @Ybbp F f.
Import finite_map.
Import string.

Definition YaZF(k:varkind) (key:varname) :=
match k with Local=>true | Global=>bool_decide
(key<>strlit "heap_ptr" /\ key<>strlit "frame_mem_ptr" /\ key<>strlit "scratch_ptr")end.

Lemma Yhsh {F} k key v(s:state 64 F) :
YaZF k key=true -> Y7 s -> Y7(set_kvar k key v s).
Proof.
destruct k;[intros _ A;exact A|].
intros H(hp & fp & sp & (Hp & Fp & Sp) & O);apply bool_decide_spec in H.
exists hp,fp,sp;split;[|exact O];unfold YaL;
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat split;repeat destruct(decide _);intuition congruence.
Qed.

Definition inert_primitive(p:prog 64) := match p with Assign k key _|ShMemLoad _ k key _=>YaZF k key
|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue|panLang.ExtCall _ _ _ _ _=>true|_=>false end.
Fixpoint arena_check(allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>arena_check allow a && arena_check allow b
| Dec _ _ _ b|While _ b=>arena_check allow b
| DecCall _ _ f _ b=>allow f && arena_check allow b
| panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f
| panLang.Call(Some(Some(k,key),None))f _=>allow f && YaZF k key
| _=>inert_primitive p end.
Lemma YjaR {F} p : inert_primitive p=true -> @YaFp F p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
unfold sh_mem_load in E;
repeat first[solve[injection E as <- <-;exact A]|
solve[injection E as <- <-;exact(Yhsh _ _ _ s H A)]|
match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma Yho0 {F} g b : @YaFp F b -> @YaFp F(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(bool_decide _);[injection E as <- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as <- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok || exact I];try solve[injection E as <- <-;contradiction].
all: exact(IH(clock u)ltac:(lia)u eq_refl t r(YP _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.

Lemma YvL {F} allow : @YMP F allow -> forall p,arena_check allow p=true -> @YaFp F p.
Proof.
intros Env p;induction p;cbn[arena_check];try apply YjaR;try apply IHp;try(intros Check;apply Yho0,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;exact A];destruct(bool_decide _);[|injection E as <- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as <- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YP _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all: try apply Bool.andb_true_iff in Check as[Check Safe].
all: destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
all: pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;first[exact Post|exact(Yhsh _ _ _(set_locals(locals st)u)Safe Post)].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YP _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.

Import finite_map.
Import string.
Definition Yp4(allow:mlstring->bool)f :=
match FLOOKUP Yi f with
| Some(_,(p,_))=>if arena_check allow p then fun name=>if decide(name=f)then true else allow name else allow
| None=>allow end.
Lemma YbYL {F} allow f : @YMP F allow -> @YMP F(Yp4 allow f).
Proof.
intros Env;unfold Yp4;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(arena_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(YvL allow Env body Check st t _ M A Run I)end.
Qed.
Lemma YoB {A B:Type} (step:A->B->A) (P:A->Prop) (keep:forall a b,P a -> P(step a b))xs :
forall a,P a -> P(fold_left step xs a).
Proof. induction xs as[|x xs IH];intros a H;[exact H|exact(IH(step a x) (keep a x H))]. Qed.
Definition YbeR {F} := YoB Yp4(@YMP F) (@YbYL F).
End QbP.

Module QJZ.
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

Definition Yc9p := Yh guestFn_sha256_block.
Lemma Ylao : FLOOKUP Yi(strlit "sha256_block") =
Some([(strlit "stp",One);(strlit "blk",One)],(Yc9p,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Definition YcQz := Op Add[Var Local(strlit "blk");panLang.Const(n2w 0)] : exp 64.
Lemma YgpL {F} (s:state 64 F)k a b : eval s a=None -> eval s(panLang.Shift k a b)=None.
Proof. intro E;cbn[eval];rewrite E;reflexivity. Qed.
Lemma Ylap {F} (s t:state 64 F)w value :
memaddrs s=ordinaryDomain -> Ya s(strlit "blk")w ->
evaluate(Yc9p,s)=(Some(panSem.Return value),t) -> YHs w.
Proof.
intros D W E;destruct(Classical_Prop.classic(YHs w))as[H|bad];[exact H|exfalso].
assert(Addr:eval s YcQz=Some(ValWord w)).
{ cbn[YcQz eval extra.OPT_MMAP];rewrite W;
change(Some(ValWord(w+(n2w 0+n2w 0))%w)=Some(ValWord w));rewrite !(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yc0f true s YcQz w D Addr bad)as No.
change(eval s(LoadByte YcQz)=None)in No.
assert(ShiftFail:eval s(panLang.Shift ast.Lsl(LoadByte YcQz) (panLang.Const(n2w 24)))=None)
by(apply YgpL,No).
unfold Yc9p,Yh in E;cbn[guestFn_sha256_block body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval s(Op ?op ?args)] =>
assert(Failed:eval s(Op op args)=None)by
(eapply YcmL;[left;reflexivity|exact ShiftFail]);rewrite Failed in E;discriminate E end.
Qed.

Lemma Ye7j {F} (s t:state 64 F)stp addr w : mapped s -> eval s addr=Some(ValWord w) ->
evaluate(discard "sha256_block" [stp;addr],s)=(None,t) -> YHs w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite V in E;destruct(eval s stp);try discriminate E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Ylao in E;destruct(_ && _)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(Yc9p,?entry)] =>
destruct(evaluate(Yc9p,entry))as[[exit|]u]eqn:B;[destruct exit|];try discriminate E;
exact(Ylap entry u w _(proj2 M)eq_refl B)end.
Qed.
End QJZ.

Module Qb7Q.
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

Import QaC QhQ Qaj QaZw.

Definition YbIe name := Op Add[local_arg name;local_arg "i"].
Definition Ybb6 {F} name(s:state 64 F) := match eval s(YbIe name)with
| Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Definition YeW9 {F} name p := forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) -> exists v,eval s(LoadByte(YbIe name))=Some v.


Lemma Ygfy {F} name p stride(s t:state 64 F)r :
@YeW9 F name p -> counter_effect(strlit "i")p=Some stride ->
counter_effect(strlit name)p=Some 0 -> 0<stride<=4 ->
mapped s -> evaluate(p,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> r=None /\ Ybb6 name t<Ybb6 name s.
Proof.
intros Start Inc Keep Small M Run Active.
destruct(Start s t r Run Active)as[v V].
unfold YbIe,local_arg in V;cbn[eval extra.OPT_MMAP]in V.
destruct(FLOOKUP(locals s) (strlit name))as[[[base]|xs|nm xs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|ys|nm' ys]|]eqn:I;try discriminate V.
pose proof(YaWb s name base idx B I)as A.
assert(Valid:YHs(base+idx)%w).
{ destruct(Classical_Prop.classic(YHs(base+idx)%w))as[ok|bad];[exact ok|].
pose proof(Yc0f true s(YbIe name)_(proj2 M)A bad)as Fail.
cbn[YeGj YbIe local_arg eval extra.OPT_MMAP]in Fail;rewrite B,I in Fail;congruence. }
pose proof(Yor _ _ _ Keep s base B)as K.
pose proof(Yor _ _ _ Inc s idx I)as J.
rewrite Run in K,J;destruct Active as[->| ->];[split;[reflexivity|]|contradiction].
rewrite(proj1 WORD_ADD_0)in K.
unfold Ybb6,YbIe;rewrite A,(YaWb _ _ _ _ K J),WORD_ADD_ASSOC;cbn[ValWord].
unfold YHs in Valid;change heapEnd with 33806089704 in *.
assert(Stride:w2n(n2w stride:word 64)=stride)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(stride<18446744073709551616);lia]).
unfold word_add at 1;rewrite w2n_n2w,Stride,N.mod_small;[lia|change(w2n(base+idx)%w+stride<18446744073709551616);lia].
Qed.

Lemma Ygfl {F} name g p stride : @YeW9 F name p ->
counter_effect(strlit "i")p=Some stride -> counter_effect(strlit name)p=Some 0 ->
0<stride<=4 -> source_cost p=Some 0 ->
@Ysi F(While g p) (1+heapEnd).
Proof.
intros Head Inc Keep Small Cost s r t M E Ok.
set(inv:=fun(st:state 64 F)n=>mapped st /\ n=1+Ybb6 name st).
assert(Bound:clock s<=1*(1+Ybb6 name s)+clock t).
{ eapply(YbiZ g p inv 1);[|split;auto|exact E|exact Ok].
intros st n v ret u[T ->]guard nz pos Run Good;split.
- pose proof(YCX p 0 Cost(dec_clock st))as Price;rewrite Run in Price;cbn[snd dec_clock clock set_clock]in Price;lia.
- destruct ret as[exit|];[destruct exit|];try lia.
+ destruct(Ygfy name _ _(dec_clock st)u _ Head Inc Keep Small T Run(or_intror eq_refl))as[FalseEq _];discriminate FalseEq.
+ exists(1+Ybb6 name u);split;[|split;[exact(YP _ _ _ _ Run T)|reflexivity]].
pose proof(Ygfy name _ _(dec_clock st)u _ Head Inc Keep Small T Run(or_introl eq_refl))as[_ Less];
change(Ybb6 name(dec_clock st))with(Ybb6 name st)in Less;lia. }
assert(Ybb6 name s<=heapEnd)by(unfold Ybb6;destruct(eval s(YbIe name))as[[[w]| | ]|];lia);lia.
Qed.

Definition Yjnc := (1+heapEnd)+((1+heapEnd)+0).
End Qb7Q.

Module Qog.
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

Import QaC QhQ Qaj QaZw.

Import Qb7Q.
Definition YbEq := Yh guestFn_nibble_list_to_compact.
Definition Yai3 := match YbEq with
| Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq(While _ p)_))))=>p | _=>panLang.Skip end.
Lemma YfFW {F} : @YeW9 F "nibs" Yai3.
Proof.
intros s t r E Active;destruct(eval s(LoadByte(YbIe "nibs")))as[v|]eqn:V;[eauto|].
unfold Yai3,YbEq,Yh in E;cbn[guestFn_nibble_list_to_compact body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(StoreByte _ _))in E;cbn[evaluate_body]in E.
pose proof(YgpL s ast.Lsl _(Const(n2w 4))V)as ShiftFail.
match type of E with context[eval s(Op Or ?args)] =>
assert(No:eval s(Op Or args)=None)by(eapply YcmL;[left;reflexivity|exact ShiftFail]);rewrite No in E end.
match type of E with context[eval s ?dst]=>destruct(eval s dst)as[[[w]| | ]|]end;
destruct Active as[->| ->];discriminate E.
Qed.
Definition Yei0 := 0+((1+heapEnd)+0).
Theorem YfFV {F} : @Y2s F(strlit "nibble_list_to_compact")Yei0.
Proof.
apply(YayY _[(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)]YbEq One);
[vm_compute;reflexivity|].
unfold YbEq,Yh;cbn[guestFn_nibble_list_to_compact body].
apply Yapv,Yapv,YayZ;[apply Y9q,Ycsc,Ybe4;reflexivity|].
apply Yapv,YayZ;[apply(Ygfl "nibs" _ _ 2);[exact YfFW|..];vm_compute;repeat split;discriminate || reflexivity|].
apply Y9q,Ycsc,Ybe4;reflexivity.
Qed.
End Qog.

Module QcSB.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Open Scope N_scope.
Import panLang.
Import Qdt Qxv QfX Qp0.
Fixpoint quote_with_loops m(cost:exp 64->prog 64->N) (p:prog 64) :=
match p with
| While g b=>Some(cost g b)
| Dec _ _ _ b=>quote_with_loops m cost b
| Seq a b=>YCC N.add(quote_with_loops m cost a) (quote_with_loops m cost b)
| If _ a b=>YCC N.max(quote_with_loops m cost a) (quote_with_loops m cost b)
| DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>
YCC(fun c n=>1+c+n) (FLOOKUP m f) (quote_with_loops m cost b)
| _=>summarize m p end.
Fixpoint loop_certificates {F} (cost:exp 64->prog 64->N) (p:prog 64) : Prop :=
match p with
| While g b=>@Ysi F p(cost g b)
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>@loop_certificates F cost b
| Seq a b|If _ a b=>@loop_certificates F cost a /\ @loop_certificates F cost b
| _=>True end.
Local Opaque summarize.
Lemma YkoP {F} m(Env:@YK0 F m)cost p n :
@loop_certificates F cost p -> quote_with_loops m cost p=Some n -> @Ysi F p n.
Proof.
revert p n;fix IH 1;intros p n H Q;destruct p;try exact(YblU m Env _ _ Q).
all:cbn[quote_with_loops loop_certificates]in H,Q.
- apply Yapv,IH;assumption.
- destruct(quote_with_loops m cost p1)eqn:A,(quote_with_loops m cost p2)eqn:B;try discriminate Q.
injection Q as <-;apply YayZ;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- destruct(quote_with_loops m cost p1)eqn:A,(quote_with_loops m cost p2)eqn:B;try discriminate Q.
injection Q as <-;apply Yd1X;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- injection Q as <-;exact H.
- destruct o as[[dst[[tag[slot tail]]|]]|];try exact(YblU m Env _ _ Q).
destruct(FLOOKUP m m0)eqn:A,(quote_with_loops m cost tail)eqn:B;try discriminate Q.
injection Q as <-;apply YfdX;[exact(Env _ _ A)|].
apply IH;assumption.
- match type of Q with context[FLOOKUP m ?f]=>destruct(FLOOKUP m f)eqn:A end;destruct(quote_with_loops m cost p)eqn:B;try discriminate Q.
injection Q as <-;apply YcDE;[exact(Env _ _ A)|apply IH;assumption].
Qed.
End QcSB.

Module Qjs.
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

Import QaC QhQ Qaj QaZw.

Import Qa6m Qdz Qd3.
Definition YdmT := Cmp Less(local_arg "i") (Const(n2w 16)) : exp 64.
Definition YeKW := Cmp Equal(local_arg "found") (Const(n2w 0)) : exp 64.
Definition Yd2V(x:exp 64) := Cmp NotEqual(Const(n2w 0))x.
Definition YauW := Op And[Yd2V YdmT;Yd2V YeKW].

Lemma Yd8r {F} (s:state 64 F)v :
eval s YauW=Some(ValWord v) -> v<>n2w 0 ->
exists idx,Ya s(strlit "i")idx /\ YfG idx<Y4s(Const(n2w 16)).
Proof.
intros E NZ;unfold YauW,Yd2V in E.
remember(eval s YdmT)as l eqn:L;remember(eval s YeKW)as f eqn:Found.
cbn[eval extra.OPT_MMAP]in E.
fold(eval s YdmT) (eval s YeKW)in E.
rewrite <-L,<-Found in E.
destruct l as[[[w]| | ]|],f as[[[fval]| | ]|];try discriminate E.
apply(Yape s(strlit "i") (Const(n2w 16))w);[exact(eq_sym L)|].
intro Z;subst w;cbn[word_cmp ValWord]in E;change(bool_decide((n2w 0:word 64)=n2w 0))with true in E;destruct(bool_decide((n2w 0:word 64)=fval))in E;injection E as <-;apply NZ;reflexivity.
Qed.

Definition Yj0 := match first_loop(Yh guestFn__node_rlp_fill)with
| Some(_,b)=>b | None=>panLang.Skip end.
Definition child_step := match first_loop Yj0 with Some(_,b)=>b | None=>panLang.Skip end.


Definition Yh1b := YaFd FEMPTY(strlit "_node_needs_rlp").
Lemma Yh1o {F} : @Ysi F child_step 1.
Proof.
apply(Ybhu Yh1b);[apply YcGV;intros f n L;discriminate L|vm_compute;reflexivity].
Qed.
Definition YfDi := 2*Y4s(Const(n2w 16)).
Theorem Yh1g {F} : @Ysi F(While YauW child_step)YfDi.
Proof.
apply(YfgE YfG(strlit "i")YauW child_step(Y4s(Const(n2w 16)))1).
- intros w L;apply(YTR w 1(Y4s(Const(n2w 16)))L);vm_compute;discriminate || reflexivity.
- apply Yd8r.
- reflexivity.
- exact Yh1o.
Qed.
End Qjs.

Module Qkn.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import QtV Qp0 QqF QbP.
Open Scope N_scope.
Import QfX.
Import Qb7Q.
Import Ast.
Import panLang.
Import Qog Qex QT.
Definition walk_helpers := map strlit["trap_with";"alloc";"node_new_leaf";"mpt_fail";
"node_invalidate";"memeq";"min";"common_prefix_length";
"memzero";"node_new_branch";"_create_branch_from_two_leaves";"node_new_ext";
"_insert_into_leaf";"_split_extension";"scratch_alloc";"memcpy";
"nibbles_concat";"_collapse_branch";"_delete_ext_finish";"scratch_mark";
"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";"rlp_bytes_encoded_len";
"rlp_value_encoded_len";"_node_rlp_begin";"_node_needs_rlp";"node_ref_len";
"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";
"rlp_encode_bytes";"keccak_f1600";"keccak_absorb_block";"keccak256";
"node_hash_cached";"node_write_ref";"_node_rlp_finish";"scratch_release"].
Definition Ya1j := fold_left YaFd walk_helpers(YaOm |+ (strlit "nibble_list_to_compact",Yei0)).
Lemma Yd4l {F} : @YK0 F Ya1j.
Proof. apply(YoB YaFd(@YK0 F) (@YcGV F)),YasG;
[apply Ycoy|apply YfFV]. Qed.
Definition outer_step decl := match first_loop(Yh decl)with Some(_,b)=>b|None=>panLang.Skip end.
Import QcSB Qjs.
Fixpoint outer_loops(p:prog 64) : list(exp 64 * prog 64) :=
match p with While g b=>[(g,b)]
| Seq a b|If _ a b=>outer_loops a++outer_loops b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>outer_loops b
| _=>[]end.
Definition Ypq := snd(nth 1(outer_loops(Yh guestFn__mpt_delete_node_body)) (Const(words.n2w 0),panLang.Skip)).
Definition YehE(_:exp 64) (_:prog 64) := YfDi.

Definition Ya5m := 18446744113562779011.
Definition Ycmc := 18446744073709551622.
Definition Ycdn := 9223372116561230552.
Definition YbGG := 827980480837859644946425631978.
Lemma YlCH :
nested_quote Ya1j(outer_step guestFn__mpt_insert_node)=Some Ya5m /\
nested_quote Ya1j(outer_step guestFn__mpt_delete_node_body)=Some Ycmc /\
nested_quote Ya1j Ypq=Some Ycdn /\
quote_with_loops Ya1j YehE Yj0=Some YbGG.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Ya1j.
Theorem Yd2K {F} :
@Ysi F(outer_step guestFn__mpt_insert_node)Ya5m /\
@Ysi F(outer_step guestFn__mpt_delete_node_body)Ycmc /\
@Ysi F Ypq Ycdn /\
@Ysi F Yj0 YbGG.
Proof.
destruct YlCH as(I & D & U & R);split;[exact(Ybhu Ya1j Yd4l _ _ I)|].
split;[exact(Ybhu Ya1j Yd4l _ _ D)|].
split;[exact(Ybhu Ya1j Yd4l _ _ U)|].
apply(YkoP Ya1j Yd4l YehE Yj0 _);[|exact R].
cbn[Yj0 first_loop Yh guestFn__node_rlp_fill body loop_certificates YehE];
repeat split;exact Yh1g.
Qed.
End Qkn.

Module QdhK.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import QtV Qp0 QqF QbP.
Open Scope N_scope.
Import QfX.
Import Qb7Q.
Definition YjMD := YaFd(YaOm |+ (strlit "key_to_nibbles",Yjnc)) (strlit "mpt_nibble_key").



Definition YlCG del ins fill := fold_left YaFd
(map strlit["scratch_mark";"scratch_release";"_mpt_delete_node";"mpt_set";
"mpt_fail";"node_rlp";"node_hash";"mpt_root"])
(YjMD |+ (strlit "_mpt_delete_node_body",del) |+ (strlit "_mpt_insert_node",ins)
|+ (strlit "_node_rlp_fill",fill)).













Local Opaque YlCG.
End QdhK.

Module QhB.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import QtV Qp0 QqF QbP.
Open Scope N_scope.
Import QfX.
Import Qb7Q.
Import Ast.
Import panLang.
Import Qog Qex QT.
Import panSem panProps.
Import words.
Import QcSB Qjs Qkn QdhK QmR QQ.









 





Definition traversal_quote p n := quote_with_loops Ya1j(fun _ _=>n) (Yh p).

Import Qxv.
Definition Yyv key := Cmp asm.NotEqual(Var Local(strlit key)) (Const(n2w 0)):exp 64.
Definition Yff := Yyv "go".
Definition YjV := Yyv "top".








Local Opaque Ya1j.
End QhB.

Module Qb3.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaH QdG Qa5 Qay.
Open Scope N_scope.

 
Theorem YnI {F} charge g body(inv:state 64 F -> N -> Prop)price
(step:forall s n v r u,inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k -> k<=price) /\
match r with
| None | Some panSem.Continue => exists m,m<n /\ inv u m
| _ => 0<n end) :
forall n s r t,inv s n -> evaluate(While g body,s)=(r,t) -> r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as <-;lia|].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as[bound next].
destruct(YaQ charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite <- Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[injection W as <-;nia].
all: destruct next as(m & smaller & next);
destruct(YaQ charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as <-;nia.
Qed.

Import QhB QQ.
Definition Ycm {F} charge p budget :=
forall(s:state 64 F)r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work charge p s=Some k -> k<=budget.
End Qb3.

Module Qoy.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qay Qa5.
Open Scope N_scope.

Import option.
Import extra.
Import QaH Qdt QhQ.
Section Loops.
Variable charge : prog 64 -> N.

 
Fixpoint loop_prices(p:prog 64) : option(N*N) :=
let pair a b combine := match loop_prices a,loop_prices b with
| Some(x,i),Some(y,j)=>Some(charge p+combine x y,N.max i j)
| _,_=>None end in
match p with
| Dec _ _ _ q=>option_map(fun '(x,i)=>(charge p+x,i)) (loop_prices q)
| Seq a b=>pair a b N.add
| If _ a b=>pair a b N.max
| While _ b=>option_map(fun '(x,i)=>(charge p,N.max(charge p+x)i)) (loop_prices b)
| Call _ _ _|DecCall _ _ _ _ _=>None
| _=>Some(charge p,0)end.

Context {F:Type}.
Definition YcXc(f:@subrun F)p :=
forall base rate s k,loop_prices p=Some(base,rate) -> f p s=Some k ->
k<=base+rate*(clock s-clock(snd(evaluate(p,s)))).

Lemma Yjzn lower :
(forall p,YcXc lower p) -> forall p,YcXc(work_layer charge lower)p.
Proof.
intros rec p;induction p;intros base rate st k Q W;cbn[loop_prices]in Q;cbn[work_layer]in W;
try discriminate Q;try solve[injection Q as <- <-;injection W as <-;lia].
- destruct(loop_prices p)as[[b i]|]eqn:B;[|discriminate Q];injection Q as <- <-.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e)as[v|];[destruct(bool_decide _)|];try solve[injection W as <-;cbn[snd];nia].
destruct(work_layer charge lower p _)as[n|]eqn:N;[|discriminate W].
pose proof(IHp _ _ _ _ B N)as H. destruct(evaluate(p,_));injection W as <-.
cbn[snd clock set_locals]in *;lia.
- destruct(loop_prices p1)as[[b i]|]eqn:A,(loop_prices p2)as[[c j]|]eqn:B;try discriminate Q.
injection Q as <- <-. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(work_layer charge lower p1 st)as[x|]eqn:X;try pose proof(IHp1 _ _ st x A X)as L;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;rewrite ?E in L;cbn[snd]in L.
+ injection W as <-;cbn[snd];nia.
+ destruct(work_layer charge lower p2 t)as[y|]eqn:Y;[|discriminate W].
pose proof(IHp2 _ _ t y B Y)as R. destruct(evaluate(p2,t))as[res u]eqn:D.
pose proof(evaluate_clock _ _ _ _ E);pose proof(evaluate_clock _ _ _ _ D).
injection W as <-;cbn[snd]in *;nia.
- destruct(loop_prices p1)as[[b i]|]eqn:A,(loop_prices p2)as[[c j]|]eqn:B;try discriminate Q.
injection Q as <- <-. rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection W as <-;cbn[snd];nia].
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer charge lower q t)as[n|]eqn:X;[|discriminate W];
match goal with IH:YcXc _ q,P:loop_prices q=Some(_,_) |- _ =>
pose proof(IH _ _ _ _ P X)end end;
injection W as <-;nia.
- destruct(loop_prices p)as[[b i]|]eqn:B;[|discriminate Q];injection Q as <- <-.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
unfold Yal in W. destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection W as <-;cbn[snd];nia].
destruct(negb(bool_decide _));[|injection W as <-;cbn[snd];nia].
destruct(clock st=?0)eqn:Z;[injection W as <-;cbn[snd];nia|apply N.eqb_neq in Z];cbn[andb negb]in W.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:X;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp _ _ _ _ B X)as L;rewrite E in L.
pose proof(evaluate_clock _ _ _ _ E)as T;cbn[clock dec_clock set_clock snd]in L,T.
destruct r as[res|];[destruct res|];cbn[YmW]in W;
try solve[injection W as <-;cbn[snd];nia].
all:destruct(lower(While e p)t)as[y|]eqn:Y;[|discriminate W].
all:assert(P:loop_prices(While e p)=Some(charge(While e p),N.max(charge(While e p)+b)i))
by(cbn[loop_prices];now rewrite B);
pose proof(rec _ _ _ _ _ P Y)as R;
destruct(evaluate(While e p,t))as[out u]eqn:D;
pose proof(evaluate_clock _ _ _ _ D);
injection W as <-;cbn[snd]in *;nia.
Qed.

Theorem Yas0 p : YcXc(source_work charge)p.
Proof.
intros b i st k Q W.
assert(all_depth:forall d p,YcXc(YbV charge d)p).
{ induction d;apply Yjzn;[intros q x j t n _ H;discriminate H|exact IHd]. }
exact(all_depth _ _ _ _ _ _ Q W).
Qed.
End Loops.

Definition YaWW charge g b :=
let p:=While g b in match loop_prices charge p,summarize FEMPTY p with
| Some(_,rate),Some ticks=>Some(rate*ticks)
| _,_=>None end.
Import QN.
Lemma YbVS {F} charge g b extra(s:state 64 F)k :
YaWW charge g b=Some extra -> code s=Yi ->
source_work charge(While g b)s=Some k -> k<=charge(While g b)+extra.
Proof.
intros Q C W. unfold YaWW in Q.
destruct(loop_prices charge(While g b))as[[base rate]|]eqn:P,
(summarize FEMPTY(While g b))as[ticks|]eqn:T in Q;try discriminate Q.
injection Q as <-. pose proof(Yas0 charge _ _ _ s k P W)as bound.
pose proof(Yhey FEMPTY ltac:(intros f n bad;discriminate bad)_ _ T s C)as clock_bound.
cbn[loop_prices]in P;destruct(loop_prices charge b)as[[x y]|];[injection P as <- _|discriminate P].
nia.
Qed.
End Qoy.

Module Qa0L.
Import Base Classical.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qa5 QU Qdz Qd3 Qdt QtJ Qa6m.
Open Scope N_scope.

Section Bound.
Context {F:Type}.
Variable I:state 64 F->Prop.
Hypothesis dec_inv : forall st,I st -> I(dec_clock st).
Hypothesis exec_inv : forall p st r u,I st -> evaluate(p,st)=(r,u) -> I u.
Variable charge:prog 64->N.
Lemma YfX2 project key guard body limit b
(next:forall w:word 64,project w<limit -> project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(price:forall st k,I st -> source_work charge body st=Some k -> k<=b) :
forall s k,I s -> source_work charge(While guard body)s=Some k ->
k<=charge(While guard body)+(charge(While guard body)+b)*limit.
Proof.
set(remaining:=fun st:state 64 F=>limit-Yuf project st key).
assert(ranked:forall n s k,remaining s=n -> I s -> source_work charge(While guard body)s=Some k ->
k<=charge(While guard body)+(charge(While guard body)+b)*n).
{ induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros st k <- valid W. rewrite Ybn in W;cbn[work_layer]in W.
unfold Yal in W. destruct(eval st guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in W;[injection W as <-;lia|].
destruct(clock st=?0);cbn[negb]in W;[injection W as <-;lia|].
destruct(taken _ _ G ltac:(intro A;apply(proj2(bool_decide_spec _))in A;congruence))as(w & Word & Lt).
pose proof(YhS _ _ _ stride(dec_clock st)w Word)as delta.
destruct(evaluate(body,dec_clock st))as[r u]eqn:E;rewrite ?E in delta.
rewrite <-Ybn in W.
destruct(YaQ charge body(dec_clock st))as[j J];rewrite J in W.
pose proof(price _ _(dec_inv st valid)J)as small.
assert(rank:remaining st=limit-project w)by(unfold remaining;now rewrite(YvB project _ _ _ Word)).
destruct r as[r|];[destruct r|];cbn[YmW]in W;
try solve[contradiction|injection W as <-;nia].
assert(rank':remaining u=limit-(project w+1))by(unfold remaining;rewrite(YvB project _ _ _ delta);now rewrite next).
destruct(YaQ charge(While guard body)u)as[m M];rewrite M in W.
pose proof(IH(remaining u)ltac:(lia)u m eq_refl(exec_inv _ _ _ _(dec_inv _ valid)E)M).
injection W as <-;nia. }
intros s k valid W. pose proof(ranked _ _ _ eq_refl valid W).
assert(remaining s<=limit)by(unfold remaining;lia);nia.
Qed.

Definition Yagh(g:exp 64)body b :=
let price key limit:=if limit <? dimword 64 then match nested_stride key body with
| Some 1=>Some((charge(While g body)+b)*limit) | _=>None end else None in
match g with Cmp Lower(Var Local key)rhs=>price key(YaIb rhs)
| Cmp Less(Var Local key)rhs=>price key(Y4s rhs) | _=>None end.
Lemma YjjD g body b extra :
Yagh g body b=Some extra ->
(forall st k,I st -> source_work charge body st=Some k -> k<=b) ->
forall st k,I st -> source_work charge(While g body)st=Some k -> k<=charge(While g body)+extra.
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[Yagh]in Q;match type of Q with context[?l <? ?u] => destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as <-.
- eapply(YfX2 w2n);[| |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+ intros st v G nz. destruct(lower_true _ _ _ _ G nz)as(w & upper & W & U & L).
exists w;split;[exact W|pose proof(YbJq _ _ _ U);lia].
- eapply(YfX2 YfG);[| |exact S|exact B].
+ intros;apply(YTR _ 1(Y4s g2));lia.
+ intros;eapply Yape;eassumption.
Qed.
End Bound.
End Qa0L.

Module QG9.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qay Qa5.
Open Scope N_scope.

Import option.
Import extra.
Import QaH QdG QN QhQ.
Import mlstring.
Import string.
Import Ast.
Import QT Qdt.

Import Qoy Qa0L.
Section Quote.
Variable charge : prog 64 -> N.
Fixpoint quote_layer(callee:mlstring -> option N) (p:prog 64) : option N :=
Ylp(charge p) (match p with
| Dec _ _ _ b=>quote_layer callee b
| Seq x y=>Yto(quote_layer callee x) (quote_layer callee y)
| If _ x y=>YCC N.max(quote_layer callee x) (quote_layer callee y)
| While g b=>match YaWW charge g b with Some n=>Some n | None=>
match quote_layer callee b with Some n=>Yagh charge g b n | None=>None end end
| Call(Some(_,Some(_,(_,h))))f _ | DecCall _ _ f _ h =>
Yto(callee f) (quote_layer callee h)
| Call _ f _=>callee f
| _=>Some 0 end).
Fixpoint guest_quote_from(seed:mlstring->option N) (depth:nat) (p:prog 64) :=
quote_layer(fun name=>match seed name with
| Some k=>Some k
| None=>match depth with
| O=>None
| Datatypes.S d=>match FLOOKUP Yi name with
| Some(_, (b,_))=>guest_quote_from seed d b | None=>None end end end)p.
Definition Ybsd := guest_quote_from(fun _=>None).

Context {F:Type}.
Section Domain.
Variable accept : (word 64->Prop)->Prop.
Definition admissible(s:state 64 F) := code s=Yi /\ accept(memaddrs s).
Lemma Yd8Z p s r t : evaluate(p,s)=(r,t) -> admissible s -> admissible t.
Proof. intros E[C D];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|rewrite(proj1(evaluate_invariants _ _ _ _ E));exact D]. Qed.
Definition Yeel p price := forall(s:state 64 F)k,admissible s ->
source_work charge p s=Some k -> k<=price.
Definition YcJC(callee:mlstring->option N) :=
forall f args p sh price,FLOOKUP Yi f=Some(args,(p,sh)) ->
callee f=Some price -> Yeel p price.
Local Opaque Yi source_work evaluate YaWW Yagh.
Lemma YefF callee(sound:YcJC callee) (s:state 64 F)name args cont price extra :
admissible s -> callee name=Some price ->
(forall sh r t k,admissible t -> cont sh r t=Some k -> k<=extra) ->
forall n,Yi4(source_work charge)s name args cont=Some n -> n<=price+extra.
Proof.
intros C Q post n W;unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;lia].
unfold lookup_code in W;rewrite(proj1 C)in W.
destruct(FLOOKUP Yi name)as[[ps[b ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia]. destruct(clock s=?0);[injection W as <-;lia|].
match type of W with context[evaluate(b,?entry)] => set(st:=entry)in * end.
destruct(evaluate(b,st))as[r t]eqn:E.
destruct(source_work charge b st)as[j|]eqn:J, (cont ret r t)as[h|]eqn:H;try discriminate W.
pose proof(sound _ _ _ _ _ L Q st _ C J).
pose proof(post _ _ _ _(Yd8Z _ _ _ _ E C)H).
injection W as <-;lia.
Qed.

Lemma YgKl callee : YcJC callee -> forall p price,
quote_layer callee p=Some price -> Yeel p price.
Proof.
intros sound p;revert p;fix IH 1;intros p price Q st k C W.
pose proof W as original. rewrite Ybn in W;destruct p;cbn[quote_layer]in Q;cbn[work_layer]in W;
try discriminate Q;try solve[rewrite Q in W;congruence || (injection W as <-;lia)].
- destruct(quote_layer callee p)as[n|]eqn:G;[|discriminate Q].
injection Q as <-. destruct(eval st e)as[v|];[destruct(bool_decide _)|];try solve[injection W as <-;lia].
rewrite <-Ybn in W. destruct(source_work charge p _)as[j|]eqn:J;[|discriminate W].
pose proof(IH _ _ G(set_locals(locals st |+ (m,v))st)_ C J);injection W as <-;lia.
- destruct(quote_layer callee p1)as[a|]eqn:A,(quote_layer callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(evaluate(p1,st))as[[r|]t]eqn:E;rewrite <-?Ybn in W;
destruct(source_work charge p1 st)as[i|]eqn:I;try discriminate W;pose proof(IH _ _ A _ _ C I).
+ injection W as <-;lia.
+ destruct(source_work charge p2 t)as[j|]eqn:J;[|discriminate W].
pose proof(IH _ _ B _ _(Yd8Z _ _ _ _ E C)J);injection W as <-;lia.
- destruct(quote_layer callee p1)as[a|]eqn:A,(quote_layer callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection W as <-;lia].
destruct(negb _);rewrite <-Ybn in W;
match type of W with context[source_work _ ?q ?t] =>
destruct(source_work charge q t)eqn:J;[|discriminate W];
match goal with G:quote_layer callee q=Some _ |- _ =>pose proof(IH _ _ G _ _ C J)end end;
injection W as <-;lia.
- destruct(YaWW charge e p)as[extra|]eqn:Qloop in Q.
+ injection Q as <-. exact(YbVS _ _ _ _ st k Qloop(proj1 C)original).
+ destruct(quote_layer callee p)as[b|]eqn:child in Q;[|discriminate Q].
destruct(Yagh charge e p b)as[extra|]eqn:P in Q;[|discriminate Q]. injection Q as <-.
eapply(YjjD admissible(fun t H=>H : admissible(dec_clock t)) (fun q t r u A E=>Yd8Z _ _ _ _ E A)_ _ _ _ _ P);[exact(IH _ _ child)|exact C|exact original].
- destruct(callee m)as[a|]eqn:A;destruct o as[[dest[[tag[v h]]|]]|];try discriminate Q.
all: try(destruct(quote_layer callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as <-.
all: match type of W with context[Yi4 _ _ _ _ ?cont] =>
destruct(Yi4(source_work charge)st m l cont)as[j|]eqn:J;[|discriminate W];
injection W as <- end.
all: try solve[assert(Z:j<=a+0)by(eapply(YefF _ sound _ _ _ _ _ _ C A);[|exact J];intros ret r t z Code H;destruct r as[[]|];injection H as <-;lia);lia].
assert(j<=a+b).
{ eapply(YefF _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as[[]|];try(injection H as <-;lia).
destruct(bool_decide _);[destruct(FLOOKUP _ _);[destruct(andb _ _)|]|];try(injection H as <-;lia).
match type of H with source_work _ _ ?entry=_ => exact(IH _ _ B entry _ Code H)end. }
lia.
- destruct(callee m0)as[a|]eqn:A,(quote_layer callee p)as[b|]eqn:B;try discriminate Q.
injection Q as <-. match type of W with context[Yi4 _ _ _ _ ?cont] =>
destruct(Yi4(source_work charge)st m0 l cont)as[j|]eqn:J;[|discriminate W]end.
assert(j<=a+b).
{ eapply(YefF _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as[[]|];try(injection H as <-;lia).
destruct(andb _ _);[|injection H as <-;lia]. match type of H with source_work _ _ ?entry=_ => exact(IH _ _ B entry _ Code H)end. }
injection W as <-;lia.
Qed.
Theorem YiZg seed :
YcJC seed -> forall depth p price,guest_quote_from seed depth p=Some price -> Yeel p price.
Proof.
intros S depth;induction depth as[|d IH];intros p n;cbn[guest_quote_from];apply YgKl.
- intros f args q ret price found Q. cbn beta in Q. destruct(seed f)eqn:P in Q;[injection Q as <-;exact(S _ _ _ _ _ found P)|discriminate Q].
- intros f args q ret price found Q. cbn beta in Q. destruct(seed f)eqn:P in Q;[injection Q as <-;exact(S _ _ _ _ _ found P)|]. rewrite found in Q;exact(IH _ _ Q).
Qed.
End Domain.
Theorem YZv depth p price :
Ybsd depth p=Some price -> forall(s:state 64 F)k,code s=Yi ->
source_work charge p s=Some k -> k<=price.
Proof.
intros Q s k C W;exact(YiZg(fun _=>True) (fun _=>None)ltac:(intros f args q ret n found bad;discriminate bad)depth p price Q s k(conj C Logic.I)W).
Qed.
End Quote.
Example YdCc :
Ybsd YI 1(Yh guestFn_op_jumpdest)=Some 54.
Proof. vm_compute;reflexivity. Qed.
End QG9.

Module Qbp.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qay Qa5.
Open Scope N_scope.

Import option.
Import extra.
Import QG9 Qdt QN QaH QdG QT QU.
Import string.
Import mlstring.

Import Ast.

Definition dispatch_guard(op:word 64) (e:exp 64) : option bool :=
match e with Cmp c(Var Local x) (panLang.Const w) =>
if bool_decide(x=strlit "op")then Some(asm.word_cmp c op w)else None
| _=>None end.

Lemma Yepk {F} op e b(s:state 64 F) :
Ya s(strlit "op")op -> dispatch_guard op e=Some b ->
eval s e=Some(ValWord(if b then n2w 1 else n2w 0)).
Proof.
intros local G;destruct e;try discriminate G.
destruct e1;try discriminate G. destruct v;try discriminate G.
destruct e2;try discriminate G. cbn[dispatch_guard]in G.
destruct(bool_decide _)eqn:E;[|discriminate G]. apply bool_decide_spec in E;subst.
injection G as <-. cbn[eval];rewrite local;reflexivity.
Qed.

 
Definition route := (N * option(prog 64))%type.
Definition YcGW n(r:route) : route := (n+fst r,snd r).
Definition YcKy(a b:prog 64) :=
match a,b with panLang.Call _ _ _,panLang.Return _=>true | _,_=>false end.

Fixpoint YfR(op:word 64) (p:prog 64) : option route :=
match p with
| panLang.Skip=>Some(YI p,None)
| panLang.Return _|Raise _ _=>Some(0,Some p)
| If e l r=>match dispatch_guard op e with
| Some b=>option_map(YcGW(YI p)) (if b then YfR op l else YfR op r)
| None=>None end
| Seq a b=>if YcKy a b then Some(0,Some p)else
match YfR op a with
| Some(n,None)=>option_map(YcGW(YI p+n)) (YfR op b)
| Some(n,Some q)=>Some(YI p+n,Some q)
| None=>None end
| _=>None end.

Definition YczU {F} (p:prog 64) (s:state 64 F) (r:route) :=
match r with
| (n,None)=>evaluate(p,s)=(None,s) /\ source_work YI p s=Some n
| (n,Some leaf)=>fst(evaluate(leaf,s))<>None /\ evaluate(p,s)=evaluate(leaf,s) /\
source_work YI p s=Ylp n(source_work YI leaf s)
end.

Lemma YgVx {F} e(s:state 64 F) : fst(evaluate(panLang.Return e,s))<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];discriminate. Qed.
Lemma YkoY {F} id e(s:state 64 F) : fst(evaluate(Raise id e,s))<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s e);try discriminate;
destruct(andb _ _);discriminate. Qed.
Lemma YhTA {F} a b(s:state 64 F) : YcKy a b=true -> fst(evaluate(Seq a b,s))<>None.
Proof.
destruct a,b;try discriminate;intros _;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate _)as[[r|]u];[discriminate|apply YgVx].
Qed.

Lemma Ye3d {F} p(s:state 64 F) : fst(evaluate(p,s))<>None -> YczU p s(0,Some p).
Proof.
intros exit;split;[exact exit|split;[reflexivity|]].
destruct(YaQ YI p s)as[k ->];reflexivity.
Qed.

Lemma Yd53 {F} a b(s:state 64 F) :
source_work YI(Seq a b)s=
Ylp(YI(Seq a b)) (match evaluate(a,s)with
| (None,t)=>Yto(source_work YI a s) (source_work YI b t)
| _=>source_work YI a s end).
Proof. rewrite Ybn;cbn[work_layer];destruct(evaluate _)as[[r|]t];now rewrite <-!Ybn. Qed.

Lemma Ye3f {F} p q(s:state 64 F)r n :
YczU q s r -> evaluate(p,s)=evaluate(q,s) ->
source_work YI p s=Ylp n(source_work YI q s) ->
YczU p s(YcGW n r).
Proof.
destruct r as[k[leaf|]];cbn[YczU YcGW fst snd];intros H E W.
- destruct H as[exit[run price]];split;[exact exit|split;[congruence|]].
destruct(YaQ YI leaf s)as[j J];rewrite W,price,J.
unfold Ylp;cbn[option_map];f_equal;lia.
- destruct H as[run price];split;[congruence|rewrite W,price;reflexivity].
Qed.

Theorem YkK {F} op p r :
YfR op p=Some r -> forall s:state 64 F,Ya s(strlit "op")op -> YczU p s r.
Proof.
revert r;induction p;intros route R st local;cbn[YfR]in R;try discriminate R.
- injection R as <-;split;[rewrite evaluate_eqn;reflexivity|].
rewrite Ybn;reflexivity.
- destruct(YcKy p1 p2)eqn:leaf;[injection R as <-;apply Ye3d,YhTA,leaf|].
destruct(YfR op p1)as[[n[q|]]|]eqn:A;try discriminate R.
+ injection R as <-. change(YczU(Seq p1 p2)st(YcGW(YI(Seq p1 p2)) (n,Some q))).
specialize(IHp1 _ eq_refl st local). pose proof IHp1 as[exit[same W]].
apply(Ye3f _ p1);[exact IHp1| |].
* rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,same.
destruct(evaluate(q,st))as[[res|]u];[reflexivity|contradiction].
* rewrite Yd53,same. destruct(evaluate(q,st))as[[res|]u];[reflexivity|contradiction].
+ destruct(YfR op p2)as[rest|]eqn:B;[|discriminate R].
injection R as <-. destruct(IHp1 _ eq_refl st local)as[pass work].
apply(Ye3f _ p2);[exact(IHp2 _ eq_refl st local)| |].
* rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];now rewrite fix_clock_evaluate,pass.
* rewrite Yd53,pass,work. destruct(YaQ YI p2 st)as[j ->].
change(Some(YI(Seq p1 p2)+(n+j))=Some((YI(Seq p1 p2)+n)+j));now rewrite N.add_assoc.
- destruct(dispatch_guard op e)as[b|]eqn:G;[|discriminate R].
pose proof(Yepk _ _ _ _ local G)as guard.
destruct b;match type of R with context[YfR op ?p] =>
destruct(YfR op p)as[rest|]eqn:A;[|discriminate R];
injection R as <-;apply(Ye3f _ p);
[first[exact(IHp1 _ eq_refl st local)|exact(IHp2 _ eq_refl st local)]|
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite guard;reflexivity|
rewrite(Ybn _(If _ _ _));cbn[work_layer];rewrite guard;rewrite(Ybn _ p);reflexivity]end.
- injection R as <-;apply Ye3d,YkoY.
- injection R as <-;apply Ye3d,YgVx.
Qed.

Definition dispatcher := Yh guestFn_op_dispatch.
Definition dispatch_price op depth :=
match YfR(n2w op)dispatcher with
| Some(n,Some p)=>Ylp n(Ybsd YI depth p)
| _=>None end.

Local Opaque dispatcher Yi.
Theorem YfQR {F} op depth price(s:state 64 F)k :
dispatch_price op depth=Some price -> code s=Yi -> Ya s(strlit "op") (n2w op) ->
source_work YI dispatcher s=Some k -> k<=price.
Proof.
intros P C local W. unfold dispatch_price in P. destruct(YfR(n2w op)dispatcher)as[[n[p|]]|]eqn:R in P;try discriminate P.
destruct(Ybsd YI depth p)as[q|]eqn:Q in P;[|discriminate P].
injection P as <-. destruct(YkK _ _ _ R s local)as[_[_ H]].
destruct(YaQ YI p s)as[j J].
pose proof(YZv _ _ _ _ Q s _ C J). rewrite J in H;rewrite H in W;injection W as <-;lia.
Qed.

Example jumpdest_dispatch_price : dispatch_price 91 2=Some 217.
Proof. vm_compute;reflexivity. Qed.
Example stop_dispatch_price : dispatch_price 0 2=Some 43.
Proof. vm_compute;reflexivity. Qed.

Definition YfRe(p:prog 64) :=
match p with Seq(panLang.Call _ _ _) (panLang.Return _) | Raise _ _=>true | _=>false end.
Definition Ye3b limit opcode :=
match YfR(n2w(N.of_nat opcode))dispatcher with
| Some(n,Some p)=>YfRe p && (n<=?limit)
| _=>false end.
Definition YyO := List.seq 0 256.
Example checked_dispatch_routes : List.forallb(Ye3b 183)YyO=true.
Proof. vm_compute;reflexivity. Qed.
End Qbp.

Module QxH.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qay Qa5.
Open Scope N_scope.

Import option.
Import extra.
Import QaH Qdt QhQ.
Import Qoy.
Import QT.
Import Ast.
Example memory_loop_prices :
loop_prices YI(Yh guestFn_memcpy)=Some(38,96) /\
loop_prices YI(Yh guestFn_memzero)=Some(36,65).
Proof. vm_compute;split;reflexivity. Qed.

Import QU Qiz.
Import string.
Import mlstring.
Import finite_map.
Import QN QG9.
Import SourceSemantics.
Definition YdGc name :=
if bool_decide(name=strlit "memcpy")then Some(38+96*39853227350)else
if bool_decide(name=strlit "memzero")then Some(36+65*39853227350)else None.
Lemma Ygol {F} :
@YcJC YI F(fun D=>D=ordinaryDomain)YdGc.
Proof.
intros name args p ret price L Q.
unfold YdGc in Q;destruct(bool_decide _)eqn:C in Q.
- apply bool_decide_spec in C;subst name;rewrite(proj2 scan_code_lookup)in L;injection L as _ <- _.
injection Q as <-. intros s k[_ D]W.
pose proof(Yas0 YI _ _ _ s k(proj1 memory_loop_prices)W).
pose proof(Ydx6 _(proj1 checked_memory_routines)s D);lia.
- destruct(bool_decide _)eqn:Z in Q;[|discriminate Q]. apply bool_decide_spec in Z;subst name.
rewrite(proj1 scan_code_lookup)in L;injection L as _ <- _.
injection Q as <-. intros s k[_ D]W.
pose proof(Yas0 YI _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(Ydx6 _(proj2 checked_memory_routines)s D);lia.
Qed.

Lemma YeIS {F} (s:state 64 F)size k :
size+32<dimword 64 -> Ya s(strlit "n") (n2w size) ->
source_work YI(Yh guestFn_memcpy)s=Some k ->
k<=38+96*(size/8+size mod 8).
Proof.
intros cap arg W. pose proof(YcSf _ s _(proj1 actual_scans)cap arg)as C.
rewrite YdVc in C.
pose proof(Yas0 YI _ _ _ s k(proj1 memory_loop_prices)W);lia.
Qed.
End QxH.

Module Qb6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

 
Section LoopPolicy.
Variable loop : exp 64 -> prog 64 -> option N.
Fixpoint normal_quote_using(callee:mlstring->option N) (p:prog 64) :=
Ylp(YI p) (match p with
| Dec _ _ _ b=>normal_quote_using callee b
| Seq a b=>Yto(normal_quote_using callee a) (normal_quote_using callee b)
| If _ a b=>YCC N.max(normal_quote_using callee a) (normal_quote_using callee b)
| DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>
Yto(callee f) (normal_quote_using callee b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).

Fixpoint loop_obligations {F} (p:prog 64) : Prop := match p with
| Seq a b|If _ a b=>@loop_obligations F a /\ @loop_obligations F b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>@loop_obligations F b
| While g b=>forall extra,loop g b=Some extra -> @Ycm F YI p(YI p+extra)
| _=>True end.
End LoopPolicy.

Definition Ydk {F} (callee:mlstring->option N) := forall name args p sh n,
FLOOKUP Yi name=Some(args,(p,sh)) -> callee name=Some n -> @Ycm F YI p n.
Local Opaque Yi evaluate source_work YaWW.
Lemma YAk {F} loop callee : @Ydk F callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> @Ycm F YI p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite Ybn in W. destruct p;cbn[normal_quote_using]in Q;cbn[loop_obligations]in checked;cbn[work_layer]in W;
try solve[rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(normal_quote_using loop callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as <-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as <-;lia].
rewrite <-Ybn in W. match type of W with context[source_work _ _ ?entry] =>
destruct(YaQ YI p entry)as[j J];rewrite J in W;
destruct(evaluate(p,entry))as[z u]eqn:B;injection E as <- _;
pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as <-;lia.
- destruct checked as[left right]. destruct(normal_quote_using loop callee p1)as[a|]eqn:A,(normal_quote_using loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p1 s)as[j J];rewrite J in W.
+ injection E as <- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as <-;change(1+j<=1+(a+b));lia.
+ destruct(YaQ YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L ltac:(discriminate)J).
pose proof(IH _ _ right B u _ _ _(YP _ _ _ _ L M)E good H).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
- destruct checked as[left right]. destruct(normal_quote_using loop callee p1)as[a|]eqn:A,(normal_quote_using loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as <-;lia].
destruct(negb _);rewrite <-Ybn in W;
match type of E with evaluate(?q,_)=_ =>
destruct(YaQ YI q s)as[j J];rewrite J in W;
first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;
injection W as <-;lia.
- destruct(loop e p)as[a|]eqn:P;[|discriminate Q].
injection Q as <-;exact(checked _ eq_refl s _ _ k M original good full).
- unfold Yi4 in W. destruct(callee m)as[a|]eqn:A;
destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(normal_quote_using loop callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite(proj1 M)in W,E;
destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia];
destruct(andb _ _);[|injection W as <-;lia];destruct(clock s=?0);[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) && is_valid_value s Local var v)|]|];try solve[injection W as <-;lia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaQ YI h entry)as[z H];rewrite H in W;
pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as <-;lia.
- destruct(callee m0)as[a|]eqn:A,(normal_quote_using loop callee p)as[b|]eqn:B;try discriminate Q.
injection Q as <-. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia];destruct(clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ p ?entry] =>
destruct(YaQ YI p entry)as[z H];rewrite H in W;
destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as <- _;
pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as <-;lia.
Qed.

Definition YdL := normal_quote_using(YaWW YI).
Lemma YVN {F} p : @loop_obligations(YaWW YI)F p.
Proof.
revert p;fix IH 1;intros p;destruct p;cbn[loop_obligations];try exact Logic.I;
try solve[split;apply IH|apply IH].
- intros n P s r t k M E good W;exact(YbVS _ _ _ _ s k P(proj1 M)W).
- destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Lemma Ye7 {F} callee : @Ydk F callee -> forall p n,
YdL callee p=Some n -> @Ycm F YI p n.
Proof. intros S p n;apply YAk;[exact S|apply YVN]. Qed.
End Qb6.

Module Qb1l.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbp QxH QG9 Qay QaH Qdt QN QQ QU.
Open Scope N_scope.
Definition Ybca(m:Yoa)f :=
match FLOOKUP m f with Some n=>Some n|None=>YdGc f end.
Definition YeZK(m:Yoa)f :=
match Ybca m f with Some _=>m|None=>
match FLOOKUP Yi f with Some(_, (p,_))=>
match quote_layer YI(Ybca m)p with Some n=>m |+ (f,n)|None=>m end
| None=>m end end.
Definition YgGr(m:Yoa) (ds:list(decl 64)) := List.fold_left(fun acc d=>match d with
| Function f=>YeZK acc(name f)|_=>acc end)ds m.
Fixpoint guest_prices(passes:nat) : Yoa :=
match passes with O=>FEMPTY|S n=>YgGr(guest_prices n)guestAst end.

Section Sound.
Context {F:Type}.
Definition YcKq m := @YcJC YI F(fun D=>D=ordinaryDomain) (Ybca m).
Local Opaque Yi.
Lemma YkGC m name : YcKq m -> YcKq(YeZK m name).
Proof.
intros S. unfold YeZK. destruct(Ybca m name);[exact S|].
destruct(FLOOKUP Yi name)as[[args[p ret]]|]eqn:L;[|exact S].
destruct(quote_layer YI(Ybca m)p)as[n|]eqn:Q;[|exact S].
intros f params q sh price found entry. unfold Ybca in entry;rewrite FLOOKUP_UPDATE in entry.
destruct(decide _)as[same|diff].
- subst f;rewrite L in found;injection found as _ <- _;injection entry as <-.
exact(YgKl _ _ _ S _ _ Q).
- exact(S _ _ _ _ _ found entry).
Qed.
Lemma Ykfy m ds : YcKq m -> YcKq(YgGr m ds).
Proof. revert m;induction ds as[|d ds IH];intros m S;[exact S|].
apply IH;destruct d;try exact S;apply YkGC,S. Qed.
Lemma Yew4 n : YcKq(guest_prices n).
Proof. induction n;[apply(@Ygol F)|apply Ykfy,IHn]. Qed.





End Sound.


Definition Y3I(qs:list(option N)) := List.fold_right(fun x n=>match x with Some _=>S n | None=>n end)O qs.
End Qb1l.

Module Qik.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QhP.
Open Scope N_scope.
Import Qag Qcv QT.
Import Ast.
Definition global_call {F} f := forall(vs:list(panSem.v 64))pc ls sh,lookup_code Yi f vs=Some(pc,(ls,sh)) ->
forall(s t:state 64 F)r,code s=Yi -> evaluate(pc,s)=(r,t) -> globals t=globals s.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame(p:prog 64) := match p with
| Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check(allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call(Some(None,None))f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) -> globals t=globals s.
Local Opaque Yi evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn[elementary_global_frame]in Check;try discriminate Check;
try match type of Check with(match ?k with Local=>_ | Global=>_ end)=_=>destruct k;[|discriminate Check]end;
intros st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat first[solve[injection E as <- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn[globals_check];try apply elementary_globals.
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;reflexivity];destruct(bool_decide _);[|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact(IHp Check x _ _ C B)end.
- apply Bool.andb_true_iff in Check as[L R];destruct(evaluate(p1,st))as[[res|]u]eqn:B;
[injection E as <- <-;exact(IHp1 L _ _ _ C B)|].
rewrite(IHp2 R _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact(IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as[L R];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 L _ _ _ C E)|exact(IHp2 R _ _ _ C E)].
- destruct o as[[[dst|][handler|]]|];try(cbn[elementary_global_frame]in Check;discriminate Check).
destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];
pose proof(Env _ Check _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;
try destruct(negb _);injection E as <- <-;exact G.
- apply Bool.andb_true_iff in Check as[Cf Cp];destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];pose proof(Env _ Cf _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;
try solve[injection E as <- <-;exact G].
destruct(_ && _)%bool;[|injection E as <- <-;exact G];destruct(evaluate(p,_))as[o z]eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact(eq_trans(IHp Cp x _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)T)G)end.
Qed.
End Qik.

Module QmZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QhP.
Open Scope N_scope.
Definition Yaek(gs:fmap mlstring(panSem.v 64)) :=
match FLOOKUP gs(strlit "scratch_ptr"),FLOOKUP gs(strlit "frame_mem_ptr")with
| Some(Val(Word p)),Some(Val(Word low))=>
if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8
| _,_=>2+dimword 64/8 end.

Lemma Yk3F gs : 0<Yaek gs<dimword 64.
Proof.
assert(Closed:0<2+dimword 64/8<dimword 64)by(vm_compute;split;discriminate || reflexivity).
unfold Yaek;destruct(FLOOKUP gs(strlit "scratch_ptr"))as[[[p]| | ]|],(FLOOKUP gs(strlit "frame_mem_ptr"))as[[[low]| | ]|];try exact Closed.
destruct(N.leb_spec(w2n low) (w2n p));[|exact Closed].
pose proof(w2n_lt p);assert((w2n p-w2n low)/8<=dimword 64/8)by(apply N.Div0.div_le_mono;lia).
change(dimword 64/8)with 2305843009213693952 in *;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma Yk3E {F} bytes pc ls sh(s t:state 64 F)value :
code s=Yi -> 8<=w2n bytes ->
lookup_code Yi(strlit "scratch_alloc") [ValWord bytes]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
Yaek(globals t)<Yaek(globals s).
Proof.
intros C Size L E;unfold lookup_code in L;rewrite YyY in L;
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(Yya bytes _ _ _)in E;[|exact C|unfold Ya;
change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord bytes)) (strlit "n")=Some(ValWord bytes));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(p & low & P & Low & Above & Room & _ & _ & G).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in P;
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
unfold Yaek;cbn[globals set_locals]in G;rewrite G,!FLOOKUP_UPDATE;
rewrite P,Low;change((if w2n low<=?w2n(Ypx bytes p)then 1+(w2n(Ypx bytes p)-w2n low)/8 else 2+dimword 64/8) <
(if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8));destruct(N.leb_spec(w2n low) (w2n(Ypx bytes p)));[|lia].
destruct(N.leb_spec(w2n low) (w2n p))as[Ord|Bad].
- specialize(Room Ord).
assert(Div:((w2n(Ypx bytes p)-w2n low)+1*8)/8<=(w2n p-w2n low)/8)by(apply N.Div0.div_le_mono;lia).
rewrite(N.div_add(w2n(Ypx bytes p)-w2n low)1 8)in Div by lia;lia.
- pose proof(w2n_lt(Ypx bytes p));assert((w2n(Ypx bytes p)-w2n low)/8<=dimword 64/8)by(apply N.Div0.div_le_mono;lia);lia.
Qed.
End QmZ.
