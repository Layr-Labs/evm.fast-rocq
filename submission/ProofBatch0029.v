From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0028 ProofBatch0011 ProofBatch0003 ProofBatch0008 ProofBatch0014 ProofBatch0023 ProofBatch0009 ProofBatch0012 ProofBatch0013 ProofBatch0022 ProofBatch0015 ProofBatch0019 ProofBatch0026 ProofBatch0017 ProofBatch0024 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.

Module Qdh2.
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
Import QbRz QaUZ.
Lemma YlHT {F} p(shape:value_prefix p) : forall(s t:state 64 F)node ptr len tag total,
w2n node+176<=dimword 64 -> Yaz2 s node ptr len tag total ->
evaluate(p,s)=(None,t) -> forall a,YwE node 176 a ->memory t a=memory s a.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as <-;intros;reflexivity.
- destruct(YcU _ _ _ _ E)as(v & _ & ->);intros;reflexivity.
- destruct bind as(B & V).
assert(W:exists w,eval s(RField field(Var Local Yafg))=Some(ValWord w)).
{ destruct H0 as[->| ->];cbn[eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as[w W];destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ B)W E)as(_ & _ & Same).
intros x[Lo|Hi];apply Same;intros ->;rewrite Yq in * by lia;lia.
- destruct(Ya3 _ _ _ _ E)as(u & A & B).
pose proof(value_prefix_sound a shape1 s u node ptr len tag total fit bind A)as First.
intros x Outside;rewrite(IHshape2 u t node ptr len tag total fit(YcEX _ _ _ _ _ _ _ First bind)B x Outside).
exact(IHshape1 s u node ptr len tag total fit bind A x Outside).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E.
destruct(negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Lemma Yjok {F} (s t:state 64 F)br root prev lo ptr len tag total :
code s=Yi -> Ya s YbF root -> memory s root=Word prev -> lo<=w2n root ->
Yaz2 s br ptr len tag total -> w2n br+176<=lo ->
evaluate(YbtF,s)=(None,t) -> forall a,YwE br 176 a ->memory t a=memory s a.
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
pose proof(YlHT _ YcSe start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia)B' Update)as Keep.
intros a Out;change(memory z a=memory s a).
rewrite(YfX4 Yw6 u z br root Br T Save a);[apply Keep,Out| |].
all:intros ->;destruct Out as[Lo|Hi];rewrite Yq in * by(pose proof(w2n_lt root);lia);lia.
Qed.

Lemma Yjog {F} (s t:state 64 F)hp fp sp hi br root prev fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s Yw6 br -> Ya s YbF root -> memory s root=Word prev ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(Ybgz,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->YwE br 176 a -> memory t a=memory s a.
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct(YdH _ _ _ _ _ _ E)as(arr & u & Read & B & ->).
set(start:=set_var(strlit "arr2")arr s)in *.
destruct(Yhj _ _ _ _ _ _ _ B)as(args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "rlp_item")args=Some(pc,(ls,rt)))in L;rewrite C in L.
set(entry:=set_locals ls(dec_clock start))in *.
destruct(YaRj _ _ _ _ entry z _ L C Run)as(tag & ptr & len & total & ->).
destruct(YeCb _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run)as((Ptrs & Heap & High) & Frames).
set(after:=set_var Yafg(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals start)z))in *.
assert(Local:forall key w,key<>Yafg -> key<>strlit "arr2" -> Ya s key w -> Ya after key w).
{ intros key w D D' H;unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Bind:Yaz2 after br ptr len(ValWord tag) (ValWord total)).
{ split;[exact(Local Yw6 br ltac:(discriminate)ltac:(discriminate)Br)|unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert(Cz:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
change(evaluate(YbtF,after)=(None,y))in Rest.

assert(Low:w2n sp<=w2n root)by exact(proj1(proj2 Chain)).
assert(LinkZ:memory after root=Word prev)by(change(memory z root=Word prev);rewrite High by exact Low;exact Link).
pose proof(Yjok after y br root prev(w2n sp)ptr len _ _ Cz(Local YbF root ltac:(discriminate)ltac:(discriminate)T)LinkZ Low Bind Room Rest)as Keep.
intros a Fit Out;change(memory y a=memory s a);rewrite Keep by exact Out;apply(proj2(proj2 Heap));destruct O as(_ & H & Fp & _);lia.
Qed.
End Qdh2.

Module Qdh3.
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
Import Qdh2 QaUZ.
Lemma YjP2 {F} (s t:state 64 F)root lo hi f fs guard :
Ya s YbF root -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(v & Val).
destruct(YDM _ _ _ _ Val)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Run)as(_ & _ & Other).
intros a Above;apply Other;intros ->;destruct Chain as(_ & Low & High & _);rewrite Yq in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;intros a Above;reflexivity.
Qed.

Lemma YhyI {F} (s t:state 64 F)root lo hi slot fs :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YalX,s)=(None,t) -> forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Small Top Index Cap Chain Run.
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
intros a Above;change(memory v a=memory s a);apply Other;intros ->;destruct Chain as(_ & Low & High & _);rewrite Yq in Above by lia;lia.
Qed.

Lemma Yjn5 {F} (s t:state 64 F)hp fp sp hi br root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w 15) ->
Ya s Yw6 br -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YalX,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->YwE br 176 a -> memory t a=memory s a.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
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

pose proof Chain as Live;destruct Chain as(_ & Low & Hi & Fields & prev & Link & Ch).
exact(Yjog start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test).
Qed.
End Qdh3.

Module Qb1x.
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
Import Qcpu Qbyw.
Import Qdh3 QbRz.
Lemma YhPs {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w slot) -> Ya s Yw6 br ->
Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YbDc,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->YwE br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya3 _ _ _ _ E)as(u & Child & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & Occ & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _(Ybcy s br slot Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as(L & G).
assert(High:Yuy s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
pose proof(YjP2 u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(Ycdo u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv & Gv & Cv).
assert(Keep:forall key w,Ya s key w -> Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & H & Fp & SP & _);lia).
assert(End:forall a,w2n a+8<=w2n hp ->YwE br 176 a ->memory t a=memory v a).
{ destruct(N.ltb_spec slot 15)as[Small|Last].
- intros a Fit _;apply(YhyI v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor);lia.
- assert(slot=15)by lia;subst slot;apply(Yjn5 v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply YP;[exact Occ|eapply YP;[exact Child|exact M]].
+ unfold YaL;rewrite Gv,G;exact P. }
intros a Fit Out;rewrite End by assumption;rewrite Middle by lia;apply Other;intros ->;destruct Out as[Lo|Hi];rewrite Yq in * by(pose proof(w2n_lt sp);lia);lia.
Qed.
Lemma YkLV {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(Yax4,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->YwE br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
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

exact(YhPs entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem YhO6 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd YmS,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->YwE br 176 a ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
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

pose proof(YkLV z u hp fp sp hi br root rv slot fs(YP _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Yhp(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
intros a Fit Away Out;change(memory u a=memory s a);rewrite Resume by assumption;exact(Yf5Z start z rv(Local(strlit "result")rv ltac:(discriminate)R)Update a Away).
Qed.
End Qb1x.

Module QbqF.
Import lemmas.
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
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x QaGp.
Definition Ye1c {F} (s:state 64 F)a :=
Ya s Yhp(n2w 0) /\ exists root child,Ya s YbF root /\ root<>n2w 0 /\
Ya s(strlit "result")child /\ (a=(child+n2w 24)%w \/
(exists br,memory s(root+n2w 8)%w=Word(n2w 2) /\ memory s(root+n2w 16)%w=Word br /\
w2n br<=w2n a<w2n br+176)).
Definition heap_mark {F} (s:state 64 F)hp:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Lemma Yed9 {F} (s t:state 64 F)hp fp sp root fs mode :
YEq s hp fp sp root fs mode ->evaluate(snd YmS,s)=(None,t) ->
(exists next,heap_mark t next /\ w2n hp<=w2n next) /\
forall a,w2n a+8<=w2n hp -> ~Ye1c s a -> memory t a=memory s a.
Proof.
intros C Run;pose proof C as(M & P & O & Top & Md & Ch & Own & Mode).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & A & B & D & _);lia).
destruct Mode as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YdSo s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next & m & Rise & Pt & _).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(proj1(YgUq s t hp fp sp root f fs C Run)),Fit].
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst root;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & _ & ->);split;[exists hp;split;[exact(proj1 P)|lia]|intros;reflexivity].
+ assert(NZ:=proj1 Ch).
assert(Away:forall a,~Ye1c s a ->a<>(child+n2w 24)%w).
{ intros a Clean Eq;apply Clean;split;[exact Md|exists root,child;auto]. }
destruct f as[|slot].
* destruct(YbYP s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia)Cap Ch Run)
as(prev & _ & _ & _ & Pt & _ & Size & _).
split;[eexists;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
exact(YiHF s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia)Cap Ch Run a Fit(Away a Clean)).
* destruct(proj1 Own)as(br & Field & Limit).
destruct(YcgY s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)
as(next & frames & m & _ & _ & Pt & _).
split;[exists hp;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
apply(YhO6 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run a Fit(Away a Clean)).
destruct(N.lt_ge_cases(w2n a)(w2n br))as[L|L];[left;exact L|right].
destruct(N.le_gt_cases(w2n br+176)(w2n a))as[G|G];[exact G|exfalso;apply Clean].
split;[exact Md|exists root,child;repeat split;try assumption;right;exists br].
destruct Ch as(_ & _ & _ & (_ & K & _) & _);repeat split;assumption || lia.
- destruct(YemG s t hp fp sp root fs M P O Top Md Ch Own Run)as(next & sp' & top & frames & m & Rise & Pt & _).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(Yklf s t hp fp sp root fs C Run),Fit].
Qed.
End QbqF.

Module Qdh4.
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
Import QaFw Qaon QaMb Qbho.
Definition YbHe {F} (t:state 64 F)out(floor:word 64) :=
(forall child,out=panSem.RStruct[ValWord(n2w 0);ValWord child] -> child=n2w 0 \/ w2n floor<=w2n child) /\
(forall q,out=Yvq q ->memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br /\ w2n floor<=w2n br).
Lemma Yevf {F} (s t:state 64 F)out lo hi:
memory t=memory s ->w2n lo<=w2n hi ->YbHe s out hi ->YbHe t out lo.
Proof.
intros Mem Le[Child Br];split.
- intros ptr V;destruct(Child ptr V);auto;right;lia.
- intros q V Tag;rewrite Mem in Tag;destruct(Br q V Tag)as(b & P & H);exists b;rewrite Mem;split;[exact P|lia].
Qed.
Lemma YhPg {F} (s t:state 64 F)hp fp sp br arr p n out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
w2n br+176<=w2n hp -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
YbHe t out br.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ memory u(q+n2w 16)%w=Word br /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q /\ Ya entry(strlit "br")br /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as(Q & Br & Arr & Src & Len).
destruct(Yb1h entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val & _ & _ & High).
split;[exact Val|split;[exact(YdAC entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct(Ya9e(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 16)%w=Word br)C Ptr O Ready E)as(q & u & Val & Mem & Node & High).
split;[intros child V;rewrite Val in V;discriminate|intros r V Kind;rewrite Val in V;injection V as <-;exists br;rewrite Mem;split;[exact Node|lia]].
Qed.

Theorem YhOW {F} (s t:state 64 F)hp fp sp arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
YbHe t out hp.
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(Yaqk input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaBj input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_ & _ & Low & Order & _);lia).
destruct Fresh as(-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Fields:Ya entry(strlit "br")hp /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as(B & Arr & Src & Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact(YhPg entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame).
Qed.


Theorem Yj49 {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) -> YbHe t out hp.
Proof.
intros M P O Arr Src Narg Run.
destruct(YemH s t hp fp sp arr p n out M P O Arr Src Narg Run)
as(u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Nu & Size & Cn & G & Mem & Finish).
apply(Yevf final t out hp next Mem Rise).
destruct(Yb5R u final out Finish)as[Leaf|Ext].
- destruct(YbFj u final next fp sp path len flag p n out Mu Pu Ou Cn Nu Size Leaf)as(Val & _).
split;[intros c Eq;rewrite Val in Eq;injection Eq as <-;right;lia|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(YduJ u final next fp sp(n2w 0) []arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou eq_refl I Au Nu Size Cn Ext)
as((q & Val & _ & _ & _ & _ & _ & Fields & _) & _).
split;[intros c Eq;rewrite Val in Eq;discriminate|intros r Eq Tag;rewrite Val in Eq;injection Eq as <-].
change(memory final(q+n2w 8)%w=Word(n2w 1))in Fields;rewrite Fields in Tag;discriminate.
Qed.
Theorem Yjun {F} (s t:state 64 F)hp fp sp p n out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->YbHe t out hp.
Proof.
intros M P O Src Narg Run.
destruct(YdqP s t hp fp sp out M P O Run)as(count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact Src).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> & Pair)|(-> & Branch)];destruct Frame as(Size & Alloc & Ord & _).
- change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Size.
apply(Yevf final t out hp(Yaa hp(n2w 32))Mem ltac:(lia));exact(Yj49 entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair).
- change(w2n hp+272<=w2n(Yaa hp(n2w 272)))in Size.
apply(Yevf final t out hp(Yaa hp(n2w 272))Mem ltac:(lia));exact(YhOW entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch).
Qed.
End Qdh4.

Module QcBC.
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
Import Qdh4 QaK0.
Theorem Yimy {F} (s t:state 64 F)hp fp sp p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
YbHe t out hp.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0 & u & It & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaMa _ _ _ _ entry v _(proj1 M)R2)as(args & block & ls & rt & val & z & Args & L & Run & Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaOc _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in * end.
destruct(YbUr _ _ body_entry v out(proj1 Mz)Tail)as[(Val & ->)|List].
- split;[intros c Eq;rewrite Val in Eq;injection Eq as <-;auto|intros q Eq;rewrite Val in Eq;discriminate].
- assert(Src:Ya body_entry(strlit "p")p /\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(Yjun body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List).
Qed.

Corollary Yimi {F} args pc ls rt(s t:state 64 F)hp fp sp out :
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
YbHe t out hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(Yimy _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- Ya _ ?key ?w => change(FLOOKUP(FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import QaK1 Qbfx Qfx Q8D QaHN QaC QaBQ QbN.
Theorem Yimq {F} (s t:state 64 F)hp fp sp root fs:
YEq s hp fp sp root fs 1 ->evaluate(snd YmS,s)=(None,t) ->
(Ya t Yhp(n2w 0) /\ Ya t YbF root /\
exists child,Ya t(strlit "result")child /\ (child=n2w 0 \/ w2n hp<=w2n child)) \/
(exists q,Ya t YbF q /\ Ya t Yhp(n2w 2) /\ memory t q=Word root /\
w2n q+88<=w2n sp /\ (memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br /\ w2n hp<=w2n br)).
Proof.
intros(M & Ptr & O & Top & Mode & Chain & Owners & _)E;rewrite(YaU7 s Mode)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YbFk _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next & Rise & Post).
destruct(Yimi _ _ _ _(dec_clock s)z hp fp sp val L M Ptr O Run)as[ChildOrigin BranchOrigin].
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbF root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).

assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
Ya(YcP s u(strlit "d"))Yhp(n2w 0) /\ Ya(YcP s u(strlit "d"))YbF root /\
exists c,Ya(YcP s u(strlit "d"))(strlit "result")c /\ (c=n2w 0 \/ w2n hp<=w2n c)).
{ intros child V;rewrite V in D;rewrite(YaTU entry u child D Tail).
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply YcI;[discriminate|unfold Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
exists child;split;[apply YcI;[discriminate|unfold Ya,Yhp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact(ChildOrigin child V)]. }
destruct Post as[(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]].
- left;exact(Child _ V).
- left;exact(Child _ V).
- rewrite V in D;pose proof(Ybju entry u q D Tail)as Install.
destruct(YcpO entry u(ValWord(n2w 1))q root D T Install)as(Stored & Keep).
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_ & _ & _ & _ & B & _);exact B).
destruct(Ybge entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(_ & Top' & Mode' & _).
right;exists q;split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|split;[exact Stored|split;[exact Room|]]]].
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q)by(intros i B Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt sp);lia);lia).
intros K;change(memory u(q+n2w 8)%w=Word(n2w 2))in K;rewrite Keep in K by(apply Away;lia).
destruct(BranchOrigin q V K)as(br & Loc & Lo);exists br;split;[change(memory u(q+n2w 16)%w=Word br);rewrite Keep by(apply Away;lia);exact Loc|exact Lo].
Qed.
End QcBC.

Module QcBD.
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
Lemma YjP0 {F} (s t:state 64 F)root lo hi f fs guard :
Ya s YbF root -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(v & Val).
destruct(YDM _ _ _ _ Val)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Run)as(_ & _ & Other).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_ & _ & High & _);rewrite !Yq in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Lemma YikV {F} (s t:state 64 F)root lo hi slot fs :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YalX,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small Top Index Cap Chain Run.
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
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_ & _ & High & _);rewrite !Yq in Eq by lia;lia.
Qed.


Lemma YlGS {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
slot<15 -> mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w slot) -> Ya s Yw6 br ->
Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YbDc,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya3 _ _ _ _ E)as(u & Child & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & Occ & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _(Ybcy s br slot Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as(L & G).
assert(High:Yuy s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
pose proof(YjP0 u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(Ycdo u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv & Gv & Cv).
assert(Keep:forall key w,Ya s key w -> Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
rewrite(YikV v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor),Middle.
apply High;destruct Chain as(_ & Low & Limit & _);rewrite Yq by lia;lia.
Qed.
Lemma YkL7 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
slot<15 -> mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(Yax4,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M P O Top Rv Mode Payload Room Cap Chain E.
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

exact(YlGS entry v hp fp sp hi br root rv slot fs Small M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem YjjA {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
slot<15 -> mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd YmS,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M Ptr O Top R Md Br Room Safe Cap Chain E.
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

pose proof(YkL7 z u hp fp sp hi br root rv slot fs Small(YP _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Yhp(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
change(memory u(root+n2w 16)%w=memory s(root+n2w 16)%w);rewrite Resume;apply Copy;lia.
Qed.
End QcBD.

Module QbMK.
Import lemmas.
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
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x QaGp.
Import QcBC QbqF QcBD.
Definition YdkC(mem:word64->word_lab 64)root a :=
mem(root+n2w 8)%w=Word(n2w 2) -> exists br,mem(root+n2w 16)%w=Word br /\ YwE br 176 a.
Inductive disjoint_stack(a:word64) (mem:word64->word_lab 64):word64->Prop :=
| disjoint_empty:disjoint_stack a mem(n2w 0)
| disjoint_push root prev:root<>n2w 0 ->mem root=Word prev ->YdkC mem root a ->disjoint_stack a mem prev ->disjoint_stack a mem root.
Lemma YcOA a mem root:root<>n2w 0 ->disjoint_stack a mem root ->
exists prev,mem root=Word prev /\ YdkC mem root a /\ disjoint_stack a mem prev.
Proof. intros NZ H;inversion H;subst;[contradiction|eauto]. Qed.
Lemma YfQm mem mem' root a:
(forall i,i<32 ->mem'(root+n2w i)%w=mem(root+n2w i)%w) ->
YdkC mem root a ->YdkC mem' root a.
Proof. intros Same Old Tag;rewrite Same in Tag by lia;destruct(Old Tag)as(br & Ptr & D);exists br;rewrite Same by lia;auto. Qed.
Lemma Ydsl a fs mem mem' lo hi root:
hi<=dimword 64 ->witness_chain mem lo hi root fs -> disjoint_stack a mem root ->
(forall x,lo<=w2n x<hi ->mem' x=mem x) ->disjoint_stack a mem' root.
Proof.
revert lo root;induction fs as[|f fs IH];intros lo root Cap Ch Stack Same.
- change(root=n2w 0)in Ch;subst;constructor.
- destruct Ch as(NZ & Low & Fit & _ & prev & Link & Ch).
destruct(YcOA _ _ _ NZ Stack)as(p & L & Fields & Rest);rewrite Link in L;injection L as <-.
apply(disjoint_push a _ root prev);[exact NZ|rewrite Same by lia;exact Link| |].
+ apply(YfQm mem);[intros i B;apply Same;rewrite Yq by lia;lia|exact Fields].
+ apply(IH(w2n root+88)prev Cap Ch Rest);intros x B;apply Same;lia.
Qed.


Definition Yexq a(child:word64) :=w2n child+32<=dimword 64 -> a<>(child+n2w 24)%w.
Lemma YeK2 a child: w2n a<w2n child ->Yexq a child.
Proof. intros Below Fit Eq;subst;rewrite Yq in Below by lia;lia. Qed.
Lemma YhO3 a br:YwE br 176 a ->Yexq a br.
Proof. intros[Lo|Hi]Fit Eq;subst;rewrite Yq in * by lia;lia. Qed.
Definition protected_cell {F} (s:state 64 F)a:=
(exists root,Ya s YbF root /\ disjoint_stack a(memory s)root) /\
(Ya s Yhp(n2w 0) ->forall c,Ya s(strlit "result")c ->Yexq a c).
Lemma Yaty {F} (s:state 64 F)k x y:Ya s k x ->Ya s k y ->x=y.
Proof. unfold Ya;intros X Y;rewrite X in Y;now injection Y. Qed.

Lemma Yimv {F} (s t:state 64 F)hp fp sp root fs a:
YEq s hp fp sp root fs 1 ->protected_cell s a ->w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd YmS,s)=(None,t) ->protected_cell t a.
Proof.
intros C([old[T Stack]] & _)Fit At Run;pose proof C as(M & P & O & Top & Md & Ch & Own & _).
pose proof(Yaty s _ _ _ Top T)as <-.
destruct(YbXl s t hp fp sp root fs M P O Top Md Ch Own Run)as(High & _).
assert(Old:disjoint_stack a(memory t)root)by(apply(Ydsl a fs(memory s)_(w2n sp)scratchEnd root ltac:(vm_compute;discriminate)Ch Stack);intros x[L _];apply High,L).
destruct(Yimq s t hp fp sp root fs C Run)as[(Mode & R & child & Res & Origin)|(q & R & Mode & Link & Room & Fields)].
- split;[exists root;auto|intros _ c V;pose proof(Yaty t _ _ _ Res V)as <-].
destruct Origin as[->|Bound];[exact(fun _=>At)|apply YeK2;lia].
- split;[exists q;split;[exact R|]|intros Bad;pose proof(Yaty t _ _ _ Mode Bad)as Eq;discriminate Eq].
destruct(classical_dec(q=n2w 0))as[->|NZ];[constructor|apply(disjoint_push a _ q root NZ Link);[|exact Old]].
intros Tag;destruct(Fields Tag)as(br & Ptr & B);exists br;split;[exact Ptr|left;lia].
Qed.
Lemma YkLh {F} (s t:state 64 F)hp fp sp root f fs a:
YEq s hp fp sp root(f::fs)2 ->protected_cell s a -> w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w -> evaluate(snd YmS,s)=(None,t) ->protected_cell t a.
Proof.
intros C([old[T Stack]] & _)Fit At Run;pose proof C as(M & P & O & Top & Md & Ch & Own & _).
pose proof(Yaty s _ _ _ Top T)as <-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YdSo s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(h & m & _ & _ & _ & Top' & _ & _ & Other & _).
destruct(YgUq s t hp fp sp root f fs C Run)as(_ & Result).
split;[exists root;split;[exact Top'|]|intros Mode c V;destruct(Result Mode)as(child & Res & Origin);pose proof(Yaty t _ _ _ Res V)as <-;destruct Origin as[->| ->];[exact(fun _=>At)|apply YeK2;lia]].
destruct Ch as(NZ & Lo & Size & _ & prev & Link & Ch).
destruct(YcOA _ _ _ NZ Stack)as(old & Ptr & Fields & Rest);rewrite Link in Ptr;injection Ptr as <-.
assert(Off:forall i,i<88 -> w2n(root+n2w i)%w=w2n root+i)by(intros;apply Yq;lia).
apply(disjoint_push a _ root prev NZ).
- rewrite Other;[exact Link|lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
- apply(YfQm(memory s));[|exact Fields];intros i B;apply Other;[rewrite Off by lia;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
- apply(Ydsl a fs(memory s)_(w2n root+88)scratchEnd prev Cap Ch Rest);intros x B;apply Other;[lia|intros ->;rewrite Off in B by lia;lia].
Qed.
End QbMK.

Module Qdh5.
Import lemmas.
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
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x QaGp.
Import QcBC QbqF QcBD.
Import QbMK.
Lemma YhPb {F} (s t:state 64 F)hp fp sp root child slot fs a:
YEq s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")child ->
w2n child+32<=w2n hp ->protected_cell s a ->evaluate(snd YmS,s)=(None,t) ->protected_cell t a.
Proof.
intros C Res Room([old[T Stack]] & Allowed)Run;pose proof C as(M & P & O & Top & Md & Ch & Own & _).
pose proof(Yaty s _ _ _ Top T)as <-.
destruct(proj1 Own)as(br & Field & Fit).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & A & B & D & _);lia).
pose proof(Yfw9 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)as Links.
pose proof(Yfw8 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)as High.
destruct(YcgY s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)
as(q & frames & m & R & Mode & _ & Ch' & _ & Cases).
pose proof Ch as(NZ & Low & Upper & (_ & Tag & _) & prev & Link & Tail).
destruct(YcOA _ _ _ NZ Stack)as(other & L & Fields & Rest);rewrite Link in L;injection L as <-.
destruct(Fields Tag)as(other & Ptr & Away);rewrite Field in Ptr;injection Ptr as <-.
assert(Older:disjoint_stack a(memory t)prev).
{ apply(Ydsl a fs(memory s)_(w2n root+88)scratchEnd prev Cap Tail Rest);intros x[Lo _];apply High,Lo. }
unfold cursor_link in Links;destruct Cases as[(Small & _ & _ & ->)|(Last & Child & _ & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in Links;destruct Links as(Endpoint & Same).
split;[exists root;split;[exact Endpoint|]|intros Bad;pose proof(Yaty t _ _ _ Mode Bad)as Eq;discriminate Eq].
apply(disjoint_push a _ root prev NZ);[rewrite Same;exact Link| |exact Older].
intros _;exists br;split;[|exact Away].
rewrite(YjjA s t hp fp sp scratchEnd br root child slot fs Small M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run);exact Field.
- subst slot;destruct Links as(old & Ptr & Endpoint);rewrite Link in Ptr;injection Ptr as <-.
split;[exists prev;auto|intros _ c V;pose proof(Yaty t _ _ _ Child V)as <-;exact(YhO3 a br Away)].
Qed.
Lemma YiHK {F} (s t:state 64 F)hp fp sp root child fs a:
YEq s hp fp sp root(ExtensionFrame::fs)0 ->Ya s(strlit "result")child ->
w2n child+32<=w2n hp ->protected_cell s a ->w2n a+8<=w2n hp ->
evaluate(snd YmS,s)=(None,t) ->protected_cell t a.
Proof.
intros C Res Room([old[T Stack]] & Allowed)Fit Run;pose proof C as(M & P & O & Top & Md & Ch & Own & _).
pose proof(Yaty s _ _ _ Top T)as <-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n child+32<=w2n sp)by(destruct O as(_ & A & B & D & _);lia).
destruct(YfWL s t hp fp sp scratchEnd root child fs M P O Top Res Md Space Cap Ch Run)as(prev & Link & Endpoint & High).
destruct(YbYP s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md Space Cap Ch Run)as(_ & _ & Result & _).
destruct Ch as(NZ & Low & Upper & _ & other & L & Tail);rewrite Link in L;injection L as <-.
destruct(YcOA _ _ _ NZ Stack)as(old & L & _ & Rest);rewrite Link in L;injection L as <-.
split;[exists prev;split;[exact Endpoint|]|intros _ c V;pose proof(Yaty t _ _ _ Result V)as <-;apply YeK2;lia].
apply(Ydsl a fs(memory s)_(w2n root+88)scratchEnd prev Cap Tail Rest);intros x[Lo _];apply High;lia.
Qed.
End Qdh5.

Module Qb74.
Import lemmas.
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
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x QaGp.
Import QcBC QbqF QcBD.
Import QbMK.
Import Qdh5.
Lemma Ykjl {F} (s:state 64 F)hp fp sp root fs mode a:
YEq s hp fp sp root fs mode -> protected_cell s a -> ~Ye1c s a.
Proof.
intros(_ & _ & _ & Top & Md & Ch & _ & Kind) ([old[T Stack]] & Child) (Mode & q & c & R & NZ & Res & Hit).
pose proof(Yaty s _ _ _ Top T)as <-;pose proof(Yaty s _ _ _ Top R)as <-.
destruct Kind as[(-> & _)|[(-> & rv & V & Size)| ->]];pose proof(Yaty s _ _ _ Md Mode)as Eq;try discriminate Eq.
pose proof(Yaty s _ _ _ Res V)as <-.
destruct Hit as[Hash|(br & Tag & Ptr & Range)].
- apply(Child Mode c Res ltac:(pose proof(w2n_lt hp);lia));exact Hash.
- destruct(YcOA _ _ _ NZ Stack)as(_ & _ & Fields & _);destruct(Fields Tag)as(branch & P & Away).
rewrite Ptr in P;injection P as <-;destruct Away;lia.
Qed.
Lemma Yfwe {F} (s t:state 64 F)hp fp sp root fs mode a:
YEq s hp fp sp root fs mode -> protected_cell s a -> w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd YmS,s)=(None,t) -> protected_cell t a.
Proof.
intros C Safe Fit Addr Run;pose proof C as(_ & _ & _ & Top & Md & Ch & _ & Kind).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|exact(YkLh s t hp fp sp root f fs a C Safe Fit Addr Run)].
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst root;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & _ & ->);destruct Safe as([old[T Stack]] & Allowed).
split;[exists old;split;[unfold Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact Stack]|].
intros _ c V;apply(Allowed Md c);unfold Ya in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;exact V.
+ destruct f as[|slot];[exact(YiHK s t hp fp sp root child fs a C Res Room Safe Fit Run)|exact(YhPb s t hp fp sp root child slot fs a C Res Room Safe Run)].
- exact(Yimv s t hp fp sp root fs a C Safe Fit Addr Run).
Qed.
Theorem YkdU {F} (entry last:state 64 F)a hp rank:
YW2 entry rank ->heap_mark entry hp ->protected_cell entry a ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->witness_prefix entry last ->memory last a=memory entry a.
Proof.
intros Ranked Ptr Old Fit Addr Trace.
assert(Invariant:(exists n,YW2 last n) /\ (exists h,heap_mark last h /\ w2n a+8<=w2n h) /\ protected_cell last a /\ memory last a=memory entry a).
{ induction Trace as[|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exists hp;auto|auto]].
- destruct IH as([n[(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)]] & [prev[Prev Room]] & Safe & Mem).
+ change(eval s(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stop in Guard;injection Guard as <-;contradiction.
+ assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Prev,H;rewrite H in Prev;injection Prev as <-.
destruct(Yed9(dec_clock s)t h fp sp root fs mode C Run)as([after[Pt Rise]] & Keep).
destruct(YbmI(dec_clock s)t h fp sp root fs mode C Run)as(k & _ & Next).
split;[exists k;exact Next|split;[exists after;split;[exact Pt|lia]|split]].
* exact(Yfwe(dec_clock s)t h fp sp root fs mode a C Safe Room Addr Run).
* rewrite(Keep a Room(Ykjl s h fp sp root fs mode a C Safe));exact Mem. }
exact(proj2(proj2(proj2 Invariant))).
Qed.
End Qb74.

Module QbvJ.
Import lemmas.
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
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x QaGp.
Import QbqF.
Import Qb74 QbMK.
Import QcE Qaix QiZ.
Lemma YbPq {F} rank(entry s:state 64 F) :
YW2 s rank ->witness_prefix entry s ->forall r t,
evaluate(witness_scan,s)=(r,t) ->successful r ->r=None /\ witness_prefix entry t.
Proof.
revert s;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s Ranked Path r t E Good;destruct Ranked as[(-> & Stopped)|(hp & fp & sp & root & fs & mode & C & ->)].
- rewrite(YcCu s Stopped)in E;injection E as <- <-;auto.
- unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst YmS))as[[[v]| | ]|]eqn:Guard;try solve[injection E as <- _;contradiction].
destruct(bool_decide _)eqn:Nonzero;[injection E as <- <-;auto|].
destruct(clock s=?0)eqn:Clock;[injection E as <- _;contradiction|].
destruct(evaluate(snd YmS,dec_clock s))as[[res|]u]eqn:B.
+ pose proof(YcFU _ _ _ B)as Ex;destruct res;try contradiction;injection E as <- _;contradiction.
+ destruct(YbmI(dec_clock s)u hp fp sp root fs mode C B)as(n & Lt & Next).
apply(IH n Lt u Next);[eapply(prefix_iteration entry s u v Path Guard);[intro Z;subst;discriminate Nonzero|apply N.eqb_neq,Clock|exact B]|exact E|exact Good].
Qed.
Definition YbOs {F} (s:state 64 F)p a cell:=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->memory t a=cell.
Lemma YfMs {F} p(s:state 64 F)a cell:
after_declarations s p(fun u=>YbOs u(drop_declarations p)a cell) ->YbOs s p a cell.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg & u & V & Run & ->);exact(IH p _(H _ V)v u Run).
Qed.
Theorem YlPj {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->
YbOs s(Yh guestFn__decode_witness_node_body)a(memory s a).
Proof.
intros M P O Fit Away;apply YfMs.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YbOs.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(YbPq _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(YbPq _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:protected_cell entry a).
{ split;[exists(n2w 0);split;[unfold entry,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]|].
intro Bad;unfold entry,Ya,Yhp in Bad;cbn[set_var set_locals locals]in Bad;rewrite !FLOOKUP_UPDATE in Bad;discriminate. }
pose proof(YkdU entry u a hp _ Rank(proj1 P)Safe Fit Away Path)as Kept.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact Kept.
Qed.
End QbvJ.

Module Qdh6.
Import lemmas.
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
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN Qa2F Qa7.
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x.
Import QbqF.
Import Qb74 QbMK.
Import QcE Qaix QiZ.
Import QaP QaFN QaGp QbvJ.
Definition YfYz {F} (s:state 64 F) := Ya s go_key(n2w 0) /\
Ya s Yhp(n2w 0) /\ exists c,Ya s(strlit "result")c /\ w2n c+32<=dimword 64.
Lemma YhNc {F} (s t:state 64 F)hp fp sp root fs mode:
YEq s hp fp sp root fs mode ->Ya s go_key(n2w 1) ->
evaluate(snd YmS,s)=(None,t) -> Ya t go_key(n2w 1) \/ YfYz t.
Proof.
intros C Go Run;pose proof C as(_ & _ & _ & Top & Md & Ch & _ & Cases).
destruct Cases as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- left;rewrite(YbYs s Md)in Run;unfold Ya;rewrite(Ybl go_key YbjR eq_refl s t None Run I);exact Go.
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst root;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & [= <-] & ->);right.
unfold YfYz,Ya,Yhp,go_key in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|pose proof(w2n_lt hp);lia]]].
+ left;rewrite(Yavr s root Md Top(proj1 Ch))in Run;unfold Ya;rewrite(Ybl go_key YaKi eq_refl s t None Run I);exact Go.
- left;rewrite(YaU7 s Md)in Run;unfold Ya;rewrite(Ybl go_key YbdC eq_refl s t None Run I);exact Go.
Qed.
Theorem Yk2t {F} rank(s t:state 64 F)hp a:
YW2 s rank ->heap_mark s hp ->Ya s go_key(n2w 1) -> protected_cell s a ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->evaluate(witness_scan,s)=(None,t) ->
exists child next,Ya t(strlit "result")child /\ a<>(child+n2w 24)%w /\
heap_mark t next /\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Safe Fit Away E.
destruct Ranked as[(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)].
- pose proof(Yaty s _ _ _ Go Stop)as Eq;discriminate.
- assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as <-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(eval s(fst YmS))with(eval s(Cmp NotEqual(Var Local go_key)(panLang.Const(n2w 0))))in E.
cbn[eval]in E;rewrite Go in E;cbn[word_cmp ValWord]in E.
destruct(clock s=?0)eqn:NoClock;[discriminate E|].
destruct(evaluate(snd YmS,dec_clock s))as[[res|]u]eqn:B.
+ pose proof(YcFU _ _ _ B)as Ok;destruct res;try contradiction;discriminate E.
+ destruct(Yed9(dec_clock s)u hp fp sp root fs mode C B)as([next[U Rise]] & _).
pose proof(Yfwe(dec_clock s)u hp fp sp root fs mode a C Safe Fit Away B)as Protected.
destruct(YhNc(dec_clock s)u hp fp sp root fs mode C Go B)as[On|(Off & Md & child & Res & Room)].
* destruct(YbmI(dec_clock s)u hp fp sp root fs mode C B)as(k & Lt & R).
destruct(IH k Lt u t next R U On Protected ltac:(lia)Away E)as(child & final & Result & Other & End & More).
exists child,final;repeat split;assumption || lia.
* change(evaluate(witness_scan,u)=(None,t))in E;rewrite(YcCu u Off)in E;injection E as <-.
exists child,next;repeat split;[exact Res|exact(proj2 Protected Md child Res Room)|exact U|exact Rise].
Qed.
End Qdh6.

Module QbVZ.
Import lemmas.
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
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN Qa2F Qa7.
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.
Import QbRy QaUZ QbqD QbqE QbRz Qb1x.
Import QbqF.
Import Qb74 QbMK.
Import QcE Qaix QiZ.
Import QaP QaFN QaGp QbvJ.
Import Qdh6.
Definition YbOr {F} (s:state 64 F)p(hp:word64)a :=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Lemma YfMr {F} p(s:state 64 F)hp a:
after_declarations s p(fun u=>YbOr u(drop_declarations p)hp a) -> YbOr s p hp a.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg & u & V & Run & ->);exact(IH p _(H _ V)v u Run).
Qed.
Theorem YinN {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->
YbOr s(Yh guestFn__decode_witness_node_body)hp a.
Proof.
intros M P O Fit Away;apply YfMr.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YbOr.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(YbPq _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(YbPq _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:protected_cell entry a).
{ split;[exists(n2w 0);split;[unfold entry,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]|].
intro Bad;unfold entry,Ya,Yhp in Bad;cbn[set_var set_locals locals]in Bad;rewrite !FLOOKUP_UPDATE in Bad;discriminate. }
assert(Go:Ya entry go_key(n2w 1))by(unfold entry,go_key,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yk2t _ entry u hp a Rank(proj1 P)Go Safe Fit Away L)as(child & next & Res & Other & Ptr & Rise).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Res in E;destruct(_<=?_)in E;[injection E as <- <-|discriminate].
exists child,next;repeat split;assumption || reflexivity.
Qed.
End QbVZ.

Module QaHO.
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
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Import QbVZ QbqF.
Lemma Yak5 {F} (s t:state 64 F)key child val:
Ya s key child -> evaluate(panLang.Return(Var Local key),s)=(Some(panSem.Return val),t) -> val=ValWord child /\ t=empty_locals s.
Proof. intros H R;rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;rewrite H in R;destruct(_<=?_)in R;[injection R as <- <-;auto|discriminate]. Qed.
Lemma YjKe {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->YbOr s(Yh guestFn__decode_witness_node_mpt)hp a.
Proof.
intros M P O Fit Away v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & T & ->).
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(YinN entry hp fp sp a M P O Fit Away _ _ Run)as(child & next & Val & Other & Ptr & Rise)end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_ => destruct(Yak5 st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(-> & ->)end.
exists child,next;repeat split;assumption || reflexivity.
Qed.

Lemma YhqT {F} (s t:state 64 F)hp fp sp v a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit Away.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(YjKe entry hp fp sp a M Ptr Ord Fit Away _ _ Run)as(child & next & Val & Other & Hp & Rise)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YP _ _ _ _ Run M))in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_ => destruct(Yak5 st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Finish)as(-> & ->)end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
End QaHO.

Module Qaxl.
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
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Import QbVZ QbqF.
Import lemmas.
Import Qlp Qkn QhB QaC QaP QiC QJ Qdz QbN.
Definition Ycdk := match Ypq with Dec _ _ _(Seq p _) => p | _ => panLang.Skip end.
Definition Yd3J : prog 64 := Assign Local YbF(panLang.Load One(increment YbF(n2w 0))).
Definition YhlX := panLang.Load One(increment YbF(n2w 8)).
Lemma YcEL : Ypq=Dec(strlit "fnode")One YhlX(Seq Ycdk Yd3J).
Proof. reflexivity. Qed.
End Qaxl.

Module QCF.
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
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Import Qi3 QbvJ.
Import QbVZ QbqF.
Import lemmas.
Import Qlp Qkn QhB QaC QaP QiC QJ Qdz QbN.
Import Qaxl Qib Qa7 QAz.
Definition Yavc key := match allocation_tail key YiH with
| Some p => p | None => panLang.Skip end.

Fixpoint init_fields {F} (orig:state 64 F)q(ws:YavD) (p:prog 64) :=
match ws,p with
| [],_ => True
| (i,w)::rest,Seq(panLang.Store a e)tail =>
(forall u:state 64 F,locals u=locals orig -> eval u a=Some(ValWord(q+n2w i)%w) /\ eval u e=Some(ValWord w)) /\
init_fields orig q rest tail
| _,_ => False end.

Lemma YeAi {F} (orig:state 64 F)q ws p(s t:state 64 F):
init_fields orig q ws p -> locals s=locals orig -> evaluate(p,s)=(None,t) ->
exists u,locals u=locals orig /\ globals u=globals s /\
(forall a,memory u a=written_value q ws a(memory s a)) /\
evaluate(after_stores(List.length ws)p,u)=(None,t).
Proof.
revert p s;induction ws as[|[i w]rest IH];intros p s Check L E.
- exists s;auto.
- destruct p;try contradiction;destruct p1;try contradiction;destruct Check as[H More].
destruct(H s L)as[A V].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Store _ _))in E.
cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>destruct(IH p2 st More L E)as(u & Lu & Gu & Other & Tail)end.
exists u;split;[exact Lu|split;[exact Gu|split;[|exact Tail]]].
intro a;rewrite Other;cbn[written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _), (decide _);congruence.
Qed.

Definition YckU parent node seg len : YavD :=
[(0,parent);(8,node);(16,n2w 2);(24,seg);(32,len)].
Definition YckR parent node idx : YavD :=
[(0,parent);(8,node);(16,n2w 3);(32,idx)].

Lemma YfWg {F} (s:state 64 F)q parent node seg len :
Ya s(strlit "fr")q -> Ya s YbF parent -> Ya s(strlit "node")node ->
Ya s(strlit "seg")seg -> Ya s(strlit "sl")len ->
init_fields s q(YckU parent node seg len) (Yavc(strlit "fr")).
Proof.
unfold Ya,YbF;intros Q T N S Len.
let prog:=eval hnf in(Yavc(strlit "fr"))in change(init_fields s q(YckU parent node seg len)prog).
cbn[init_fields YckU];repeat(split;[trace_field|]);exact I.
Qed.
Lemma Yfxj {F} (s:state 64 F)q parent node idx :
Ya s(strlit "fr2")q -> Ya s YbF parent -> Ya s(strlit "node")node ->
Ya s(strlit "idx")idx ->
init_fields s q(YckR parent node idx) (Yavc(strlit "fr2")).
Proof.
unfold Ya,YbF;intros Q T N I0.
let prog:=eval hnf in(Yavc(strlit "fr2"))in change(init_fields s q(YckR parent node idx)prog).
cbn[init_fields YckR];repeat(split;[trace_field|]);exact I.
Qed.

Fixpoint assignments_only(p:prog 64) := match p with
| Assign Local _ _ => true | Seq a b => assignments_only a && assignments_only b | _ =>false end.
Lemma YbnC {F} p : assignments_only p=true -> forall(s t:state 64 F),
evaluate(p,s)=(None,t) ->memory t=memory s /\ globals t=globals s.
Proof.
induction p;cbn[assignments_only];intros Ok st t E;try discriminate.
- destruct v;try discriminate;destruct(YcU _ _ _ _ E)as(? & _ & ->);split;reflexivity.
- apply Bool.andb_true_iff in Ok as[A B];destruct(Ya3 _ _ _ _ E)as(u & One & Two);destruct(IHp2 B _ _ Two)as[Mt Gt];rewrite Mt,Gt;exact(IHp1 A _ _ One).
Qed.

Definition YdOc {F} (s t:state 64 F)q parent ws :=
globals t=globals s /\ Ya t YbF q /\ memory t q=panSem.Word parent /\
(forall a,memory t a=written_value q ws a(memory s a)).
Lemma YgIA {F} key ws prog tail(s t:state 64 F)q parent:
init_fields s q ws prog -> Ya s key q ->
after_stores(List.length ws)prog=Seq(Assign Local YbF(Var Local key))tail ->
assignments_only tail=true -> QaP.framed YbF tail=true ->
List.Forall(fun x:N*word 64=>fst x<dimword 64)ws ->
(forall old,offset_value ws 0 old=panSem.Word parent) ->
evaluate(prog,s)=(None,t) -> YdOc s t q parent ws.
Proof.
intros Trace Q Code Assign Frame Fits Zero Run.
destruct(YeAi s q ws prog s t Trace eq_refl Run)as(u & Loc & G & Mem & Tail).
rewrite Code in Tail;destruct(Ya3 _ _ _ _ Tail)as(mid & Top & End).
destruct(YcU _ _ _ _ Top)as(v & Read & ->).
cbn[eval]in Read;rewrite Loc,Q in Read;injection Read as <-.
destruct(YbnC tail Assign _ _ End)as[Mt Gt].
split;[exact(eq_trans Gt G)|].
split;[unfold Ya;rewrite(Ybl YbF tail Frame _ _ _ End I);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(memory t=memory u)in Mt;rewrite Mt;split;[|exact Mem].
replace q with(q+n2w 0)%w at 1 by apply(proj1 WORD_ADD_0).
rewrite Mem,YSp;[apply Zero|vm_compute;reflexivity|exact Fits].
Qed.

Theorem Yer8 {F} (s t:state 64 F)q parent node seg len :
Ya s(strlit "fr")q -> Ya s YbF parent -> Ya s(strlit "node")node ->
Ya s(strlit "seg")seg -> Ya s(strlit "sl")len ->
evaluate(Yavc(strlit "fr"),s)=(None,t) ->YdOc s t q parent(YckU parent node seg len).
Proof.
intros Q T N S L;eapply(YgIA _ _ _ _ s t q parent(YfWg s q parent node seg len Q T N S L)Q eq_refl);
try reflexivity;repeat constructor.
Qed.
Theorem Yeex {F} (s t:state 64 F)q parent node idx :
Ya s(strlit "fr2")q -> Ya s YbF parent -> Ya s(strlit "node")node ->
Ya s(strlit "idx")idx ->
evaluate(Yavc(strlit "fr2"),s)=(None,t) ->YdOc s t q parent(YckR parent node idx).
Proof.
intros Q T N I0;eapply(YgIA _ _ _ _ s t q parent(Yfxj s q parent node idx Q T N I0)Q eq_refl);
try reflexivity;repeat constructor.
Qed.
End QCF.

Module Qe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QCF Qaxl Qfx QU QhP Qa7 QZ QaC QN QaX Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YDu(frames:list(word 64)) := match frames with q::_=>q|[]=>n2w 0 end.
Fixpoint deletion_stack(m:word 64->word_lab 64)low frames : Prop :=
match frames with
| []=>True
| q::rest=>low<=w2n q /\ q<>n2w 0 /\ m q=panSem.Word(YDu rest) /\
deletion_stack m(w2n q+40)rest end.

Lemma YcCe m m' frames low :
deletion_stack m low frames -> (forall a,low<=w2n a -> m' a=m a) ->
deletion_stack m' low frames.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack Same;[exact I|].
destruct Stack as(L & NZ & Cell & Rest);cbn[deletion_stack];rewrite Same by exact L.
repeat split;try assumption;apply(IH _ Rest);intros;apply Same;lia.
Qed.

Lemma YlS8 ws(q sp a:word 64)old :
List.Forall(fun iw:N*word 64=>fst iw<40)ws ->
w2n q+40<=w2n sp -> w2n sp<=w2n a ->written_value q ws a old=old.
Proof.
intros H Room High;revert old;induction H as[|[i w]tail Fits Rest IH];intro old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|Ne];[|reflexivity].
subst a;cbn[fst]in Fits;rewrite Yq in High by(pose proof(w2n_lt sp);lia);lia.
Qed.

Definition Y6j(ext:bool) := if ext then strlit "fr" else strlit "fr2".
Definition Ysk ext := DecCall(Y6j ext)One(strlit "scratch_alloc")
[panLang.Const(n2w 40)] (Yavc(Y6j ext)).
Definition push_locals {F} (s:state 64 F) (ext:bool) := (exists node,Ya s(strlit "node")node) /\
if ext then(exists seg len,Ya s(strlit "seg")seg /\ Ya s(strlit "sl")len)
else exists idx,Ya s(strlit "idx")idx.

Lemma YeA2 {F} ext(s t:state 64 F)q parent :
Ya s(Y6j ext)q -> Ya s YbF parent -> push_locals s ext ->
evaluate(Yavc(Y6j ext),s)=(None,t) ->
exists ws,YdOc s t q parent ws /\ List.Forall(fun iw:N*word 64=>fst iw<40)ws.
Proof.
intros Q T[[node N]Fields]Run;destruct ext.
- destruct Fields as(seg & len & S & L);eexists;split;[exact(Yer8 s t q parent node seg len Q T N S L Run)|repeat constructor].
- destruct Fields as(idx & I0);eexists;split;[exact(Yeex s t q parent node idx Q T N I0 Run)|repeat constructor].
Qed.

Theorem YdhL {F} ext(s t:state 64 F)sp fp frames :
code s=Yi -> FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) -> 0<w2n fp<=w2n sp ->
Ya s YbF(YDu frames) -> deletion_stack(memory s) (w2n sp)frames ->
push_locals s ext -> evaluate(Ysk ext,s)=(None,t) ->
exists q,Ya t YbF q /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\ w2n q+40<=w2n sp /\ deletion_stack(memory t) (w2n q) (q::frames) /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Range Top Stack Fields E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=Ypx(n2w 40)sp)in *.
specialize(Room(proj2 Range));change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:Ya entry(Y6j ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall k w,Y6j ext<>k ->Ya s k w ->Ya entry k w).
{ intros k w D H;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. }
assert(T:Ya entry YbF(YDu frames))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]F0];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct F0 as(seg & len & S & Sl);exists seg,len;split|destruct F0 as[idx I0];exists idx].
all: apply Other;[discriminate|assumption]. }
destruct(YeA2 ext entry u q _ Q T Inputs Fill)as(ws & (G & New & Parent & Effect) & Off).
assert(High:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a H;rewrite Effect,YlS8 with(sp:=sp)by assumption;change(memory z a=memory s a);rewrite Mem;reflexivity. }
exists q;split;[apply YcI;[destruct ext;discriminate|exact New]|].
split;[change(globals u=globals s |+ (strlit "scratch_ptr",ValWord q));rewrite G;exact Gl|split;[exact Above|split;[exact Room|split;[|exact High]]]].
change(deletion_stack(memory u) (w2n q) (q::frames));cbn[deletion_stack].
split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Parent|]]].
assert(Rest:deletion_stack(memory u) (w2n sp)frames)by(apply(YcCe _ _ _ _ Stack High)).
destruct frames;[exact I|];cbn[deletion_stack]in Rest |- *;destruct Rest as[L0 Rest];split;[lia|exact Rest].
Qed.

Import Qib QiC QbN.
Import lemmas.

Fixpoint scratch_sites(p:prog 64) : list(prog 64) := match p with
| DecCall _ _ f _ body =>
if bool_decide(f=strlit "scratch_alloc")then p::scratch_sites body else scratch_sites body
| Dec _ _ _ body | While _ body=>scratch_sites body
| Seq l r | If _ l r=>scratch_sites l ++ scratch_sites r
| _=>[]end.









Lemma Ykbj {F} (s t:state 64 F)low q frames :
Ya s YbF q -> deletion_stack(memory s)low(q::frames) ->
evaluate(Yd3J,s)=(None,t) ->
Ya t YbF(YDu frames) /\ deletion_stack(memory t) (w2n q+40)frames.
Proof.
intros Top(_ & _ & Cell & Rest)E.
destruct(YcU _ _ _ _ E)as(v & Read & ->).
assert(V:v=ValWord(YDu frames))by(apply(YPb s q 0 _ v Top);[rewrite(proj1 WORD_ADD_0);exact Cell|exact Read]).
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Rest].
Qed.
End Qe5.

Module Qkk.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw Qae QcE QaHO Qik Qdl QQ Qe5.
Definition named(k:string) : exp 64:=Var Local(strlit k).
Definition Y2D x y : exp 64:=Op Add[named x;named y].
Lemma Y0D {F} (s:state 64 F)x y a b :
Ya s(strlit x)a -> Ya s(strlit y)b ->
eval s(Y2D x y)=Some(ValWord(a+b)%w).
Proof.
intros A B;cbn[Y2D named eval extra.OPT_MMAP];rewrite A,B.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Lemma YfZD {F} dst src len tail(s t:state 64 F)v base n :
code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 -> w2n base+n<=dimword 64 ->
evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=Yi /\
YdA s u(w2n base)n /\ evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D N Fits Room E.
assert(NR:forall(a b:state 64 F)w,evaluate(copy_call dst src len,a)<>(Some(panSem.Return w),b))
by(intros a b w R;exact(Yih(copy_call dst src len)eq_refl _ _ _ R)).
destruct(Ydl _ _ _ _ _ NR E)as(u & Copy & Rest).
destruct(copy_call_range s u dst src len base n C D N Fits Room Copy)as(L & Keep).
exists u;split;[exact L|split;[exact(Qik.globals_check_sound _ YzT(copy_call dst src len)eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|auto].
Qed.

Theorem YcL0 {F} (s t:state 64 F)hp fp sp a b v :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "al") (n2w a) -> Ya s(strlit "bl") (n2w b) ->
a+b+32<dimword 64 ->
evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let next:=Yaa hp(n2w(a+b))in
v=ValWord hp /\ YaL t next fp sp /\ YbK next fp sp /\ w2n hp+a+b<=w2n next /\
YdA s t(w2n hp) (a+b).
Proof.
intros C P O A B Fit E next.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & ptr & allocated & last & Args & L & Run & Copies & ->).
change(extra.OPT_MMAP(eval s) [Y2D "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y0D _ _ _ _ _ A B),word_add_n2w in Args;injection Args as <-.
rewrite C in L;destruct(YAB _ _ _ _(dec_clock s)allocated hp fp sp ptr C P O L Run)
as(-> & Room & Pt & Ot & Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in *.
assert(H:Ya entry(strlit "out")hp /\ Ya entry(strlit "al") (n2w a) /\ Ya entry(strlit "bl") (n2w b))
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP & Al & Bl).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yaa hp(n2w(a+b))))as Max.
destruct(YfZD(named "out") (named "a") (named "al")_ entry last v hp a Ce HP Al ltac:(lia)ltac:(lia)Copies)
as(mid & L1 & G1 & C1 & First & Tail).
assert(Hm:Ya mid(strlit "out")hp /\ Ya mid(strlit "al") (n2w a) /\ Ya mid(strlit "bl") (n2w b))
by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1 & Al1 & Bl1).
assert(Base:w2n(hp+n2w a)%w=w2n hp+a)by(apply Yq;lia).
destruct(YfZD(Y2D "out" "al") (named "b") (named "bl")_ mid last v _ b C1
(Y0D _ _ _ _ _ Hp1 Al1)Bl1 ltac:(lia)ltac:(rewrite Base;lia)Tail)
as(done0 & L2 & G2 & C2 & Second & Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Yak5 done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
split;[reflexivity|split;[change(YaL done0 next fp sp);unfold YaL;rewrite G2,G1;exact Pt|split;[exact Ot|split;[unfold next;lia|]]]].
intros addr Range;change(memory done0 addr=memory s addr).
rewrite Second by(rewrite Base;destruct Range;[left|right];lia).
rewrite First by(destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
Qed.
End Qkk.

Module QaOv.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw Qae QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Lemma YcSb {F} g p tail(s t:state 64 F)v :
eval s g=Some(ValWord(n2w 1)) -> ends_path p=true ->
evaluate(Seq(If g p panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intros Guard Ends E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrz _ _ _ _ Guard)in E.
destruct(evaluate(p,s))as[[r|]u]eqn:R;[injection E as -> ->;reflexivity|exfalso;exact(Y5r _ Ends _ _ R)].
Qed.
Lemma YaRQ {F} g p tail(s:state 64 F):
eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)tail,s)=evaluate(tail,s).
Proof.
intro Guard;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(Yn1 _ _ _ _ Guard),(evaluate_eqn panLang.Skip);reflexivity.
Qed.

Lemma YfNF {F} (s t:state 64 F)v :
Ya s(strlit "nc") (n2w 0) ->
evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 0) /\ memory t=memory s /\ globals t=globals s.
Proof.
intros Child E.
pose proof(branch_guard _ _ _ _ Child:(eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 1))))as Guard.
pose proof(YcSb _(panLang.Return(panLang.Const(n2w 0)))_ s t v Guard eq_refl E)as R.
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as <- <-;auto|discriminate].
Qed.

Theorem YipB {F} (s t:state 64 F)node child v :
Ya s(strlit "node")node -> Ya s(strlit "nc")child -> child<>n2w 0 ->
memory s child=panSem.Word(n2w 3) ->
evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->
v=ValWord node /\ globals t=globals s /\ memory t(node+n2w 48)%w=panSem.Word child /\
(forall a,a<>(node+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Node Child NZ Tag E.
assert(G:eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E;rewrite(YaRQ _ _ _ s G)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vck & u & Read & Body & ->).
change(eval s(panLang.Load One(increment(strlit "nc") (n2w 0)))=Some vck)in Read.
cbn[eval]in Read;rewrite(Ybc s(strlit "nc")child(n2w 0)Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as <-.
set(entry:=set_var(strlit "ck") (ValWord(n2w 3))s)in *.
assert(K:Ya entry(strlit "ck") (n2w 3) /\ Ya entry(strlit "node")node /\ Ya entry(strlit "nc")child)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as(Ck & Nd & Nc).
assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _)_,_)=_=>pose proof(YcSb _ p _ entry u v G3 eq_refl Body)as R end.
lazymatch type of R with evaluate(Seq ?p _,_)=_=>assert(NR:forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b))by
(intros a b w S;exact(Yih p eq_refl _ _ _ S))end.
destruct(Ydl _ _ _ _ _ NR R)as(z & Write & Ret).
destruct(YbE entry z _(Var Local(strlit "nc"))_ _(Ybc _ _ _ _ Nd)Nc Write)as(_ & SetChild & Other).
destruct(Ybi _ _ _ _ Write)as[L Gs].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite L;exact Nd).
destruct(Yak5 z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|exact(conj Gs(conj SetChild Other))].
Qed.
End QaOv.

Module QaQV.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Lemma Yghl {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)hp fp sp v :
lookup_code Yi(strlit "node_new_leaf")args=Some(pc,(ls,rt)) ->
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->YZs s t hp 64 v.
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
intros L C P O E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ Rel];apply bool_decide_spec in Rel.
inversion Rel as[|? a ? ta A R1];subst;clear Rel.
inversion R1 as[|? b ? tb B R2];subst;clear R1.
inversion R2 as[|? c ? tc D0 R3];subst;clear R2.
inversion R3 as[|? d ? td D1 R4];subst;clear R3.
inversion R4;subst;clear R4.
destruct a as[a| | ],b as[b| | ],c as[c| | ],d as[d| | ];try discriminate A;try discriminate B;try discriminate D0;try discriminate D1.
eapply Yado in E;[exact E|exact C|exact(proj1 P)|exact(proj1(proj2 O))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];
cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.
Definition Yb3o(extension:bool):=if extension then strlit "node_new_ext" else strlit "node_new_leaf".
Definition YjNc(extension:bool):N:=if extension then 56 else 64.
Lemma YlvU {F} extension es(s t:state 64 F)hp fp sp v :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(panLang.Call None(Yb3o extension)es,s)=(Some(panSem.Return v),t) ->
YZs s t hp(YjNc extension)v.
Proof.
intros C P O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[args|];try discriminate E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;try discriminate E;destruct r;try discriminate E.
destruct(negb _);try discriminate E;injection E as -> <-;rewrite C in L;destruct extension.
- exact(YduH args pc ls rt(dec_clock s)z hp fp sp v L C P O Run).
- exact(Yghl args pc ls rt(dec_clock s)z hp fp sp v L C P O Run).
Qed.
Lemma YcDp {F} extension es(s t:state 64 F)hp fp sp v :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(panLang.Call None(Yb3o extension)es,s)=(Some(panSem.Return v),t) ->
exists next,v=ValWord hp /\ w2n hp<=w2n next /\
YaL t next fp sp /\ YbK next fp sp /\ Yuy s t(w2n fp).
Proof.
intros C P O E;pose proof(YlvU _ _ s t hp fp sp v C P O E)as Fresh.
destruct(YaBj _ _ _ _ _ _ _ P O Fresh)as[Pt Ot].
destruct Fresh as(V & Room & Ceiling & G & Other);eexists;split;[exact V|split;[|split;[exact Pt|split;[exact Ot|]]]].
- exact(N.le_trans _ _ _(N.le_add_r _ _)Room).
- intros a H;apply Other;right;destruct O as(_ & _ & Fp & _);change(w2n Yy)with scratchStart in Ceiling;lia.
Qed.
End QaQV.

Module QDd.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Definition concat_finish := match Yh guestFn__delete_ext_finish with
| Seq _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Y47 : exp 64:=panLang.Load One(increment(strlit "nc")(n2w 40)).
Definition YaFo {F} (s t:state 64 F) (hp fp sp:word 64) :=
exists next,w2n hp<=w2n next /\ YaL t next fp sp /\ YbK next fp sp /\ Yuy s t(w2n fp).

Lemma YiYX {F} (s t:state 64 F)g xs ys v :
evaluate(Seq(If g(panLang.Call None(Yb3o true)xs)panLang.Skip)
(panLang.Call None(Yb3o false)ys),s)=(Some(panSem.Return v),t) ->
(evaluate(panLang.Call None(Yb3o true)xs,s)=(Some(panSem.Return v),t)) \/
(evaluate(panLang.Call None(Yb3o false)ys,s)=(Some(panSem.Return v),t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None(Yb3o true)xs,s))as[[r|]u]eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.

Theorem Yipy {F} (s t:state 64 F)hp fp sp al bl v :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "sl") (n2w al) -> eval s Y47=Some(ValWord(n2w bl)) ->
al+bl+32<dimword 64 -> evaluate(concat_finish,s)=(Some(panSem.Return v),t) ->
YaFo s t hp fp sp.
Proof.
intros C P O A B Fit E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & buf & z & u & Args & L & Cat & Finish & ->).
change(extra.OPT_MMAP(eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));Y47]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "sl")=Some(ValWord(n2w al)))in A;rewrite A,B in Args.
destruct(eval s(named "seg"))as[seg|];try discriminate Args;destruct(eval s(panLang.Load One _))as[b|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al") (n2w al) /\ Ya entry(strlit "bl")(n2w bl))
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl].
destruct(YcL0 entry z hp fp sp al bl buf C P O Al Bl Fit Cat)as(-> & P1 & O1 & Room & SeparateBytes).
set(h:=Yaa hp(n2w(al+bl)))in *.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(cl & last & _ & Choose & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st)in Choose end.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat)C).
destruct(YiYX start last _ _ _ v Choose)as[Ext|Leaf].
all: first[destruct(YcDp true _ start last h fp sp v Cs P1 O1 Ext)as(next & _ & Rise & P2 & O2 & High)
|destruct(YcDp false _ start last h fp sp v Cs P1 O1 Leaf)as(next & _ & Rise & P2 & O2 & High)].
all: exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;
change(memory last addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);
apply SeparateBytes;right;destruct O1 as(_ & H1 & Fp1 & _);lia.
Qed.
End QDd.

Module QaTy.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Lemma YccE {F} (s t:state 64 F)g f es p v :
evaluate(Seq(If g(panLang.Call None f es)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->
evaluate(panLang.Call None f es,s)=(Some(panSem.Return v),t) \/ evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None f es,s))as[[r|]u]eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.

Definition YaT3 := match Yh guestFn__collapse_branch with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq(If _(Dec _ _ _(Dec _ _ _(Seq _ alloc)))_)_))))))=>alloc
| _=>panLang.Skip end.
Definition YaM8 := match YaT3 with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yaqy:exp 64:=panLang.Load One(increment(strlit "child")(n2w 40)).

Lemma Yh5X {F} (s t:state 64 F)hp fp sp bl v :
code s=Yi -> YaL s hp fp sp ->YbK hp fp sp ->
eval s Yaqy=Some(ValWord(n2w bl)) -> 1+bl+32<dimword 64 ->
evaluate(YaM8,s)=(Some(panSem.Return v),t) -> YaFo s t hp fp sp.
Proof.
intros C P O B Fit E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & ->).
change(extra.OPT_MMAP(eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yaqy]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite B in Args.
destruct(eval s(named "nib"))as[seg|];try discriminate Args;destruct(eval s(panLang.Load One _))as[b|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al") (n2w 1) /\ Ya entry(strlit "bl")(n2w bl))
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl].
destruct(YcL0 entry z hp fp sp 1 bl buf C P O Al Bl Fit Cat)as(-> & P1 & O1 & Room & Bytes).
set(h:=Yaa hp(n2w(1+bl)))in *.
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st)in Choose end.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat)C).
destruct(YccE start u _ _ _ _ v Choose)as[Leaf|Ext].
all: first[destruct(YcDp true _ start u h fp sp v Cs P1 O1 Ext)as(next & _ & Rise & P2 & O2 & High)
|destruct(YcDp false _ start u h fp sp v Cs P1 O1 Leaf)as(next & _ & Rise & P2 & O2 & High)].
all: exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;
change(memory u addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);
apply Bytes;right;destruct O1 as(_ & H1 & Fp1 & _);lia.
Qed.
End QaTy.

Module QdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcJ QPi Qc2 Qak QJ Qaa QU Qfb QaF QaJ QY QT QN QcE QaM Qyj QaB QdQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YfU:=Yh guestFn_payload_header.
Definition Ychb(p:prog 64):=match p with Seq(StoreByte _ _)_=>true|_=>false end.
Definition marked_tail mark p:=match prefix_target mark[]p with Some(Seq _ q)=>q|_=>Skip end.
Definition byte_tail:=marked_tail Ychb YfU.
Definition YauM:prog 64:=StoreByte(loc "tmp") (Const(n2w 192)).
Example first_byte_site:prefix_target Ychb[]YfU=Some(Seq YauM byte_tail).
Proof. reflexivity. Qed.
Definition Yf2T offset src:=Store(increment(strlit "h")(n2w offset))(YkL(strlit "pl")src).
Definition YhI2(p:prog 64):=match p with Seq(Store _(panLang.Load _(Op _[_;Const n])))_=>bool_decide(n=n2w 88)|_=>false end.
Definition copy_tail:=match marked_tail YhI2 byte_tail with Seq _ q=>q|_=>Skip end.


Definition YlNk(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "wd_rlp_slices")|_=>false end.


Definition after_alloc:=marked_tail YlNk copy_tail.







Import lemmas.
Import Qa8.
Lemma Y9I {F} a b q(s t:state 64 F)ret:
evaluate(Seq(StoreByte a b)q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(StoreByte a b,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(StoreByte a b,s))as[[out|]u]eqn:B;[|eauto].
intros[= -> _];rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate B.
destruct(mem_store_byte _ _ _ _ _);discriminate B.
Qed.
Definition payload_fields_body:=match YfU with Dec _ _ _ q=>q|_=>Skip end.




Lemma YaEA {F} (s t:state 64 F)a b:evaluate(StoreByte a b,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
destruct(mem_store_byte _ _ _ _ _);[intros[= <-];reflexivity|discriminate].
Qed.
Lemma YJV {F} (s:state 64 F)key off v:eval s(YkL key off)=Some(ValWord v) ->
exists ptr,Ya s key ptr /\Yj s ptr off=panSem.Word v.
Proof.
intro L;pose proof L as X;unfold YkL in X;cbn[eval]in X.
destruct(eval s(increment key(n2w off)))as[[[k]| |]|]eqn:A;try discriminate X.
destruct(YDM _ _ _ _ A)as(ptr & i & P & _);exists ptr;split;[exact P|].
exact(Ym5 _ _ _ _(Ybc _ _ _(n2w off)P)L).
Qed.
End QdB.

Module QDe.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QaTy QdB.
Import panProps.



Lemma YayW {F} f es(s t:state 64 F): evaluate(panLang.Call None f es,s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_))as[[r|]u];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
End QDe.

Module Qmg.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ Qkn QU Qdz QaP QaJ QbN QaY QDe.
Definition YauY := match Yh guestFn__collapse_branch with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition Yao4 := match YauY with While _ p=>p|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp Less(named "i")(panLang.Const(n2w 16)).
Definition Yb0Z {F} (s:state 64 F) :=exists j,j<16 /\ Ya s(strlit "idx")(n2w j).

Lemma Yh56 {F} (s t:state 64 F)i :
i<16 -> Ya s(strlit "i")(n2w i) ->Yb0Z s ->
evaluate(Yao4,s)=(None,t) ->Ya t(strlit "i")(n2w(i+1)) /\Yb0Z t.
Proof.
intros Small I B E.
pose proof(Yor(strlit "i")Yao4 1 eq_refl s _ I)as Advance;rewrite E in Advance.
cbn[Yuo]in Advance;rewrite word_add_n2w in Advance;split;[exact Advance|].
destruct(Ya3 _ _ _ _ E)as(u & Pick & Inc).
assert(Idx:Yb0Z u).
{ destruct(YpI _ _ s u Pick)as[(w & _ & _ & SetIdx)| ->];[|exact B].
destruct(Ya3 _ _ _ _ SetIdx)as(z & Count & Save).
destruct(YcU _ _ _ _ Count)as(count & _ & ->).
assert(Iz:Ya(set_var(strlit "count")count s)(strlit "i")(n2w i))by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite(YMQ _ _ _ _ _ Iz Save).
exists i;split;[exact Small|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
destruct Idx as(j & R & J);exists j;split;[exact R|];unfold Ya in J |- *.
lazymatch type of Inc with evaluate(?p,_)=_ => rewrite(Ybl(strlit "idx")p eq_refl _ _ _ Inc Logic.I)end;exact J.
Qed.

Theorem YeiL {F} (s t:state 64 F)i :
i<=16 -> Ya s(strlit "i")(n2w i) ->Yb0Z s ->
evaluate(YauY,s)=(None,t) ->Yb0Z t.
Proof.
remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Bound I Idx E;change(evaluate(While scan_guard Yao4,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s scan_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[injection E as <-;exact Idx|].
assert(Small:i<16).
{ destruct(N.eq_dec i 16)as[->|N];[|lia];unfold scan_guard,named in G;cbn[eval]in G;rewrite I in G;change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as <-;discriminate Z. }
destruct(clock s=?0);[discriminate E|];destruct(evaluate(Yao4,dec_clock s))as[[r|]mid]eqn:B.
- pose proof(Yih Yao4 eq_refl _ _ _ B)as Bad;destruct r;contradiction || discriminate E.
- destruct(Yh56(dec_clock s)mid i Small I Idx B)as(Advance & Next).
exact(IH(16-(i+1))ltac:(lia)mid t(i+1)eq_refl ltac:(lia)Advance Next E).
Qed.
End Qmg.

Module Qay0.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ Qkn QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Fixpoint exits_or_tail(p:prog 64):bool :=match p with
| panLang.Call None _ _|panLang.Return _ =>true
| Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>exits_or_tail q
| If _ l r=>exits_or_tail l && exits_or_tail r | _=>false end.
Lemma YfVK {F} p : exits_or_tail p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;cbn[exits_or_tail];intros Ok st t E;try discriminate Ok.
- destruct(YdH _ _ _ _ _ _ E)as(? & ? & _ & R & _);eapply IHp;eassumption.
- destruct(Ya3 _ _ _ _ E)as(? & _ & R);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Ok as[L R];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct o;[discriminate Ok|exact(YayW _ _ _ _ E)].
- destruct(Yhj _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ? & ? & _ & _ & _ & R & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.

Lemma Yguu {F} g p q(s t:state 64 F)v :
exits_or_tail p=true -> evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t) \/ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(p,s))as[[r|]u]eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact(YfVK p End s u P)].
Qed.

Definition Ybpn:=match Yh guestFn__collapse_branch with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition YaAl:=match Ybpn with Seq _(Seq(If _ q _)_)=>q|_=>panLang.Skip end.
Definition YdzT : exp 64:=Op Add[named "node";panLang.Const(n2w 32);Panop Mul[named "idx";panLang.Const(n2w 8)]].
End Qay0.

Module Qaxm.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw Qae QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Definition saved_slot := panLang.Load One(increment YbF(n2w 32)).
Definition YaqN : exp 64 := Op Add[Var Local(strlit "fnode");panLang.Const(n2w 32);Panop Mul[saved_slot;panLang.Const(n2w 8)]].
Definition YcNR := panLang.Store YaqN(Var Local(strlit "res")).



Lemma YkZL {F} (s:state 64 F)frame slot :
Ya s YbF frame ->memaddrs s(frame+n2w 32)%w -> memory s(frame+n2w 32)%w=panSem.Word slot ->
eval s saved_slot=Some(ValWord slot).
Proof.
intros T D Cell;unfold saved_slot;cbn[eval];rewrite(Ybc _ _ _ _ T).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
End Qaxm.

Module QEp.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ Qkn QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Definition Yczi f args:prog 64 := panLang.Call(Some(Some(Local,strlit "res"),None)) (strlit f)args.
Definition YcgV := Seq YcNR(Yczi "_collapse_branch" [named "fnode"]).
Definition YbGs := [named "fnode";panLang.Load One(increment YbF(n2w 24));saved_slot;named "res"].
Definition Ybro :=Yczi "_delete_ext_finish" YbGs.
Definition YavN := Cmp Equal(panLang.Load One(increment YbF(n2w 16))) (panLang.Const(n2w 2)).
Example unwind_branches : Ycdk=If YavN Ybro YcgV.
Proof. reflexivity. Qed.
End QEp.

Module QmH.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Definition frame_credit limit {F} (s:state 64 F):=
1+(limit-N.max scratchStart(YMk s "top"))/40.
End QmH.

Module Q7A.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QcJ Qdz.
Definition YcHZ:=match declaration_named(strlit "auth_regular_gas")YaOR with
|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YGR off:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w off)]):exp 64.





Definition Yet8:=match declaration_named(strlit "floor_tokens_in_calldata")YaOR with Some p=>p|None=>Skip end.
Definition YbT3:=Seq YcHZ Yet8.




Import QaB.



Import alist.
Import Qe7 Qcv QoF QbP Qag Qbl Qfb.
Definition tx_key:=strlit "tx".
Definition Y2e:=strlit "sender".
Lemma Yhi4 {F} (s:state 64 F)f actuals p ls sh decl shape:
OPT_MMAP(eval s)Yay9=Some actuals ->
FLOOKUP Yi f=Some([(tx_key,One);(Y2e,One)],(decl,shape)) ->
code s=Yi ->lookup_code(code s)f actuals=Some(p,(ls,sh)) ->
FLOOKUP ls tx_key=FLOOKUP(locals s)tx_key.
Proof.
intros A D C L;cbn[Yay9 loc OPT_MMAP eval option.OPTION_BIND]in A.
unfold tx_key,Y2e in *.
destruct(FLOOKUP(locals s)(strlit "tx"))as[v|];[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "sender"))as[w|];[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as _ <- _|discriminate L].
cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition fee_mark(p:prog 64):=match p with Seq(If _(Assign Local nm _)_)_=>bool_decide(nm=strlit "auth_regular_gas")|_=>false end.




Lemma YcAe {F} (a b:state 64 F):
FLOOKUP(locals a)tx_key=FLOOKUP(locals b)tx_key ->Yx a=Yx b ->
memaddrs a=memaddrs b ->forall off,eval a(YGR off)=eval b(YGR off).
Proof.
intros Ptr M Dom off;unfold YGR;cbn[eval OPT_MMAP option.OPTION_BIND];unfold tx_key in Ptr;rewrite Ptr.
destruct(FLOOKUP(locals b)(strlit "tx"))as[[[x]| |]|];try reflexivity.
cbn[ValWord mem_load mem_load_f is_wf_shape];pose proof(f_equal fst M)as Mem;change(memory a=memory b)in Mem.
rewrite Dom,Mem;reflexivity.
Qed.
End Q7A.

Module Qacb.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qiz Qg1 QZ QQ Qf2 QcE.
Import Parameters SourceSemantics.
Definition Yfet:=Yh guestFn_count_tokens_in_data.
Definition Yd2c:exp 64:=Op asm.Add[loc "p";loc "i"].
Definition zero_test:exp 64:=Cmp asm.Equal(LoadByte Yd2c)(Const(n2w 0)).
Definition inc k:prog 64:=Assign Local(strlit k)(increment(strlit k)(n2w 1)).
Definition YccN:=Seq(If zero_test(inc "zeros")Skip)(inc "i").
Definition Yhid:exp 64:=Cmp asm.Lower(loc "i")(loc "n").
Definition YdcM:=While Yhid YccN.
Lemma Yf8K {F} k(s t:state 64 F)w:Ya s(strlit k)w ->evaluate(inc k,s)=(None,t) ->
t=set_var(strlit k)(ValWord(w+n2w 1)%w)s.
Proof. intros H E;destruct(YcU _ _ _ _ E)as(v & V & ->);rewrite(Ybc _ _ _ _ H)in V;injection V as <-;reflexivity. Qed.
Lemma Yly8 {F} (s t:state 64 F)p i n z:
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s(strlit "zeros")z ->
w2n z<=w2n i ->w2n i<w2n n ->evaluate(YccN,s)=(None,t) ->
exists zz,Ya t(strlit "i")(i+n2w 1)%w /\Ya t(strlit "zeros")zz /\
w2n zz<=w2n i+1 /\sourceBase<=w2n(p+i)%w<heapEnd.
Proof.
intros M P I Nn Z Zi Lt E;destruct(Ya3 _ _ _ _ E)as(m & Test & Add).
assert(Addr:eval s Yd2c=Some(ValWord(p+i)%w)).
{ cbn[Yd2c loc eval OPT_MMAP];rewrite P,I;change(Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Read:exists v,eval s(LoadByte Yd2c)=Some v).
{ pose proof Test as T;rewrite evaluate_eqn in T;cbn[evaluate_body zero_test eval]in T;
rewrite Addr in T;cbn[ValWord]in T;cbn[eval];rewrite Addr;cbn[ValWord];destruct(mem_load_byte _ _ _ _);[eauto|discriminate T]. }
destruct Read as(v & V);destruct(Y5V true _ _ _(proj2 M)V)as(a & A & Range);rewrite Addr in A;injection A as <-.
assert(Im:Ya m(strlit "i")i)by(unfold Ya;rewrite(QaP.Ybl(strlit "i") (If zero_test(inc "zeros")Skip)eq_refl _ _ _ Test Logic.I);exact I).
pose proof(Yf8K _ _ _ _ Im Add)as ->.
destruct(YpI _ _ _ _ Test)as[(a & _ & _ & B)| ->].
- pose proof(Yf8K _ _ _ _ Z B)as ->;exists(z+n2w 1)%w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[rewrite Yq;pose proof(w2n_lt n);lia|exact Range]]].
- exists z;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia.
Qed.
Lemma Yly7 {F} (s t:state 64 F)p i n z:
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s(strlit "zeros")z ->
w2n z<=w2n i ->w2n i<=w2n n ->evaluate(YdcM,s)=(None,t) ->
exists zz,Ya t(strlit "zeros")zz /\Ya t(strlit "n")n /\w2n zz<=w2n n /\w2n n<=w2n i+Ywx(p+i)%w 1.
Proof.
remember(clock s)as fuel;revert s t i z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i z -> M P I Nn Z Zi In E;unfold YdcM in E;rewrite evaluate_eqn in E;cbn[evaluate_body Yhid loc eval]in E;rewrite I,Nn in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as <-;exists z;repeat split;assumption || lia. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YccN,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Yih YccN eq_refl _ _ _ Step)as Flow;destruct r;contradiction || discriminate E. }
destruct(Yly8(dec_clock s)u p i n z M P I Nn Z Zi Lt Step)as(zz & Next & Zz & Fit & Range).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "p")YccN eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:Ya u(strlit "n")n)by(unfold Ya;rewrite(QaP.Ybl(strlit "n")YccN eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;apply N.eqb_neq in Clock;cbn[clock set_clock dec_clock]in Cl.
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w zz eq_refl(YP _ _ _ _ Step M)Pu Next Nu Zz ltac:(lia)ltac:(lia)E)
as(last & Lz & Ln & Small & Budget).
pose proof(Y9M(p+i)%w 1 ltac:(split;reflexivity || discriminate)Range)as Dec.
rewrite WORD_ADD_ASSOC in Budget;exists last;repeat split;assumption || lia.
Qed.
Definition Yhie:exp 64:=Op asm.Add[loc "zeros";Panop Mul[Op asm.Sub[loc "n";loc "zeros"];Const(n2w 4)]].
Theorem Yib0 {F} (s t:state 64 F)p n ret:
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Yfet,s)=(Some(panSem.Return ret),t) ->
exists tokens,ret=ValWord tokens /\w2n n<=Yj2 1 /\w2n n<=w2n tokens<=4*w2n n.
Proof.
intros M P Nn Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(z & u & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A)as(i & v & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq YdcM(panLang.Return Yhie),start)=(Some(panSem.Return ret),v))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(YdcM,start))as[[r|]last]eqn:Loop.
{ injection B as -> _;exfalso;assert(No:@Yabt F(fun _=>False)YdcM)by(apply YaSJ;intros a b rv H;exact(Yih YccN eq_refl _ _ _ H));exact(No _ _ _ Loop). }
assert(Ps:Ya start(strlit "p")p)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:Ya start(strlit "n")n)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn).
assert(Is:Ya start(strlit "i")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Zs:Ya start(strlit "zeros")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yly7 start last p(n2w 0)n(n2w 0)M Ps Is Ns Zs ltac:(lia)ltac:(apply N.le_0_l)Loop)as(zz & Z & Nn' & Le & Bound).
assert(Cap:w2n n<=Yj2 1).
{ change(w2n n<=0+Ywx(p+n2w 0)%w 1)in Bound;unfold Ywx in Bound;unfold Yj2;rewrite !N.div_1_r in *;lia. }
apply Yuw in B;cbn[Yhie loc eval OPT_MMAP option.OPTION_BIND]in B;rewrite Z,Nn',Z in B.
change(Some(ValWord(zz+((n-zz)*n2w 4+n2w 0))%w)=Some ret)in B;rewrite(proj1 WORD_ADD_0)in B;injection B as <-.
eexists;split;[reflexivity|split;[exact Cap|]].
assert(Small:4*w2n n<dimword 64)by(change(w2n n<=31104957929)in Cap;change(4*w2n n<2^64);lia).

unfold word_add,word_mul;rewrite !w2n_n2w;rewrite word_sub_w2n by(apply WORD_LS;lia).
change(4 mod dimword 64)with 4;rewrite(N.mod_small((w2n n-w2n zz)*4))by lia;rewrite N.mod_small by lia;lia.
Qed.
Import alist.
Import QcJ Qag Qcv Q7A.
Definition Yckx:=match declaration_named(strlit "data_cost")YaOR with Some p=>p|None=>Skip end.
Definition YcNp:=match Yckx with Dec _ _ _ b=>b|_=>Skip end.


Theorem Ykf9 {F} (s t:state 64 F)ret:
mapped s -> evaluate(YaOR,s)=(Some(panSem.Return ret),t) ->
exists u last d n,reached YaOR s YcNp u /\evaluate(YcNp,u)=(Some(panSem.Return ret),last) /\
FLOOKUP(locals u)tx_key=FLOOKUP(locals s)tx_key /\Yx u=Yx s /\Ya u(strlit "data_n")n /\w2n n<=Yj2 1 /\Ya u(strlit "data_cost")d /\ w2n d<=16*w2n n.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ptr & a & P & A & _).
destruct(Yhm _ _ _ P)as(p & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(len & b & Nn & B & _).
destruct(Yhm _ _ _ Nn)as(n & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Site:reached YaOR s(DecCall(strlit "tokens_in_calldata")One(strlit "count_tokens_in_data")
[loc "data";loc "data_n"]Yckx)start).
{ unfold start;eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact P|reflexivity]]|eapply dec_run;[exact Nn|reflexivity]]. }
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site B)as(vs & pc & ls & rt & val & mid & end_ & Args & Look & Enter & Call & Cont & Tail).
assert(D:FLOOKUP Yi(strlit "count_tokens_in_data")=Some([(strlit "p",One);(strlit "n",One)],(Yfet,One)))by(vm_compute;reflexivity).
cbn[loc eval OPT_MMAP option.OPTION_BIND]in Args;unfold start in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;injection Args as <-.
assert(C:code start=Yi)by apply M.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in * end.
assert(Pc:Ya child(strlit "p")p)by(unfold Ya,child;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya child(strlit "n")n)by(unfold Ya,child;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yib0 child mid _ _ _ M Pc Nc Call)as(tok & -> & Cap & Lo & Hi).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & z & V & Body & _).
cbn[eval OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as <-.
assert(At:reached YaOR s YcNp(set_var(strlit "data_cost")(ValWord(tok*n2w 4)%w)(set_var(strlit "tokens_in_calldata")(ValWord tok)(set_locals(locals start)mid)))).
{ eapply reached_child;[exact Cont|eapply dec_run;[cbn[eval OPT_MMAP set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]]. }
eexists _,z,(tok*n2w 4)%w,n;split;[exact At|split;[exact Body|]].
split;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Yf6 no_reads(@YgZ F)Yfet eq_refl child mid _(proj1 M)Call)|].
split;[unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Cap|split]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 4:word 64))with 4;rewrite N.mod_small;[lia|change(w2n n<=31104957929)in Cap;change(w2n tok*4<2^64);lia].
Qed.
End Qacb.

Module Qacc.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Definition recipient:=strlit "recipient_regular_gas".
Definition init_code:=strlit "init_code_gas".
Definition recipient_site:=match declaration_named recipient YaOR with Some p=>p|_=>Skip end.
Definition recipient_choice:=match recipient_site with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition recipient_test:=match recipient_choice with If g _ _=>g|_=>Const(n2w 0)end.
Definition Yffa:=match recipient_choice with If _ _ q=>q|_=>Skip end.
Definition YaYQ:=match recipient_site with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>Skip end.






Definition Ycpt:exp 64:=Panop Mul[Const(n2w 2);Shift ast.Lsr(increment(strlit "data_n")(n2w 31))(Const(n2w 5))].
Lemma Yja1 {F} (s:state 64 F)v:eval s Ycpt=Some v ->
exists w,v=ValWord w /\w2n w<2^60.
Proof.
unfold Ycpt;cbn[eval OPT_MMAP option.OPTION_BIND];fold(eval s(increment(strlit "data_n")(n2w 31))).
destruct(eval s(increment(strlit "data_n")(n2w 31)))as[[[x]| |]|];try discriminate.
intro V;change(Some(ValWord((n2w 2)*word_lsr x 5)%w)=Some v)in V;injection V as <-;eexists;split;[reflexivity|].
unfold word_mul;rewrite w2n_n2w,w2n_lsr;change((2*(w2n x/32))mod(2^64)<2^60).
pose proof(w2n_lt x);change(w2n x<2^64)in H;rewrite N.mod_small;lia.
Qed.
Definition Ykzu {F} (s:state 64 F):=exists r i,Ya s recipient r /\Ya s init_code i /\w2n r<=12000 /\w2n i<2^60.
Lemma YkzC {F} (s t:state 64 F):
Ya s recipient(n2w 0) ->Ya s init_code(n2w 0) ->
evaluate(recipient_choice,s)=(None,t) ->Ykzu t.
Proof.
intros R I E.
change(evaluate(If recipient_test(Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code Ycpt))Yffa,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(Ya3 _ _ _ _ E)as(u & A & B);destruct(YcU _ _ _ _ A)as(v & [= <-] & ->).
destruct(YcU _ _ _ _ B)as(val & V & ->);destruct(Yja1 _ _ V)as(n & -> & Bound).
exists(n2w 12000),n;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;exact Bound.
- destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & _ & _ & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Rs:Ya start recipient(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Is:Ya start init_code(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(Il:Ya last init_code(n2w 0))by(unfold Ya;lazymatch type of Body with evaluate(?p,_)=_=>rewrite(QaP.Ybl init_code p eq_refl _ _ _ Body Logic.I)end;exact Is).
assert(Rl:exists n,Ya last recipient n /\ w2n n<=12000).
{ destruct(YpI _ _ _ _ Body)as[(a & _ & _ & Run)| ->];[|exists(n2w 0);split;[exact Rs|vm_compute;discriminate]].
destruct(Ya3 _ _ _ _ Run)as(tmp & A & More);destruct(YcU _ _ _ _ A)as(v' & [= <-] & ->).
destruct(YpI _ _ _ _ More)as[(b & _ & _ & Add)| ->].
- destruct(YcU _ _ _ _ Add)as(v' & Sum & ->);cbn[eval OPT_MMAP set_var set_locals locals option.OPTION_BIND]in Sum;rewrite FLOOKUP_UPDATE in Sum;injection Sum as <-.
eexists;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
- exists(n2w 3000);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate]. }
destruct Rl as(n & Nn & Small);exists n,(n2w 0);split;[apply YcI;[discriminate|exact Nn]|split;[apply YcI;[discriminate|exact Il]|split;[exact Small|reflexivity]]].
Qed.
End Qacc.
