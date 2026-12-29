From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0005 ProofBatch0026 ProofBatch0024 ProofBatch0012 ProofBatch0007 ProofBatch0008 ProofBatch0009 ProofBatch0006.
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

Module Qa6w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa0Z Qa18.
Definition saved_slice(mem:word64->word_lab 64) (rec nib len:word64) :=
mem(rec+n2w 64)%w=Word nib/\ mem(rec+n2w 72)%w=Word len.
End Qa6w.

Module Qa6x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G.
Lemma Yb6o {F} (s t:state 64 F)root lo hi f fs guard:
Ya s YbJ root ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbJ(n2w 40))
(Op Add[panLang.Load One(increment YbJ(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
Yu2 s t(w2n root+88).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtD _ _ _ _ Run)as(v&Val).
destruct(YAX _ _ _ _ Val)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Top)Val Run)as(_&_&Other).
intros a Above;apply Other;intros ->;destruct Chain as(_&_&High&_);rewrite Yq in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as<-;intros a Above;reflexivity.
Qed.

Lemma Yb6p {F} (s t:state 64 F)root lo hi slot fs:
slot<15 ->Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaCg,s)=(None,t) ->Yu2 s t(w2n root+88).
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya4 _ _ _ _ Test)as(v&Store&Assigns).
assert(TU:Ya u YbJ root).
{ unfold u,Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybd u _ _(n2w 32)TU)as Addr;unfold increment,YbJ in Addr.
destruct(YbH u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_&W&Other).
pose proof(YaCh(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybj _ _ _ _ Store)as(L&G).
destruct(Ya4 _ _ _ _ Assigns)as(z&S&M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YN4 _ _ _ _ _ IV S)as ->.
destruct(YcX _ _ _ _ M)as(m& [= <-] & ->).
intros a Above;change(memory v a=memory s a);apply Other;intros ->;destruct Chain as(_&_&High&_);rewrite Yq in Above by lia;lia.
Qed.

Lemma Yb6q {F} (s t:state 64 F)hp fp sp hi br root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w 15) ->
Ya s YxB br ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaCg,s)=(None,t) ->Yu2 s t(w2n root+88).
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya4 _ _ _ _ E)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(YaFf,start)=(None,t))in Test.
assert(Words:Ya start YbJ root/\ Ya start YxB br/\ Ya start Ygv(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].

pose proof Chain as Live;destruct Chain as(_&Low&Hi&Fields&prev&Link&Ch).
destruct(YaHm start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test)as(_&High).
intros a Above;apply High;lia.
Qed.
End Qa6x.

Module Qa6y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G Qa1H Qa6x Qa6w.
Lemma Yb6r {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->Ya s YxB br ->
Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFM,s)=(None,t) ->Yu2 s t(w2n root+88).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya4 _ _ _ _ E)as(u&Child&Tail);destruct(Ya4 _ _ _ _ Tail)as(v&Occ&Cursor).
destruct(YbH s u child_address(Var Local(strlit "result"))_ _(YaFN s br slot Br Idx)Rv Child)as(_&_&Other).
destruct(Ybj _ _ _ _ Child)as(L&G).
assert(High:Yu2 s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbJ root)by(unfold Ya;rewrite L;exact Top).
pose proof(Yb6o u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(YaFO u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv&Gv&Cv).
assert(Keep:forall key w,Ya s key w ->Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
assert(End:Yu2 v t(w2n root+88)).
{ destruct(N.ltb_spec slot 15)as[Small|Last].
- exact(Yb6p v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor).
- assert(slot=15)by lia;subst slot;apply(Yb6q v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+eapply YQ;[exact Occ|eapply YQ;[exact Child|exact M]].
+unfold YaL;rewrite Gv,G;exact P. }
intros a Above;rewrite End,Middle by exact Above;apply High;destruct Chain as(_&Low&_);lia.
Qed.
Lemma Yb6s {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFR,s)=(None,t) ->Yu2 s t(w2n root+88).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdU _ _ _ _ _ _ E)as(b&u&Loaded&B& ->).
rewrite(YQj _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdU _ _ _ _ _ _ B)as(i&v&Read&Updates& ->).
assert(T:Ya start YbJ root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YQj start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbJ root/\ Ya entry(strlit "i") (n2w slot) /\
Ya entry YxB br/\ Ya entry(strlit "result")rv/\ Ya entry Ygv(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(T' &I&Br&R&Md).

exact(Yb6r entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem Yb6t {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd Ylq,s)=(None,t) ->Yu2 s t(w2n root+88).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YaFv z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(Yb6s z u hp fp sp hi br root rv slot fs(YQ _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Ygv(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
intros a At;change(memory u a=memory s a);rewrite Resume by exact At;apply Above;destruct Chain as(_&Low&_);lia.
Qed.
End Qa6y.

Module Qa6z.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w.
Lemma Yb6u {F} (s t:state 64 F)tag q top:
FLOOKUP(locals s)(strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
Ya s YbJ top ->
evaluate(YaAD,s)=(None,t) ->memory t q=Word top/\ forall a,a<>q ->memory t a=memory s a.
Proof.
intros D Top E.
destruct(Ya4 _ _ _ _ E)as(u&Link&Tail).
assert(Addr:eval s(Op Add[YaAC;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaAC eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbH s u _(Var Local YbJ)q top Addr Top Link)as(_&Stored&Other).
destruct(Ya4 _ _ _ _ Tail)as(v&AssignTop&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&Choose&Mode).
destruct(YcX _ _ _ _ AssignTop)as(p&_& ->).
destruct(YcX _ _ _ _ Mode)as(m&_& ->).
assert(Keep:memory z=memory u).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval _ _)as[[[w]| | ]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose;destruct(YcX _ _ _ _ Choose)as(v&_& ->);reflexivity. }
cbn[set_var set_locals memory];rewrite Keep;split;[exact Stored|exact Other].
Qed.

Theorem Yb6v {F} (s t:state 64 F)hp fp sp root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s Ygv(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd Ylq,s)=(None,t) ->
Yu2 s t(w2n sp) /\
((Ya t Ygv(n2w 0) /\ Ya t YbJ root) \/exists q,Ya t YbJ q/\ Ya t Ygv(n2w 2) /\ memory t q=Word root/\ w2n q+88<=w2n sp/\
(memory t(q+n2w 8)%w=Word(n2w 1) ->exists nib len,saved_slice(memory t)q nib len/\ 0<w2n len)).
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
destruct(Yb6n _ _ _ _(dec_clock s)z hp fp sp val L M Ptr O Run)as[High Slice].
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
Yu2 s(YcQ s u(strlit "d")) (w2n sp) /\ (Ya(YcQ s u(strlit "d"))Ygv(n2w 0) /\ Ya(YcQ s u(strlit "d"))YbJ root)).
{ intros child V;rewrite V in D;rewrite(YaHf entry u child D Tail).
split;[exact High|split];apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|discriminate|unfold Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top]. }
destruct Post as[(V&_)|[(child&V&_)|(f& (q&V&NZ&Floor&Room&Pt&Ot&Fields&Ch) &Own)]].
- destruct(Child(n2w 0)V);auto.
- destruct(Child child V);auto.
- rewrite V in D;pose proof(YaHg entry u q D Tail)as Install.
pose proof(Yb6u entry u(ValWord(n2w 1))q root D T Install)as[Stored Keep].
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(_&Top' &Mode' &_).
split.
+intros a Lo;change(memory u a=memory s a);rewrite Keep by(intro Eq;subst;lia);apply High,Lo.
+right;exists q;split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|]].
split;[exact Stored|split;[exact Room|]].
assert(Away:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i B Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt sp);lia);lia. }
intros K;change(memory u(q+n2w 8)%w=Word(n2w 1))in K;rewrite Keep in K by(apply Away;lia).
destruct(Slice q V K)as(nib&len&Nib&Len&Pos).
exists nib,len;split;[|exact Pos];change(saved_slice(memory u)q nib len);unfold saved_slice;rewrite !Keep by(apply Away;lia);auto.
Qed.
End Qa6z.

Module Qa70.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z.
Definition Yb6w(mem:word64->word_lab 64)root:=
mem(root+n2w 8)%w=Word(n2w 1) ->exists nib len,saved_slice mem root nib len/\ 0<w2n len.
Inductive sliced_stack(mem:word64->word_lab 64) :word64 ->Prop:=
|sliced_empty:sliced_stack mem(n2w 0)
|sliced_push root prev:root<>n2w 0 ->mem root=Word prev ->Yb6w mem root ->
sliced_stack mem prev ->sliced_stack mem root.
End Qa70.

Module Qa71.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G.
Lemma Yb6x {F} (s t:state 64 F)root lo hi f fs guard:
Ya s YbJ root ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbJ(n2w 40))
(Op Add[panLang.Load One(increment YbJ(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
memory t root=memory s root.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtD _ _ _ _ Run)as(v&Val).
destruct(YAX _ _ _ _ Val)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Top)Val Run)as(_&_&Other).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_&_&High&_);rewrite Yq in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.

Lemma Yb6y {F} (s t:state 64 F)root lo hi slot fs:
slot<15 ->Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaCg,s)=(None,t) ->memory t root=memory s root.
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya4 _ _ _ _ Test)as(v&Store&Assigns).
assert(TU:Ya u YbJ root).
{ unfold u,Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybd u _ _(n2w 32)TU)as Addr;unfold increment,YbJ in Addr.
destruct(YbH u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_&W&Other).
pose proof(YaCh(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybj _ _ _ _ Store)as(L&G).
destruct(Ya4 _ _ _ _ Assigns)as(z&S&M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YN4 _ _ _ _ _ IV S)as ->.
destruct(YcX _ _ _ _ M)as(m& [= <-] & ->).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_&_&High&_);rewrite Yq in Eq by lia;lia.
Qed.

Lemma Yb6z {F} (s t:state 64 F)hp fp sp hi br root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w 15) ->
Ya s YxB br ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaCg,s)=(None,t) ->exists prev,memory s root=Word prev/\ Ya t YbJ prev.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya4 _ _ _ _ E)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(YaFf,start)=(None,t))in Test.
assert(Words:Ya start YbJ root/\ Ya start YxB br/\ Ya start Ygv(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].

pose proof Chain as Live;destruct Chain as(_&Low&Hi&Fields&prev&Link&Ch).
destruct(YaHm start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test)as(Prev&_).
exists prev;auto.
Qed.
End Qa71.

Module Qa72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G Qa1H Qa6x Qa6w Qa71 Qa70 Qa1J Qa6y.
Definition cursor_link {F} (s t:state 64 F)root slot:=
if slot<? 15 then Ya t YbJ root/\ memory t root=memory s root
else exists prev,memory s root=Word prev/\ Ya t YbJ prev.
Lemma Yb70 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->Ya s YxB br ->
Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFM,s)=(None,t) ->cursor_link s t root slot.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya4 _ _ _ _ E)as(u&Child&Tail);destruct(Ya4 _ _ _ _ Tail)as(v&Occ&Cursor).
destruct(YbH s u child_address(Var Local(strlit "result"))_ _(YaFN s br slot Br Idx)Rv Child)as(_&_&Other).
destruct(Ybj _ _ _ _ Child)as(L&G).
assert(High:Yu2 s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbJ root)by(unfold Ya;rewrite L;exact Top).
pose proof(Yb6x u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(YaFO u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv&Gv&Cv).
assert(Keep:forall key w,Ya s key w ->Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
assert(Base:memory v root=memory s root)by(rewrite Middle;apply High;exact(proj1(proj2 Chain))).
unfold cursor_link;destruct(N.ltb_spec slot 15)as[Small|Last].
- split;[exact(proj1(YaCi v t root(w2n sp)hi slot fs 0 Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor))|].
rewrite<-Base;exact(Yb6y v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor).
- assert(slot=15)by lia;subst slot.
destruct(Yb6z v t hp fp sp hi br root fs ltac:(eapply YQ;[exact Occ|eapply YQ;[exact Child|exact M]])
ltac:(unfold YaL;rewrite Gv,G;exact P)O(Keep _ _ Top) (Keep _ _ Idx) (Keep _ _ Br) (Keep _ _ Md)Room Cap Cv Cursor)as(prev&Link&Top').
exists prev;rewrite<-Base;auto.
Qed.
Lemma Yb71 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFR,s)=(None,t) ->cursor_link s t root slot.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdU _ _ _ _ _ _ E)as(b&u&Loaded&B& ->).
rewrite(YQj _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdU _ _ _ _ _ _ B)as(i&v&Read&Updates& ->).
assert(T:Ya start YbJ root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YQj start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbJ root/\ Ya entry(strlit "i") (n2w slot) /\
Ya entry YxB br/\ Ya entry(strlit "result")rv/\ Ya entry Ygv(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(T' &I&Br&R&Md).

pose proof(Yb70 entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates)as End.
unfold cursor_link in*;destruct(slot<? 15).
- destruct End as[Top' Same];split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Top']]|exact Same].
- destruct End as(prev&Link&Top');exists prev;split;[exact Link|apply YcJ;[discriminate|apply YcJ;[discriminate|exact Top']]].

Qed.

Theorem Yb72 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd Ylq,s)=(None,t) ->cursor_link s t root slot.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YaFv z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(Yb71 z u hp fp sp hi br root rv slot fs(YQ _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Ygv(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
assert(Base:memory z root=memory s root)by(apply Above;exact(proj1(proj2 Chain))).
unfold cursor_link in*;destruct(slot<? 15).
- destruct Resume as[Top' Same];split;[apply YcJ;[discriminate|exact Top']|change(memory u root=memory s root);rewrite Same;exact Base].
- destruct Resume as(prev&Link&Top');exists prev;split;[rewrite<-Base;exact Link|apply YcJ;[discriminate|exact Top']].
Qed.
End Qa72.

Module Qa73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G Qa1H Qa6x Qa6w Qa72 Qa70 Qa1J.
Theorem Yb73 {F} (s t:state 64 F)hp fp sp hi root rv fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
evaluate(snd Ylq,s)=(None,t) ->
exists prev,memory s root=Word prev/\ Ya t YbJ prev/\ Yu2 s t(w2n sp).
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YaG3 z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

destruct Chain as(_&Low&Hi&_&old&Link&Ch).
assert(Saved:memory z root=Word old)by(rewrite Above by exact Low;exact Link).
destruct(YaHj z u hp fp sp root old(YQ _ _ _ _ Update M)Pz O Tz Saved Low Run)as(Tu&H).
exists old;split;[exact Link|split;[apply YcJ;[discriminate|exact Tu]|]].
intros a At;change(memory u a=memory s a);rewrite H by exact At;apply Above,At.
Qed.
End Qa73.

Module Qa74.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73.






 
Inductive witness_prefix {F} (start:state 64 F) :state 64 F ->Prop:=
|prefix_start:witness_prefix start start
|prefix_iteration s t v:witness_prefix start s ->eval s(fst Ylq)=Some(ValWord v) ->
v<>n2w 0 ->clock s<>0 ->evaluate(snd Ylq,dec_clock s)=(None,t) ->witness_prefix start t.










Import Qa0Y.
End Qa74.

Module Qa75.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import QTv QdY Qdl Qa0W Qit QfG.
Import SourceSemantics.
Import alignment.
Import QzH QbL Qbc Qhq Qdt Qgs.
Import Parameters.
Import Qa13.
Definition YUM {F} (s t:state 64 F) (hp:word 64):=
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Theorem Yb74 {F} (s t:state 64 F)hp fp sp p n val:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Yh guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
YUM s t hp.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn_compact_to_nibbles body]in E.
apply after_mpt_guard in E;[|exact(proj1 M)].
Ltac heap_decl E name V:=let u:=fresh "decl_state" in let B:=fresh "B" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(name&u&V&B& ->);clear E;rename B into E.
heap_decl E byte0 Byte;heap_decl E first_nibble First;heap_decl E leaf Leaf.
destruct(Yw9 _ _ _ _ Leaf)as(flag& ->).
heap_decl E odd Odd;match type of E with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Words:Ya start(strlit "p")p/\ Ya start(strlit "n")n/\ Ya start(strlit "is_leaf")flag).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(Ps&Ns&Fl).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&base&allocated&z&Size&L&Run&Init& ->).
cbn[extra.OPT_MMAP eval]in Size;rewrite Ns in Size;injection Size as<-.
assert(C:code start=Yi)by exact(proj1 M);rewrite C in L.
destruct(YAw(n2w 2*n)%w b ls rt(dec_clock start)allocated hp fp sp base C Ptr O L Run)as(-> &Room&Pt&Ot&Mem).
heap_decl Init k0 K0;injection K0 as<-.
match type of Init with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "out")hp/\ Ya entry(strlit "k") (n2w 0) /\
Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\ Ya entry(strlit "is_leaf")flag).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Keys as(D&K&Pe&Ne&Fe).
destruct(Ydq _ _ _ _ _(YaGq _ _)Init)as(u&Write&Tail).
destruct(compact_first_byte _ _ entry u hp D K Write)as(k&Max&Ku&Loc&G&High).
assert(Kept:forall key w,key<>strlit "k" ->Ya entry key w ->Ya u key w)
by(intros key w Dif V;unfold Ya;rewrite Loc by exact Dif;exact V).
pose proof(Kept(strlit "p")p ltac:(discriminate)Pe)as Pu.
pose proof(Kept(strlit "n")n ltac:(discriminate)Ne)as Nu.
pose proof(Kept(strlit "out")hp ltac:(discriminate)D)as Du.
pose proof(Kept(strlit "is_leaf")flag ltac:(discriminate)Fe)as Fu.
destruct(Yql _ _ _ u _ _ Tail)as(vs&pc&ls2&sh&result0&done0&Args&Look&Convert&Ret).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as<-.
repeat rewrite(proj1 WORD_ADD_0)in Look.
assert(Mu:mapped u)by(eapply YQ;[exact Write|exact(YQ _ _ _ _ Run M)]).
rewrite(proj1 Mu)in Look.
pose proof(YaGI(ValWord(p+n2w 1)%w)n(ValWord(hp+n2w k)%w)pc ls2 sh(dec_clock u)done0 result0 Mu Look Convert)as(NZ&Fits&Width).
rewrite Width in Room.
assert(Sub:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);reflexivity).
assert(Plus:w2n(hp+n2w k)%w=w2n hp+k)by(apply Yq;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct(YaGr _ _ _ _ _ _(dec_clock u)done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia)Convert)as(Gt&Mt).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP set_locals locals]in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn[option.OPTION_BIND]in Ret;repeat rewrite(proj1 WORD_ADD_0)in Ret.
match type of Ret with context[if ?cond then _ else _]=>destruct cond end;[injection Ret as<- <-|discriminate].
intros a Before;change(memory done0 a=memory s a).
rewrite Mt by(left;rewrite Plus;lia).
change(memory u a=memory s a);rewrite High by(left;exact Before).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.

Corollary Yb75 {F} p n pc ls sh(s t:state 64 F)hp fp sp val:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
lookup_code Yi(strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->YUM s t hp.
Proof.
assert(D:FLOOKUP Yi(strlit "compact_to_nibbles")=
Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_compact_to_nibbles,Comb[One;One;One])))
by(vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply Yb74 in E;[exact E|exact M|exact P|exact O| |];
match goal with|- Ya _ ?key ?word=>change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord word))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa75.

Module Qa76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import Qgs Qae Q7v.
Import Parameters.
Import Qhq Qo9 Qa14 Qdt Qa16 Qim Qa6 Qa19 Qjr Qa15 Qa17 Qa75 Qak Qa13 QZ QaK QaG.
Lemma Yb76 {F} key(s t:state 64 F)hp fp sp out(property:state 64 F->word 64->Prop) :
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
(forall(z u:state 64 F)q,let entry:=set_var key(ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5b key,entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\ property u q/\ (forall a,Yxa q 88 a ->memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
YUM s t hp.
Proof.
intros C Ptr Ord Ready E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&v&z&u& [= <-] &L&Run&Tail& ->).
rewrite C in L;destruct(Ya9w _ _ _(dec_clock s)z v C L Run)as(sp0&fp0&q&S&Fp&Floor&Room& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite(proj2(proj2 Ptr))in S;injection S as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in Fp;rewrite(proj1(proj2 Ptr))in Fp;injection Fp as<-.
destruct Ord as(_&Hp&Fmin&Order&_);specialize(Room Order).
destruct(Ready z u q ltac:(pose proof(w2n_lt sp);lia)Tail)as(Val&Field&Other).
intros a Before;change(memory u a=memory s a);rewrite Other by(left;lia);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem Yb77 {F} (s t:state 64 F)hp fp sp path len flag p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(YaH3,s)=(Some(panSem.Return out),t) ->
YUM s t hp.
Proof.
intros M Ptr O Cn P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&vi0&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaFe _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag&vp&vn&total& ->).
assert(Fr:QrC.framed s(set_locals ls(dec_clock s))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXr _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&block&ls2&rt2&val&allocated&final&Values&Look&Call&Finish& ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YaH6 _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call)as Fresh end.
destruct(YaG0 _ _ _ _ _ _ _ Pz Oz Fresh)as(Pt&Ot).
destruct Fresh as(-> &Room&Ceil&G&Other).
match type of Finish with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "lf")hp/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Lf&Pe&Ne).
destruct(YcO _ _ _ _ _ _ Finish)as(a&W1&Next).
destruct(YcO _ _ _ _ _ _ Next)as(b&W2&Ret).
destruct(Ybj _ _ _ _ W1)as(L1&G1).
destruct(Ybj _ _ _ _ W2)as(L2&G2).
assert(La:Ya a(strlit "lf")hp)by(unfold Ya;rewrite L1;exact Lf).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite L1;exact Ne).
destruct(YbH _ _ _(Var Local(strlit "p"))_ _(Ybd entry _ _(n2w 8)Lf)Pe W1)as(_&_&First).
destruct(YbH _ _ _(Var Local(strlit "n"))_ _(Ybd a _ _(n2w 16)La)Na W2)as(_&_&Second).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP]in Ret;rewrite L2,L1,Lf in Ret.
cbn[option.OPTION_BIND]in Ret;match type of Ret with context[if ?cond then _ else _] =>destruct cond end;[injection Ret as<- <-|discriminate Ret].
intros a0 Before;change(memory b a0=memory s a0).
rewrite Second,First;try(intros ->;rewrite Yq in Before by(pose proof(w2n_lt(Yab hp(n2w 64)));lia);lia).
change(memory allocated a0=memory s a0);rewrite Other by(left;lia);apply(proj2(proj2 Low));destruct O as(_&Hp&Fp&_);lia.
Qed.
End Qa76.

Module Qa77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import Qgs Qae Q7v.
Import Parameters.
Import Qhq Qo9 Qa14 Qdt Qa16 Qim Qa6 Qa19 Qjr Qa1A Qa1B Qa15 Qa17 Qa6t Qa75 Qa76.
Lemma Yb78 {F} (s t:state 64 F)hp fp sp br arr p n out:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
w2n br+176<=w2n hp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
YUM s t hp.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5b(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\ memory u(q+n2w 8)%w=Word(n2w 2) /\ (forall a,Yxa q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q/\ Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Args as(Q&Br&Arr&Src&Len).
destruct(YaAc entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val&_&Fields&High).
split;[exact Val|split;[exact(proj1(proj2 Fields))|exact High]]. }
exact(Yb76(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 8)%w=Word(n2w 2))C Ptr O Ready E).
Qed.

Theorem Yb79 {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
YUM s t hp.
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Run&Frame& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGo input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaG0 input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
assert(Floor:w2n Yz<=w2n sp)by(change(w2n Yz)with scratchStart;destruct O as(_&_&Low&Order&_);lia).
destruct Fresh as(-> &Room&Limit&_&Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fields:Ya entry(strlit "br")hp/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Fields as(B&Arr&Src&Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
pose proof(Yb78 entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame)as Keep.
intros a Before;change(memory u a=memory s a);rewrite Keep by lia;apply Other;left;lia.
Qed.

Lemma Yb7A {F} (s t:state 64 F)hp fp sp arr p n np nl flag out:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(YaH4,s)=(Some(panSem.Return out),t) ->YUM s t hp.
Proof.
intros C Ptr O A P Narg Cn E.
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5b(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\ True/\ (forall a,Yxa q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:YaAa entry u q out ExtensionFrame).
{ apply(YaAd entry u q arr p n np nl flag out);try assumption;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct R as(Val&_&_&High);auto. }
exact(Yb76 _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E).
Qed.
End Qa77.

Module Qa78.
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

Import Qa15 Qa17 Qa75 Qa76 Qa77 Qhq.
Theorem Yb7B {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry/\ YaL entry hp' fp sp/\ YbI hp' fp sp/\ w2n hp<=w2n hp' /\
YUM s entry hp/\ Ya entry(strlit "arr")arr/\
Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\
FLOOKUP(locals entry) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final/\ memory t=memory final/\ evaluate(YaGx,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&pi0&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
pose proof(YaFe _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag&key&size&total& ->).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXr _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&block&ls2&rt2&cn0&done0&final&Values&Look&Call&Finish& ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(Yb75 _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as Old;destruct(compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as(len&flag& -> &Fit&Room&Pt&Ot&High2)end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(Yab hp(n2w 2*size)%w),hp,len,flag.
split;[exact(YQ _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change(memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as(_&H&Fp&_);lia.
- repeat split;try reflexivity;try exact Finish;
unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption||reflexivity.
Qed.

Theorem Yb7C {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->YUM s t hp.
Proof.
intros M P O A N Size E.
destruct(Yb7B s t hp fp sp arr p n out M P O A N Size E)
as(u&final&next&path&len&flag&Mu&Pu&Ou&Rise&Old&Au&Src&Sz&Cn&G&Mem&Finish).
assert(After:YUM u final next ->YUM s t hp)
by(intros End a Fit;rewrite Mem,End by lia;apply Old,Fit).
destruct(YaH5 u final out Finish)as[Leaf|Ext];apply After.
- exact(Yb77 u final next fp sp path len flag p n out Mu Pu Ou Cn Src Sz Leaf).
- exact(Yb7A u final next fp sp arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Au Src Sz Cn Ext).
Qed.
Theorem Yb7D {F} (s t:state 64 F)hp fp sp p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->YUM s t hp.
Proof.
intros M Ptr O P Narg E.
destruct(YaGw s t hp fp sp out M Ptr O E)as(count&entry&final&Frame&Me&Arr&Local&G&Mem&Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> &Pair)|(-> &Branch)];destruct Frame as(Room&Alloc&Ord&Low&High).
- change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
pose proof(Yb7C entry final(Yab hp(n2w 32))fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair)as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
- change(w2n hp+272<=w2n(Yab hp(n2w 272)))in Room.
pose proof(Yb79 entry final(Yab hp(n2w 272))fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch)as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
Qed.
End Qa78.

Module Qa79.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa6u Qa1C Qa75 Qa78.
Theorem Yb7E {F} (s t:state 64 F)hp fp sp p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
YUM s t hp.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG6 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHW _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
destruct(YaHZ _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- intros a Fit;apply(proj2(proj2 Low));destruct O as(_&Hp&Fp&_);lia.
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(Yb7D body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List)as Keep.
intros a Fit;change(memory v a=memory s a);rewrite Keep by exact Fit;apply(proj2(proj2 Low));destruct O as(_&Hp&Fp&_);lia.
Qed.

Corollary Yb7F {F} args pc ls rt(s t:state 64 F)hp fp sp out:
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
YUM s t hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(Yb7E _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qa1D Qa6z QfR Qa0X Qa1J QaD Qa0Z.
Theorem Yb7G {F} (s t:state 64 F)hp fp sp root fs:
Yzl s hp fp sp root fs 1 ->evaluate(snd Ylq,s)=(None,t) ->YUM s t hp.
Proof.
intros(M&Ptr&O&Top&Mode&Chain&Owners&_)E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
pose proof(Yb7F _ _ _ _(dec_clock s)z hp fp sp val L M Ptr O Run)as Keep.
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
destruct Post as[(V&_)|[(child&V&_)|(f& (q&V&NZ&Floor&Room&Pt&Ot&Fields&Ch) &Own)]];rewrite V in D.
- rewrite(YaHf entry u(n2w 0)D Tail);exact Keep.
- rewrite(YaHf entry u child D Tail);exact Keep.
- pose proof(YaHg entry u q D Tail)as Install.
destruct(Yb6u entry u(ValWord(n2w 1))q root D T Install)as(_&Other).
intros a Fit;change(memory u a=memory s a);rewrite Other;[apply Keep,Fit|intros ->;destruct O as(_&Hp&Fp&_);lia].
Qed.
End Qa79.

Module Qa7A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Qo9.
Import Parameters.
Import Qa75 Qa11.
Definition Yb7H(v:panSem.v 64) (hp:word 64) :=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->ptr=n2w 0 \/ptr=hp.
Theorem Yb7I {F} (s t:state 64 F)hp fp sp out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
YUM s t hp/\ Yb7H out hp.
Proof.
intros M Ptr O E;assert(Fp:w2n hp<=w2n fp)by(destruct O as(_&A&B&_);lia);unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&y&_&B& ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaG6 _ _ _ _ start y out(proj1 M)B)as(args&pc&ls&rt&v&z&_&L&Run&Rest).
set(input:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YXr _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaFe _ _ _ _ input z v L(proj1 M)Run)as(tag&hash&len&total& ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y3N in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y51 _ _ _ _ _ _ _ Inline)as(w&x&sz&h& [= <-] &_&_& [= <-] & -> & ->).
destruct Post as(_&_&_&Low&_);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;discriminate]. }
apply Y3N in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y51 _ _ _ _ _ _ _ Empty)as(w&x&sz&h& [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as(_&_&_&Low&_);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;injection H as<-;auto]. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs&b&locals0&sh&val0&looked&a&_&DBL&DBR&Cont& ->).
rewrite C in DBL;pose proof(YaFl _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in*end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y3N in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y51 _ _ _ _ _ _ _ Hit)as(w&x&sz&h& [= <-] &_&_&H& -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as<-.
destruct PostDB as(_&_&_&Low&_);split;[intros addr Fit;apply(proj2(proj2 Low));lia|intros ptr Eq;discriminate]. }
destruct(Ya8 _ _ _ _ _ _ _ _ Miss)as(argsH&pcH&lsH&rtH&node&alloc&final&Hargs&LH&Alloc&Ret& ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as<-.
destruct PostDB as(Map&_&P&Low&High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YaG7 hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
destruct(YaG0 _ _ _ _ _ _ _ P O Fresh)as[NewP NewO].
destruct Fresh as(-> &Room&Limit&_&Outside).
destruct(Y51 _ _ _ _ _ _ _ Ret)as(w&x&sz&h& [= <-] &X& [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as<-.
split;[|intros ptr Eq;injection Eq as<-;auto].
intros addr Fit;change(memory alloc addr=memory s addr);rewrite Outside by(left;lia);apply(proj2(proj2 Low));lia.
Qed.

Import Qa18 Qa1J Qa0n.
Theorem Yb7J {F} (s t:state 64 F)hp fp sp root f fs:
Yzl s hp fp sp root(f::fs)2 ->evaluate(snd Ylq,s)=(None,t) ->
YUM s t hp/\ (Ya t Ygv(n2w 0) ->exists child,
Ya t(strlit "result")child/\ (child=n2w 0 \/child=hp)).
Proof.
intros(M&Ptr&O&T&Mode&Chain&_&_)E.
rewrite(YaH9 s Mode)in E.
destruct(YdU _ _ _ _ _ _ E)as(arr&u&Read&Body& ->).
set(start:=set_var(strlit "arr")arr s)in Body.
destruct(Yhk _ _ _ _ _ _ _ Body)as(args&pc&ls&rt&v&done0&z&_&L&Run&Tail& ->).
assert(D:FLOOKUP Yi(strlit "_resolve_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "_resolve_step")args=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set(input:=entry)in*end.
destruct(Yb7I input done0 hp fp sp v M Ptr O Run)as(Low&Fresh).
destruct(YaGA input done0 hp fp sp v M Ptr O Run)as(hp' &Mono&O' &P&High&Output).
set(after:=set_var(strlit "r")v(set_locals(locals start)done0))in Tail.
change(evaluate(YaCd,after)=(None,z))in Tail.
assert(Top:Ya after YbJ root).
{ unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert(Saved:FLOOKUP(locals after) (strlit "r")=Some v).
{ unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }

assert(Post:YUM s z hp).
{ intros a Fit;rewrite(YaHC after z root v hp' Top Saved Output Tail a);[apply Low,Fit|].
intros ->;destruct Chain as(_&Lo&Upper&_);destruct O as(_&H&Lw&Order&_).
rewrite Yq in Fit by(assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate);lia);lia. }
split;[exact Post|];intros Returned;destruct Output as[(child&V&Bound)|(data&size&hash&V)];rewrite V in Saved.
- destruct(YaCf false after z root child(n2w 0) (n2w 0) (w2n sp)scratchEnd f fs 0
Top Saved ltac:(vm_compute;discriminate)ltac:(eapply(YH9 _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];exact(High a B)|exact Chain])Tail)
as(_&_&Res&_);exists child;split;[apply YcJ;[discriminate|apply YcJ;[discriminate|exact Res]]|exact(Fresh child V)].
- destruct(YaHA after z root data size hash(w2n sp)scratchEnd f fs Top Saved ltac:(vm_compute;discriminate)
ltac:(eapply(YH9 _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];exact(High a B)|exact Chain])Tail)as(_&Md&_).
assert(Bad:Ya(YcQ s(YcQ start z(strlit "r")) (strlit "arr"))Ygv(n2w 1))by(apply YcJ;[discriminate|apply YcJ;[discriminate|exact Md]]).
unfold Ya in Returned;rewrite Bad in Returned;discriminate.
Qed.
End Qa7A.

Module Qa7B.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Open Scope N_scope.
Import Qa6 Qo9 Q7v Qa16 Qa17 Qa1A Qav Qim Qae Qa14 QT Qa6t QaZ Qaw QaK Qak.
Import Ast.
Definition Yb7K nib len child:YaAT:=
[(0,n2w 2);(8,n2w 0);(16,n2w 0);(24,n2w 0);(32,nib);(40,len);(48,child)].
Lemma Yb7L {F} (s:state 64 F)q nib len child:
Ya s(strlit "nd")q ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->
Ya s(strlit "child")child ->
store_trace s q(ValWord q) (Yb7K nib len child) (YaAO guestFn_node_new_ext).
Proof.
unfold Ya;intros Nd Nib Len Child;cbv[YaAO Yh guestFn_node_new_ext body Yb7K store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Local Opaque evaluate Yi.
Theorem Yb7M {F} (s t:state 64 F)nib len child out:
code s=Yi ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q/\ memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 32)%w=panSem.Word nib/\
memory t(q+n2w 40)%w=panSem.Word len/\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&ptr&u&v& [= <-] &L&Init&Fields& ->).
unfold lookup_code in L;rewrite Code,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st)in Init end.
destruct(YdT callee u(n2w 56)ptr Code ltac:(unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity)Init)as(q&_&_&_& -> &_).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u))in Fields.
assert(T:store_trace entry q(ValWord q) (Yb7K nib len child) (YaAO guestFn_node_new_ext)).
{ apply Yb7L;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct(YaAU _ _ _ _ _ _ _ _ eq_refl T Fields)as(Val&_&Mem).
exists q;split;[exact Val|];cbn[YcQ set_locals memory].
assert(Fit:List.Forall(fun x:N*word 64=>fst x<dimword 64) (Yb7K nib len child))by repeat constructor.
repeat split.
all:rewrite(Mem _),YTz;[reflexivity|reflexivity|exact Fit].
Qed.
End Qa7B.

Module Qa7C.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Open Scope N_scope.
Import Qa6 Qo9 Q7v Qa16 Qa17 Qa1A Qav Qim Qae Qa14 QT Qa6t QaZ Qaw QaK Qak.
Import Ast.
Import Qa7B QfR Qa0w Qjr Q4Z Qa0v Qa0X QZ QaK Qa0 Qag QcD Qiw Qa0G.
Import alist.
Import list.
Local Opaque Yi evaluate.
Import QQ QaG QbL Qa75 Qa6y Qa10 Qa1E.
Lemma Yb7N {F} key(s t:state 64 F)q rec:
Ya s key q ->Ya s YbJ rec ->evaluate(YaFJ key,s)=(None,t) ->
forall a,a<>(q+n2w 8)%w ->a<>(q+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Q R E;destruct(Ya4 _ _ _ _ E)as(u&A&Tail);destruct(Ya4 _ _ _ _ Tail)as(v&B&Pop).
destruct(YaFK key 8 48 s u q rec Q R A)as(Lu&_&_&M1).
assert(Qu:Ya u key q)by(unfold Ya;rewrite Lu;exact Q).
assert(Ru:Ya u YbJ rec)by(unfold Ya;rewrite Lu;exact R).
destruct(YaFK key 16 56 u v q rec Qu Ru B)as(_&_&_&M2).
destruct(Ya4 _ _ _ _ Pop)as(z&First&Last).
assert(Keep:memory t=memory v).
{ unfold Ya74 in First;rewrite evaluate_eqn in First,Last;cbn[evaluate_body]in First,Last.
destruct(eval _ _)in First;[|discriminate];destruct(is_valid_value _ _ _ _)in First;[injection First as<-|discriminate].
destruct(eval _ _)in Last;[|discriminate];destruct(is_valid_value _ _ _ _)in Last;[injection Last as<-|discriminate];reflexivity. }
intros a D8 D16;rewrite Keep,M2,M1 by assumption;reflexivity.
Qed.
Lemma Yb7O {F} (s t:state 64 F)rv:
Ya s(strlit "result")rv ->
evaluate(YaFs,s)=(None,t) ->
forall a,a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros R E;cbv[YaFs YaFr Ylq snd Yh guestFn__decode_witness_node_body body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]eqn:G end;try discriminate E.
destruct(negb _).
- cbn[eval extra.OPT_MMAP]in G;destruct(FLOOKUP(locals s) (strlit "hash"))as[[[h]| | ]|]eqn:H;try discriminate G.
destruct(YbH s t(increment(strlit "result") (n2w 24)) (Var Local(strlit "hash"))_ h(Ybd s _ rv(n2w 24)R)H E)as(_&_&Other).
exact Other.
- rewrite evaluate_eqn in E;injection E as<-;intros;reflexivity.
Qed.

Lemma Yb7P {F} (s t:state 64 F)hp fp sp root:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->
evaluate(YaG1,s)=(None,t) ->
YUM s t hp.
Proof.
intros M Ptr O Top E.
destruct(Ya4 _ _ _ _ E)as(u&Guard&Rest).
pose proof(YMt _ _ s u(proj1 M)Guard)as ->.
destruct(YdU _ _ _ _ _ _ Rest)as(ck&z&Read&B& ->).
set(start:=set_var(strlit "ck")ck s)in B.
destruct(Ya4 _ _ _ _ B)as(v&Guard2&Build).
pose proof(YMt _ _ start v(proj1 M)Guard2)as ->.
destruct(Yhk _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Run&Tail& ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "node_new_ext")args=Some(pc,(ls,rt)))in L;rewrite C in L.
pose proof(YaFz _ _ _ _(dec_clock start)alloc hp fp sp value L C Ptr O Run)as Fresh.
destruct(YaG0 _ _ _ _ _ _ _ Ptr O Fresh)as(NewPtr&NewOrder).

destruct Fresh as(-> &Room&Ceiling&_&Outside).
set(entry:=set_var(strlit "ex") (ValWord hp) (set_locals(locals start)alloc))in Tail.
assert(Keys:Ya entry(strlit "ex")hp/\ Ya entry YbJ root).
{ unfold Ya,entry,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
intros a Before;change(memory y a=memory s a).
rewrite(Yb7N(strlit "ex")entry y hp root(proj1 Keys)(proj2 Keys)Tail a);
try(intros ->;rewrite Yq in Before by(pose proof(w2n_lt(Yab hp(n2w 56)));lia);lia).
change(memory alloc a=memory s a);apply Outside;left;lia.
Qed.


Import Q8i Qa10.
Theorem Yb7Q {F} (s t:state 64 F)hp fp sp hi root rv fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
evaluate(snd Ylq,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YaG3 z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(Yb7P z u hp fp sp root(YQ _ _ _ _ Update M)Pz O Tz Run)as Kept.
pose proof(Yb7O start z rv(Local(strlit "result")rv ltac:(discriminate)R)Update)as Hash.
intros a Fit Away;change(memory u a=memory s a);rewrite Kept by exact Fit;apply Hash,Away.
Qed.
End Qa7C.

Module Qa7D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qa7C Qa75.
Lemma Yb7R {F} p(shape:value_prefix p) :forall(s t:state 64 F)node ptr len tag total,
w2n node+176<=dimword 64 ->YaFY s node ptr len tag total ->
evaluate(p,s)=(None,t) ->forall a,Yxa node 176 a ->memory t a=memory s a.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as<-;intros;reflexivity.
- destruct(YcX _ _ _ _ E)as(v&_& ->);intros;reflexivity.
- destruct bind as(B&V).
assert(W:exists w,eval s(RField field(Var Local YaFT))=Some(ValWord w)).
{ destruct H0 as[->| ->];cbn[eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as[w W];destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ B)W E)as(_&_&Same).
intros x[Lo|Hi];apply Same;intros ->;rewrite Yq in*by lia;lia.
- destruct(Ya4 _ _ _ _ E)as(u&A&B).
pose proof(value_prefix_sound a shape1 s u node ptr len tag total fit bind A)as First.
intros x Outside;rewrite(IHshape2 u t node ptr len tag total fit(YaFZ _ _ _ _ _ _ _ First bind)B x Outside).
exact(IHshape1 s u node ptr len tag total fit bind A x Outside).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E.
destruct(negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Lemma Yb7S {F} (s t:state 64 F)br root prev lo ptr len tag total:
code s=Yi ->Ya s YbJ root ->memory s root=Word prev ->lo<=w2n root ->
YaFY s br ptr len tag total ->w2n br+176<=lo ->
evaluate(YaFc,s)=(None,t) ->forall a,Yxa br 176 a ->memory t a=memory s a.
Proof.
intros Code Top Link Low Bind Room E.
destruct(QaD.YdU _ _ _ _ _ _ E)as(occ&z&Read&Body& ->).
set(start:=set_var YaFU occ s)in*.
destruct(Ya4 _ _ _ _ Body)as(u&Update&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Guard&Save).
assert(Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(B':YaFY start br ptr len tag total)by(apply(YaFZ s start);assumption).
pose proof(value_prefix_sound YaFa YaFb start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia)B' Update)as Effect.
pose proof(YaFX s start u br Tmp Effect)as[L G Other].
assert(CodeU:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof(YMt _ _ u v CodeU Guard)as ->.

assert(T:Ya u YbJ root)by(unfold Ya;rewrite L by discriminate;exact Top).
assert(Br:Ya u YxB br)by(unfold Ya;rewrite L by discriminate;exact(proj1 Bind)).
pose proof(Yb7R _ YaFb start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia)B' Update)as Keep.
intros a Out;change(memory z a=memory s a).
rewrite(Yb7N YxB u z br root Br T Save a);[apply Keep,Out| |].
all:intros ->;destruct Out as[Lo|Hi];rewrite Yq in*by(pose proof(w2n_lt root);lia);lia.
Qed.

Lemma Yb7T {F} (s t:state 64 F)hp fp sp hi br root prev fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YxB br ->Ya s YbJ root ->memory s root=Word prev ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaFf,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->Yxa br 176 a ->memory t a=memory s a.
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct(YdU _ _ _ _ _ _ E)as(arr&u&Read&B& ->).
set(start:=set_var(strlit "arr2")arr s)in*.
destruct(Yhk _ _ _ _ _ _ _ B)as(args&pc&ls&rt&value&z&y&A&L&Run&Rest& ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "rlp_item")args=Some(pc,(ls,rt)))in L;rewrite C in L.
set(entry:=set_locals ls(dec_clock start))in*.
destruct(YaFe _ _ _ _ entry z _ L C Run)as(tag&ptr&len&total& ->).
destruct(YaFF _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run)as((Ptrs&Heap&High) &Frames).
set(after:=set_var YaFT(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals start)z))in*.
assert(Local:forall key w,key<>YaFT ->key<>strlit "arr2" ->Ya s key w ->Ya after key w).
{ intros key w D D' H;unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Bind:YaFY after br ptr len(ValWord tag) (ValWord total)).
{ split;[exact(Local YxB br ltac:(discriminate)ltac:(discriminate)Br)|unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert(Cz:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
change(evaluate(YaFc,after)=(None,y))in Rest.

assert(Low:w2n sp<=w2n root)by exact(proj1(proj2 Chain)).
assert(LinkZ:memory after root=Word prev)by(change(memory z root=Word prev);rewrite High by exact Low;exact Link).
pose proof(Yb7S after y br root prev(w2n sp)ptr len _ _ Cz(Local YbJ root ltac:(discriminate)ltac:(discriminate)T)LinkZ Low Bind Room Rest)as Keep.
intros a Fit Out;change(memory y a=memory s a);rewrite Keep by exact Out;apply(proj2(proj2 Heap));destruct O as(_&H&Fp&_);lia.
Qed.
End Qa7D.

Module Qa7E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G Qa7D Qa75.
Lemma Yb7U {F} (s t:state 64 F)root lo hi f fs guard:
Ya s YbJ root ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbJ(n2w 40))
(Op Add[panLang.Load One(increment YbJ(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtD _ _ _ _ Run)as(v&Val).
destruct(YAX _ _ _ _ Val)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Top)Val Run)as(_&_&Other).
intros a Above;apply Other;intros ->;destruct Chain as(_&Low&High&_);rewrite Yq in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as<-;intros a Above;reflexivity.
Qed.

Lemma Yb7V {F} (s t:state 64 F)root lo hi slot fs:
slot<15 ->Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaCg,s)=(None,t) ->forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya4 _ _ _ _ Test)as(v&Store&Assigns).
assert(TU:Ya u YbJ root).
{ unfold u,Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybd u _ _(n2w 32)TU)as Addr;unfold increment,YbJ in Addr.
destruct(YbH u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_&W&Other).
pose proof(YaCh(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybj _ _ _ _ Store)as(L&G).
destruct(Ya4 _ _ _ _ Assigns)as(z&S&M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YN4 _ _ _ _ _ IV S)as ->.
destruct(YcX _ _ _ _ M)as(m& [= <-] & ->).
intros a Above;change(memory v a=memory s a);apply Other;intros ->;destruct Chain as(_&Low&High&_);rewrite Yq in Above by lia;lia.
Qed.

Lemma Yb7W {F} (s t:state 64 F)hp fp sp hi br root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w 15) ->
Ya s YxB br ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YaCg,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->Yxa br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya4 _ _ _ _ E)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(YaFf,start)=(None,t))in Test.
assert(Words:Ya start YbJ root/\ Ya start YxB br/\ Ya start Ygv(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].

pose proof Chain as Live;destruct Chain as(_&Low&Hi&Fields&prev&Link&Ch).
exact(Yb7T start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test).
Qed.
End Qa7E.

Module Qa7F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G Qa1H Qa6x Qa6w Qa7E Qa7C.
Lemma Yb7X {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->Ya s YxB br ->
Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFM,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->Yxa br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya4 _ _ _ _ E)as(u&Child&Tail);destruct(Ya4 _ _ _ _ Tail)as(v&Occ&Cursor).
destruct(YbH s u child_address(Var Local(strlit "result"))_ _(YaFN s br slot Br Idx)Rv Child)as(_&_&Other).
destruct(Ybj _ _ _ _ Child)as(L&G).
assert(High:Yu2 s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbJ root)by(unfold Ya;rewrite L;exact Top).
pose proof(Yb7U u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(YaFO u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv&Gv&Cv).
assert(Keep:forall key w,Ya s key w ->Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&Fp&SP&_);lia).
assert(End:forall a,w2n a+8<=w2n hp ->Yxa br 176 a ->memory t a=memory v a).
{ destruct(N.ltb_spec slot 15)as[Small|Last].
- intros a Fit _;apply(Yb7V v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor);lia.
- assert(slot=15)by lia;subst slot;apply(Yb7W v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+eapply YQ;[exact Occ|eapply YQ;[exact Child|exact M]].
+unfold YaL;rewrite Gv,G;exact P. }
intros a Fit Out;rewrite End by assumption;rewrite Middle by lia;apply Other;intros ->;destruct Out as[Lo|Hi];rewrite Yq in*by(pose proof(w2n_lt sp);lia);lia.
Qed.
Lemma Yb7Y {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFR,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->Yxa br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdU _ _ _ _ _ _ E)as(b&u&Loaded&B& ->).
rewrite(YQj _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdU _ _ _ _ _ _ B)as(i&v&Read&Updates& ->).
assert(T:Ya start YbJ root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YQj start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbJ root/\ Ya entry(strlit "i") (n2w slot) /\
Ya entry YxB br/\ Ya entry(strlit "result")rv/\ Ya entry Ygv(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(T' &I&Br&R&Md).

exact(Yb7X entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem Yb7Z {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd Ylq,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->Yxa br 176 a ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YaFv z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(Yb7Y z u hp fp sp hi br root rv slot fs(YQ _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Ygv(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
intros a Fit Away Out;change(memory u a=memory s a);rewrite Resume by assumption;exact(Yb7O start z rv(Local(strlit "result")rv ltac:(discriminate)R)Update a Away).
Qed.
End Qa7F.

Module Qa7G.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa10.
Definition Yb7a {F} (s:state 64 F)a:=
Ya s Ygv(n2w 0) /\ exists root child,Ya s YbJ root/\ root<>n2w 0/\
Ya s(strlit "result")child/\ (a=(child+n2w 24)%w \/
(exists br,memory s(root+n2w 8)%w=Word(n2w 2) /\ memory s(root+n2w 16)%w=Word br/\
w2n br<=w2n a<w2n br+176)).
Definition heap_mark {F} (s:state 64 F)hp:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Lemma Yb7b {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->evaluate(snd Ylq,s)=(None,t) ->
(exists next,heap_mark t next/\ w2n hp<=w2n next) /\
forall a,w2n a+8<=w2n hp -> ~Yb7a s a ->memory t a=memory s a.
Proof.
intros C Run;pose proof C as(M&P&O&Top&Md&Ch&Own&Mode).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&A&B&D&_);lia).
destruct Mode as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHE s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next&m&Rise&Pt&_).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(proj1(Yb7J s t hp fp sp root f fs C Run)),Fit].
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w&_& ->);split;[exists hp;split;[exact(proj1 P)|lia]|intros;reflexivity].
+assert(NZ:=proj1 Ch).
assert(Away:forall a,~Yb7a s a ->a<>(child+n2w 24)%w).
{ intros a Clean Eq;apply Clean;split;[exact Md|exists root,child;auto]. }
destruct f as[|slot].
*destruct(YaG4 s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia)Cap Ch Run)
as(prev&_&_&_&Pt&_&Size&_).
split;[eexists;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
exact(Yb7Q s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia)Cap Ch Run a Fit(Away a Clean)).
*destruct(proj1 Own)as(br&Field&Limit).
destruct(YaFw s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)
as(next&frames&m&_&_&Pt&_).
split;[exists hp;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
apply(Yb7Z s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run a Fit(Away a Clean)).
destruct(N.lt_ge_cases(w2n a)(w2n br))as[L|L];[left;exact L|right].
destruct(N.le_gt_cases(w2n br+176)(w2n a))as[G|G];[exact G|exfalso;apply Clean].
split;[exact Md|exists root,child;repeat split;try assumption;right;exists br].
destruct Ch as(_&_&_& (_&K&_) &_);repeat split;assumption||lia.
- destruct(YaHh s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&frames&m&Rise&Pt&_).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(Yb7G s t hp fp sp root fs C Run),Fit].
Qed.
End Qa7G.

Module Qa7H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import Qgs Qae Q7v.
Import Parameters.
Import Qhq Qo9 Qa14 Qdt Qa16 Qim Qa6 Qa19 Qjr Qa1A Qa1B Qa15 Qa17.
Definition Yb7c {F} (t:state 64 F)out(floor:word 64) :=
(forall child,out=panSem.RStruct[ValWord(n2w 0);ValWord child] ->child=n2w 0 \/w2n floor<=w2n child) /\
(forall q,out=Yv0 q ->memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br/\ w2n floor<=w2n br).
Lemma Yb7d {F} (s t:state 64 F)out lo hi:
memory t=memory s ->w2n lo<=w2n hi ->Yb7c s out hi ->Yb7c t out lo.
Proof.
intros Mem Le[Child Br];split.
- intros ptr V;destruct(Child ptr V);auto;right;lia.
- intros q V Tag;rewrite Mem in Tag;destruct(Br q V Tag)as(b&P&H);exists b;rewrite Mem;split;[exact P|lia].
Qed.
Lemma Yb7e {F} (s t:state 64 F)hp fp sp br arr p n out:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
w2n br+176<=w2n hp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
Yb7c t out br.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5b(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yv0 q/\ memory u(q+n2w 16)%w=Word br/\ (forall a,Yxa q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q/\ Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Args as(Q&Br&Arr&Src&Len).
destruct(YaAc entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val&_&_&High).
split;[exact Val|split;[exact(YaFQ entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct(YaHL(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 16)%w=Word br)C Ptr O Ready E)as(q&u&Val&Mem&Node&High).
split;[intros child V;rewrite Val in V;discriminate|intros r V Kind;rewrite Val in V;injection V as<-;exists br;rewrite Mem;split;[exact Node|lia]].
Qed.

Theorem Yb7f {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
Yb7c t out hp.
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Run&Frame& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGo input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaG0 input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
assert(Floor:w2n Yz<=w2n sp)by(change(w2n Yz)with scratchStart;destruct O as(_&_&Low&Order&_);lia).
destruct Fresh as(-> &Room&Limit&_&Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fields:Ya entry(strlit "br")hp/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Fields as(B&Arr&Src&Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact(Yb7e entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame).
Qed.


Theorem Yb7g {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->Yb7c t out hp.
Proof.
intros M P O Arr Src Narg Run.
destruct(YaGy s t hp fp sp arr p n out M P O Arr Src Narg Run)
as(u&final&next&path&len&flag&Mu&Pu&Ou&Rise&High&Au&Nu&Size&Cn&G&Mem&Finish).
apply(Yb7d final t out hp next Mem Rise).
destruct(YaH5 u final out Finish)as[Leaf|Ext].
- destruct(YaH7 u final next fp sp path len flag p n out Mu Pu Ou Cn Nu Size Leaf)as(Val&_).
split;[intros c Eq;rewrite Val in Eq;injection Eq as<-;right;lia|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(YaHR u final next fp sp(n2w 0) []arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou eq_refl I Au Nu Size Cn Ext)
as((q&Val&_&_&_&_&_&Fields&_) &_).
split;[intros c Eq;rewrite Val in Eq;discriminate|intros r Eq Tag;rewrite Val in Eq;injection Eq as<-].
change(memory final(q+n2w 8)%w=Word(n2w 1))in Fields;rewrite Fields in Tag;discriminate.
Qed.
Theorem Yb7h {F} (s t:state 64 F)hp fp sp p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->Yb7c t out hp.
Proof.
intros M P O Src Narg Run.
destruct(YaGw s t hp fp sp out M P O Run)as(count&entry&final&Frame&Me&Arr&Local&G&Mem&Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact Src).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> &Pair)|(-> &Branch)];destruct Frame as(Size&Alloc&Ord&_).
- change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Size.
apply(Yb7d final t out hp(Yab hp(n2w 32))Mem ltac:(lia));exact(Yb7g entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair).
- change(w2n hp+272<=w2n(Yab hp(n2w 272)))in Size.
apply(Yb7d final t out hp(Yab hp(n2w 272))Mem ltac:(lia));exact(Yb7f entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch).
Qed.
End Qa7H.

Module Qa7I.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa7H Qa1C.
Theorem Yb7i {F} (s t:state 64 F)hp fp sp p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
Yb7c t out hp.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG6 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHW _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
destruct(YaHZ _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- split;[intros c Eq;rewrite Val in Eq;injection Eq as<-;auto|intros q Eq;rewrite Val in Eq;discriminate].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(Yb7h body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List).
Qed.

Corollary Yb7j {F} args pc ls rt(s t:state 64 F)hp fp sp out:
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
Yb7c t out hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(Yb7i _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qa1D Qa6z QfR Qa0X Qa1J QaD Qa0Z QbL.
Theorem Yb7k {F} (s t:state 64 F)hp fp sp root fs:
Yzl s hp fp sp root fs 1 ->evaluate(snd Ylq,s)=(None,t) ->
(Ya t Ygv(n2w 0) /\ Ya t YbJ root/\
exists child,Ya t(strlit "result")child/\ (child=n2w 0 \/w2n hp<=w2n child)) \/
(exists q,Ya t YbJ q/\ Ya t Ygv(n2w 2) /\ memory t q=Word root/\
w2n q+88<=w2n sp/\ (memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br/\ w2n hp<=w2n br)).
Proof.
intros(M&Ptr&O&Top&Mode&Chain&Owners&_)E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
destruct(Yb7j _ _ _ _(dec_clock s)z hp fp sp val L M Ptr O Run)as[ChildOrigin BranchOrigin].
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).

assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
Ya(YcQ s u(strlit "d"))Ygv(n2w 0) /\ Ya(YcQ s u(strlit "d"))YbJ root/\
exists c,Ya(YcQ s u(strlit "d"))(strlit "result")c/\ (c=n2w 0 \/w2n hp<=w2n c)).
{ intros child V;rewrite V in D;rewrite(YaHf entry u child D Tail).
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply YcJ;[discriminate|unfold Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
exists child;split;[apply YcJ;[discriminate|unfold Ya,Ygv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact(ChildOrigin child V)]. }
destruct Post as[(V&_)|[(child&V&_)|(f& (q&V&NZ&Floor&Room&Pt&Ot&Fields&Ch) &Own)]].
- left;exact(Child _ V).
- left;exact(Child _ V).
- rewrite V in D;pose proof(YaHg entry u q D Tail)as Install.
destruct(Yb6u entry u(ValWord(n2w 1))q root D T Install)as(Stored&Keep).
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(_&Top' &Mode' &_).
right;exists q;split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Stored|split;[exact Room|]]]].
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q)by(intros i B Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt sp);lia);lia).
intros K;change(memory u(q+n2w 8)%w=Word(n2w 2))in K;rewrite Keep in K by(apply Away;lia).
destruct(BranchOrigin q V K)as(br&Loc&Lo);exists br;split;[change(memory u(q+n2w 16)%w=Word br);rewrite Keep by(apply Away;lia);exact Loc|exact Lo].
Qed.
End Qa7I.

Module Qa7J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0 QaK QaG Qjr Qa0x QbL Qa6.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa0w Qa10 Qa19 Q7v Qa0v.

Import Qa1E Qak Qe5 Qa1F Qa0o Qa0z Qa1G.
Lemma Yb7l {F} (s t:state 64 F)root lo hi f fs guard:
Ya s YbJ root ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbJ(n2w 40))
(Op Add[panLang.Load One(increment YbJ(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtD _ _ _ _ Run)as(v&Val).
destruct(YAX _ _ _ _ Val)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Top)Val Run)as(_&_&Other).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_&_&High&_);rewrite !Yq in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.

Lemma Yb7m {F} (s t:state 64 F)root lo hi slot fs:
slot<15 ->Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaCg,s)=(None,t) ->memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya4 _ _ _ _ Test)as(v&Store&Assigns).
assert(TU:Ya u YbJ root).
{ unfold u,Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybd u _ _(n2w 32)TU)as Addr;unfold increment,YbJ in Addr.
destruct(YbH u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_&W&Other).
pose proof(YaCh(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybj _ _ _ _ Store)as(L&G).
destruct(Ya4 _ _ _ _ Assigns)as(z&S&M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YN4 _ _ _ _ _ IV S)as ->.
destruct(YcX _ _ _ _ M)as(m& [= <-] & ->).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_&_&High&_);rewrite !Yq in Eq by lia;lia.
Qed.


Lemma Yb7n {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
slot<15 ->mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->Ya s YxB br ->
Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFM,s)=(None,t) ->memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya4 _ _ _ _ E)as(u&Child&Tail);destruct(Ya4 _ _ _ _ Tail)as(v&Occ&Cursor).
destruct(YbH s u child_address(Var Local(strlit "result"))_ _(YaFN s br slot Br Idx)Rv Child)as(_&_&Other).
destruct(Ybj _ _ _ _ Child)as(L&G).
assert(High:Yu2 s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbJ root)by(unfold Ya;rewrite L;exact Top).
pose proof(Yb7l u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(YaFO u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv&Gv&Cv).
assert(Keep:forall key w,Ya s key w ->Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
rewrite(Yb7m v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor),Middle.
apply High;destruct Chain as(_&Low&Limit&_);rewrite Yq by lia;lia.
Qed.
Lemma Yb7o {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
slot<15 ->mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YaFR,s)=(None,t) ->memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdU _ _ _ _ _ _ E)as(b&u&Loaded&B& ->).
rewrite(YQj _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdU _ _ _ _ _ _ B)as(i&v&Read&Updates& ->).
assert(T:Ya start YbJ root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YQj start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbJ root/\ Ya entry(strlit "i") (n2w slot) /\
Ya entry YxB br/\ Ya entry(strlit "result")rv/\ Ya entry Ygv(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(T' &I&Br&R&Md).

exact(Yb7n entry v hp fp sp hi br root rv slot fs Small M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem Yb7p {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:
slot<15 ->mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s(strlit "result")rv ->Ya s Ygv(n2w 0) ->
memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd Ylq,s)=(None,t) ->memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(YaFt s root Md Top(proj1 Chain))in E.
destruct(YdU _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya4 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFu start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbJ root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YaFv z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YH9 _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(Yb7o z u hp fp sp hi br root rv slot fs Small(YQ _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Ygv(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
change(memory u(root+n2w 16)%w=memory s(root+n2w 16)%w);rewrite Resume;apply Copy;lia.
Qed.
End Qa7J.

Module Qa7K.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa10 Qa7I Qa7G Qa7J.
Definition Yb7q(mem:word64->word_lab 64)root a:=
mem(root+n2w 8)%w=Word(n2w 2) ->exists br,mem(root+n2w 16)%w=Word br/\ Yxa br 176 a.
Inductive disjoint_stack(a:word64) (mem:word64->word_lab 64):word64->Prop:=
|disjoint_empty:disjoint_stack a mem(n2w 0)
|disjoint_push root prev:root<>n2w 0 ->mem root=Word prev ->Yb7q mem root a ->disjoint_stack a mem prev ->disjoint_stack a mem root.
Lemma Yb7r a mem root:root<>n2w 0 ->disjoint_stack a mem root ->
exists prev,mem root=Word prev/\ Yb7q mem root a/\ disjoint_stack a mem prev.
Proof. intros NZ H;inversion H;subst;[contradiction|eauto]. Qed.
Lemma Yb7s mem mem' root a:
(forall i,i<32 ->mem'(root+n2w i)%w=mem(root+n2w i)%w) ->
Yb7q mem root a ->Yb7q mem' root a.
Proof. intros Same Old Tag;rewrite Same in Tag by lia;destruct(Old Tag)as(br&Ptr&D);exists br;rewrite Same by lia;auto. Qed.
Lemma Yb7t a fs mem mem' lo hi root:
hi<=dimword 64 ->witness_chain mem lo hi root fs ->disjoint_stack a mem root ->
(forall x,lo<=w2n x<hi ->mem' x=mem x) ->disjoint_stack a mem' root.
Proof.
revert lo root;induction fs as[|f fs IH];intros lo root Cap Ch Stack Same.
- change(root=n2w 0)in Ch;subst;constructor.
- destruct Ch as(NZ&Low&Fit&_&prev&Link&Ch).
destruct(Yb7r _ _ _ NZ Stack)as(p&L&Fields&Rest);rewrite Link in L;injection L as<-.
apply(disjoint_push a _ root prev);[exact NZ|rewrite Same by lia;exact Link| |].
+apply(Yb7s mem);[intros i B;apply Same;rewrite Yq by lia;lia|exact Fields].
+apply(IH(w2n root+88)prev Cap Ch Rest);intros x B;apply Same;lia.
Qed.


Definition Yb7u a(child:word64) :=w2n child+32<=dimword 64 ->a<>(child+n2w 24)%w.
Lemma Yb7v a child:w2n a<w2n child ->Yb7u a child.
Proof. intros Below Fit Eq;subst;rewrite Yq in Below by lia;lia. Qed.
Lemma Yb7w a br:Yxa br 176 a ->Yb7u a br.
Proof. intros[Lo|Hi]Fit Eq;subst;rewrite Yq in*by lia;lia. Qed.
Definition protected_cell {F} (s:state 64 F)a:=
(exists root,Ya s YbJ root/\ disjoint_stack a(memory s)root) /\
(Ya s Ygv(n2w 0) ->forall c,Ya s(strlit "result")c ->Yb7u a c).
Lemma Yb7x {F} (s:state 64 F)k x y:Ya s k x ->Ya s k y ->x=y.
Proof. unfold Ya;intros X Y;rewrite X in Y;now injection Y. Qed.

Lemma Yb7y {F} (s t:state 64 F)hp fp sp root fs a:
Yzl s hp fp sp root fs 1 ->protected_cell s a ->w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd Ylq,s)=(None,t) ->protected_cell t a.
Proof.
intros C([old[T Stack]] &_)Fit At Run;pose proof C as(M&P&O&Top&Md&Ch&Own&_).
pose proof(Yb7x s _ _ _ Top T)as<-.
destruct(Yb6v s t hp fp sp root fs M P O Top Md Ch Own Run)as(High&_).
assert(Old:disjoint_stack a(memory t)root)by(apply(Yb7t a fs(memory s)_(w2n sp)scratchEnd root ltac:(vm_compute;discriminate)Ch Stack);intros x[L _];apply High,L).
destruct(Yb7k s t hp fp sp root fs C Run)as[(Mode&R&child&Res&Origin)|(q&R&Mode&Link&Room&Fields)].
- split;[exists root;auto|intros _ c V;pose proof(Yb7x t _ _ _ Res V)as<-].
destruct Origin as[->|Bound];[exact(fun _=>At)|apply Yb7v;lia].
- split;[exists q;split;[exact R|]|intros Bad;pose proof(Yb7x t _ _ _ Mode Bad)as Eq;discriminate Eq].
destruct(classical_dec(q=n2w 0))as[->|NZ];[constructor|apply(disjoint_push a _ q root NZ Link);[|exact Old]].
intros Tag;destruct(Fields Tag)as(br&Ptr&B);exists br;split;[exact Ptr|left;lia].
Qed.
Lemma Yb7z {F} (s t:state 64 F)hp fp sp root f fs a:
Yzl s hp fp sp root(f::fs)2 ->protected_cell s a ->w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd Ylq,s)=(None,t) ->protected_cell t a.
Proof.
intros C([old[T Stack]] &_)Fit At Run;pose proof C as(M&P&O&Top&Md&Ch&Own&_).
pose proof(Yb7x s _ _ _ Top T)as<-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaHE s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(h&m&_&_&_&Top' &_&_&Other&_).
destruct(Yb7J s t hp fp sp root f fs C Run)as(_&Result).
split;[exists root;split;[exact Top'|]|intros Mode c V;destruct(Result Mode)as(child&Res&Origin);pose proof(Yb7x t _ _ _ Res V)as<-;destruct Origin as[->| ->];[exact(fun _=>At)|apply Yb7v;lia]].
destruct Ch as(NZ&Lo&Size&_&prev&Link&Ch).
destruct(Yb7r _ _ _ NZ Stack)as(old&Ptr&Fields&Rest);rewrite Link in Ptr;injection Ptr as<-.
assert(Off:forall i,i<88 ->w2n(root+n2w i)%w=w2n root+i)by(intros;apply Yq;lia).
apply(disjoint_push a _ root prev NZ).
- rewrite Other;[exact Link|lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
- apply(Yb7s(memory s));[|exact Fields];intros i B;apply Other;[rewrite Off by lia;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
- apply(Yb7t a fs(memory s)_(w2n root+88)scratchEnd prev Cap Ch Rest);intros x B;apply Other;[lia|intros ->;rewrite Off in B by lia;lia].
Qed.
End Qa7K.

Module Qa7L.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa10 Qa7I Qa7G Qa7J Qa7K.
Lemma Yb80 {F} (s t:state 64 F)hp fp sp root child slot fs a:
Yzl s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")child ->
w2n child+32<=w2n hp ->protected_cell s a ->evaluate(snd Ylq,s)=(None,t) ->protected_cell t a.
Proof.
intros C Res Room([old[T Stack]] &Allowed)Run;pose proof C as(M&P&O&Top&Md&Ch&Own&_).
pose proof(Yb7x s _ _ _ Top T)as<-.
destruct(proj1 Own)as(br&Field&Fit).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&A&B&D&_);lia).
pose proof(Yb72 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)as Links.
pose proof(Yb6t s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)as High.
destruct(YaFw s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run)
as(q&frames&m&R&Mode&_&Ch' &_&Cases).
pose proof Ch as(NZ&Low&Upper& (_&Tag&_) &prev&Link&Tail).
destruct(Yb7r _ _ _ NZ Stack)as(other&L&Fields&Rest);rewrite Link in L;injection L as<-.
destruct(Fields Tag)as(other&Ptr&Away);rewrite Field in Ptr;injection Ptr as<-.
assert(Older:disjoint_stack a(memory t)prev).
{ apply(Yb7t a fs(memory s)_(w2n root+88)scratchEnd prev Cap Tail Rest);intros x[Lo _];apply High,Lo. }
unfold cursor_link in Links;destruct Cases as[(Small&_&_& ->)|(Last&Child&_& ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in Links;destruct Links as(Endpoint&Same).
split;[exists root;split;[exact Endpoint|]|intros Bad;pose proof(Yb7x t _ _ _ Mode Bad)as Eq;discriminate Eq].
apply(disjoint_push a _ root prev NZ);[rewrite Same;exact Link| |exact Older].
intros _;exists br;split;[|exact Away].
rewrite(Yb7p s t hp fp sp scratchEnd br root child slot fs Small M P O Top Res Md Field ltac:(lia)ltac:(lia)Cap Ch Run);exact Field.
- subst slot;destruct Links as(old&Ptr&Endpoint);rewrite Link in Ptr;injection Ptr as<-.
split;[exists prev;auto|intros _ c V;pose proof(Yb7x t _ _ _ Child V)as<-;exact(Yb7w a br Away)].
Qed.
Lemma Yb81 {F} (s t:state 64 F)hp fp sp root child fs a:
Yzl s hp fp sp root(ExtensionFrame::fs)0 ->Ya s(strlit "result")child ->
w2n child+32<=w2n hp ->protected_cell s a ->w2n a+8<=w2n hp ->
evaluate(snd Ylq,s)=(None,t) ->protected_cell t a.
Proof.
intros C Res Room([old[T Stack]] &Allowed)Fit Run;pose proof C as(M&P&O&Top&Md&Ch&Own&_).
pose proof(Yb7x s _ _ _ Top T)as<-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n child+32<=w2n sp)by(destruct O as(_&A&B&D&_);lia).
destruct(Yb73 s t hp fp sp scratchEnd root child fs M P O Top Res Md Space Cap Ch Run)as(prev&Link&Endpoint&High).
destruct(YaG4 s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md Space Cap Ch Run)as(_&_&Result&_).
destruct Ch as(NZ&Low&Upper&_&other&L&Tail);rewrite Link in L;injection L as<-.
destruct(Yb7r _ _ _ NZ Stack)as(old&L&_&Rest);rewrite Link in L;injection L as<-.
split;[exists prev;split;[exact Endpoint|]|intros _ c V;pose proof(Yb7x t _ _ _ Result V)as<-;apply Yb7v;lia].
apply(Yb7t a fs(memory s)_(w2n root+88)scratchEnd prev Cap Tail Rest);intros x[Lo _];apply High;lia.
Qed.
End Qa7L.

Module Qa7M.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa10 Qa7I Qa7G Qa7J Qa7K Qa7L.
Lemma Yb82 {F} (s:state 64 F)hp fp sp root fs mode a:
Yzl s hp fp sp root fs mode ->protected_cell s a -> ~Yb7a s a.
Proof.
intros(_&_&_&Top&Md&Ch&_&Kind) ([old[T Stack]] &Child) (Mode&q&c&R&NZ&Res&Hit).
pose proof(Yb7x s _ _ _ Top T)as<-;pose proof(Yb7x s _ _ _ Top R)as<-.
destruct Kind as[(-> &_)|[(-> &rv&V&Size)| ->]];pose proof(Yb7x s _ _ _ Md Mode)as Eq;try discriminate Eq.
pose proof(Yb7x s _ _ _ Res V)as<-.
destruct Hit as[Hash|(br&Tag&Ptr&Range)].
- apply(Child Mode c Res ltac:(pose proof(w2n_lt hp);lia));exact Hash.
- destruct(Yb7r _ _ _ NZ Stack)as(_&_&Fields&_);destruct(Fields Tag)as(branch&P&Away).
rewrite Ptr in P;injection P as<-;destruct Away;lia.
Qed.
Lemma Yb83 {F} (s t:state 64 F)hp fp sp root fs mode a:
Yzl s hp fp sp root fs mode ->protected_cell s a ->w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd Ylq,s)=(None,t) ->protected_cell t a.
Proof.
intros C Safe Fit Addr Run;pose proof C as(_&_&_&Top&Md&Ch&_&Kind).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|exact(Yb7z s t hp fp sp root f fs a C Safe Fit Addr Run)].
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w&_& ->);destruct Safe as([old[T Stack]] &Allowed).
split;[exists old;split;[unfold Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact Stack]|].
intros _ c V;apply(Allowed Md c);unfold Ya in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;exact V.
+destruct f as[|slot];[exact(Yb81 s t hp fp sp root child fs a C Res Room Safe Fit Run)|exact(Yb80 s t hp fp sp root child slot fs a C Res Room Safe Run)].
- exact(Yb7y s t hp fp sp root fs a C Safe Fit Addr Run).
Qed.
Theorem Yb84 {F} (entry last:state 64 F)a hp rank:
Y4l entry rank ->heap_mark entry hp ->protected_cell entry a ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->witness_prefix entry last ->memory last a=memory entry a.
Proof.
intros Ranked Ptr Old Fit Addr Trace.
assert(Invariant:(exists n,Y4l last n) /\ (exists h,heap_mark last h/\ w2n a+8<=w2n h) /\ protected_cell last a/\ memory last a=memory entry a).
{ induction Trace as[|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exists hp;auto|auto]].
- destruct IH as([n[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)]] & [prev[Prev Room]] &Safe&Mem).
+change(eval s(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stop in Guard;injection Guard as<-;contradiction.
+assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Prev,H;rewrite H in Prev;injection Prev as<-.
destruct(Yb7b(dec_clock s)t h fp sp root fs mode C Run)as([after[Pt Rise]] &Keep).
destruct(YaHz(dec_clock s)t h fp sp root fs mode C Run)as(k&_&Next).
split;[exists k;exact Next|split;[exists after;split;[exact Pt|lia]|split]].
*exact(Yb83(dec_clock s)t h fp sp root fs mode a C Safe Room Addr Run).
*rewrite(Keep a Room(Yb82 s h fp sp root fs mode a C Safe));exact Mem. }
exact(proj2(proj2(proj2 Invariant))).
Qed.
End Qa7M.

Module Qa7N.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa10 Qa7G Qa7M Qa7K QcK Qa0Y Qiw.
Lemma Yb85 {F} rank(entry s:state 64 F) :
Y4l s rank ->witness_prefix entry s ->forall r t,
evaluate(witness_scan,s)=(r,t) ->successful r ->r=None/\ witness_prefix entry t.
Proof.
revert s;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s Ranked Path r t E Good;destruct Ranked as[(-> &Stopped)|(hp&fp&sp&root&fs&mode&C& ->)].
- rewrite(YaAB s Stopped)in E;injection E as<- <-;auto.
- unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst Ylq))as[[[v]| | ]|]eqn:Guard;try solve[injection E as<- _;contradiction].
destruct(bool_decide _)eqn:Nonzero;[injection E as<- <-;auto|].
destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|].
destruct(evaluate(snd Ylq,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUS _ _ _ B)as Ex;destruct res;try contradiction;injection E as<- _;contradiction.
+destruct(YaHz(dec_clock s)u hp fp sp root fs mode C B)as(n&Lt&Next).
apply(IH n Lt u Next);[eapply(prefix_iteration entry s u v Path Guard);[intro Z;subst;discriminate Nonzero|apply N.eqb_neq,Clock|exact B]|exact E|exact Good].
Qed.
Definition Yb86 {F} (s:state 64 F)p a cell:=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->memory t a=cell.
Lemma Yb87 {F} p(s:state 64 F)a cell:
after_declarations s p(fun u=>Yb86 u(drop_declarations p)a cell) ->Yb86 s p a cell.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg&u&V&Run& ->);exact(IH p _(H _ V)v u Run).
Qed.
Theorem Yb88 {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->
Yb86 s(Yh guestFn__decode_witness_node_body)a(memory s a).
Proof.
intros M P O Fit Away;apply Yb87.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb86.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4l entry(Yon(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb85 _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb85 _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:protected_cell entry a).
{ split;[exists(n2w 0);split;[unfold entry,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]|].
intro Bad;unfold entry,Ya,Ygv in Bad;cbn[set_var set_locals locals]in Bad;rewrite !FLOOKUP_UPDATE in Bad;discriminate. }
pose proof(Yb84 entry u a hp _ Rank(proj1 P)Safe Fit Away Path)as Kept.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact Kept.
Qed.
End Qa7N.

Module Qa7O.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa0n Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa7G Qa7M Qa7K QcK Qa0Y Qiw QaP Qa18 Qa10 Qa7N.
Definition Yb89 {F} (s:state 64 F) :=Ya s go_key(n2w 0) /\
Ya s Ygv(n2w 0) /\ exists c,Ya s(strlit "result")c/\ w2n c+32<=dimword 64.
Lemma Yb8A {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->Ya s go_key(n2w 1) ->
evaluate(snd Ylq,s)=(None,t) ->Ya t go_key(n2w 1) \/Yb89 t.
Proof.
intros C Go Run;pose proof C as(_&_&_&Top&Md&Ch&_&Cases).
destruct Cases as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- left;rewrite(YaH9 s Md)in Run;unfold Ya;rewrite(Ybk go_key YaH8 eq_refl s t None Run I);exact Go.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w& [= <-] & ->);right.
unfold Yb89,Ya,Ygv,go_key in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|pose proof(w2n_lt hp);lia]]].
+left;rewrite(YaFt s root Md Top(proj1 Ch))in Run;unfold Ya;rewrite(Ybk go_key YaFr eq_refl s t None Run I);exact Go.
- left;rewrite(YaHe s Md)in Run;unfold Ya;rewrite(Ybk go_key YaHd eq_refl s t None Run I);exact Go.
Qed.
Theorem Yb8B {F} rank(s t:state 64 F)hp a:
Y4l s rank ->heap_mark s hp ->Ya s go_key(n2w 1) ->protected_cell s a ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->evaluate(witness_scan,s)=(None,t) ->
exists child next,Ya t(strlit "result")child/\ a<>(child+n2w 24)%w/\
heap_mark t next/\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Safe Fit Away E.
destruct Ranked as[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)].
- pose proof(Yb7x s _ _ _ Go Stop)as Eq;discriminate.
- assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as<-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(eval s(fst Ylq))with(eval s(Cmp NotEqual(Var Local go_key)(panLang.Const(n2w 0))))in E.
cbn[eval]in E;rewrite Go in E;cbn[word_cmp ValWord]in E.
destruct(clock s=?0)eqn:NoClock;[discriminate E|].
destruct(evaluate(snd Ylq,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUS _ _ _ B)as Ok;destruct res;try contradiction;discriminate E.
+destruct(Yb7b(dec_clock s)u hp fp sp root fs mode C B)as([next[U Rise]] &_).
pose proof(Yb83(dec_clock s)u hp fp sp root fs mode a C Safe Fit Away B)as Protected.
destruct(Yb8A(dec_clock s)u hp fp sp root fs mode C Go B)as[On|(Off&Md&child&Res&Room)].
*destruct(YaHz(dec_clock s)u hp fp sp root fs mode C B)as(k&Lt&R).
destruct(IH k Lt u t next R U On Protected ltac:(lia)Away E)as(child&final&Result&Other&End&More).
exists child,final;repeat split;assumption||lia.
*change(evaluate(witness_scan,u)=(None,t))in E;rewrite(YaAB u Off)in E;injection E as<-.
exists child,next;repeat split;[exact Res|exact(proj2 Protected Md child Res Room)|exact U|exact Rise].
Qed.
End Qa7O.

Module Qa7P.
Import lemmas.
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
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa0n Qa6 Qa6u Qa6v Qa1D Qa6w Qa6y Qa1J Qa6z Qa70 Qa72 Qa73 Qa74 Qa75 Qa79 Qa7A Qa7C Qa7F Qa7G Qa7M Qa7K QcK Qa0Y Qiw QaP Qa18 Qa10 Qa7N Qa7O.
Definition Yb8C {F} (s:state 64 F)p(hp:word64)a:=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists child next,v=ValWord child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Lemma Yb8D {F} p(s:state 64 F)hp a:
after_declarations s p(fun u=>Yb8C u(drop_declarations p)hp a) ->Yb8C s p hp a.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg&u&V&Run& ->);exact(IH p _(H _ V)v u Run).
Qed.
Theorem Yb8E {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->
Yb8C s(Yh guestFn__decode_witness_node_body)hp a.
Proof.
intros M P O Fit Away;apply Yb8D.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb8C.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4l entry(Yon(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb85 _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb85 _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:protected_cell entry a).
{ split;[exists(n2w 0);split;[unfold entry,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]|].
intro Bad;unfold entry,Ya,Ygv in Bad;cbn[set_var set_locals locals]in Bad;rewrite !FLOOKUP_UPDATE in Bad;discriminate. }
assert(Go:Ya entry go_key(n2w 1))by(unfold entry,go_key,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb8B _ entry u hp a Rank(proj1 P)Go Safe Fit Away L)as(child&next&Res&Other&Ptr&Rise).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Res in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists child,next;repeat split;assumption||reflexivity.
Qed.
End Qa7P.

Module Qa7Q.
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
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR QcK QiS Qa7N Qa7P Qa7G.
Lemma Yb8F {F} (s t:state 64 F)key child val:
Ya s key child ->evaluate(panLang.Return(Var Local key),s)=(Some(panSem.Return val),t) ->val=ValWord child/\ t=empty_locals s.
Proof. intros H R;rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;rewrite H in R;destruct(_<=?_)in R;[injection R as<- <-;auto|discriminate]. Qed.
Lemma Yb8G {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->Yb8C s(Yh guestFn__decode_witness_node_mpt)hp a.
Proof.
intros M P O Fit Away v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(Yb8E entry hp fp sp a M P O Fit Away _ _ Run)as(child&next&Val&Other&Ptr&Rise)end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_=>destruct(Yb8F st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(-> & ->)end.
exists child,next;repeat split;assumption||reflexivity.
Qed.

Lemma Yb8H {F} (s t:state 64 F)hp fp sp v a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->exists child next,v=ValWord child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit Away.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(Yb8G entry hp fp sp a M Ptr Ord Fit Away _ _ Run)as(child&next&Val&Other&Hp&Rise)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YQ _ _ _ _ Run M))in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_=>destruct(Yb8F st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Finish)as(-> & ->)end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
End Qa7Q.

Module Qa7R.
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
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR QcK QiS Qa7N Qa7P Qa7G.
Import lemmas.
Import QlY Qk9 Qh1 QaD QaP Qjr QJ Qdl QbL.
Definition Yb8I:=match YpY with Dec _ _ _(Seq p _) =>p|_=>panLang.Skip end.
Definition Yb8J:prog 64:=Assign Local YbJ(panLang.Load One(increment YbJ(n2w 0))).
Definition Yb8K:=panLang.Load One(increment YbJ(n2w 8)).
Lemma Yb8L:YpY=Dec(strlit "fnode")One Yb8K(Seq Yb8I Yb8J).
Proof. reflexivity. Qed.
End Qa7R.
