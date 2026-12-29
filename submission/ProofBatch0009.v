From Candidate Require Import ProofBatch0008 ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0007 ProofBatch0002 ProofBatch0001 ProofBatch0004 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics Require ast.
From InitE.InitE Require SourceSemantics Parameters.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module Qa2Q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K.
Fixpoint local_control(allow_return:bool) (p:prog 64):bool:=
match p with panLang.Skip|Assign Local _ _|panLang.Call(Some(Some(Local,_),None))_ _=>true
|Seq l r|If _ l r=>local_control allow_return l&&local_control allow_return r
|DecCall _ _ _ _ q|While _ q=>local_control allow_return q
|panLang.Return _=>allow_return|_=>false end.
Definition excluded(allow_return:bool) (r:result 64):Prop:=match r with panSem.Break=>True|panSem.Return _=>allow_return=false|_=>False end.
Lemma YaSj {F} allow g b out:excluded allow out ->
(forall s t:state 64 F,evaluate(b,s)<>(Some out,t)) ->
forall s t:state 64 F,evaluate(While g b,s)<>(Some out,t).
Proof.
intros X No s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Eq t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
1:destruct r;try solve[discriminate E|injection E as<- <-;exact(No _ _ B)].
all:exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma YaSk {F} allow p out:local_control allow p=true ->excluded allow out ->
forall s t:state 64 F,evaluate(p,s)<>(Some out,t).
Proof.
induction p;intro Safe;try discriminate Safe;intro X;try solve[apply YaSj with(allow:=allow);[exact X|apply IHp;assumption]].
all:intros st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct v;try discriminate Safe;destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as<- _;contradiction.
- apply Bool.andb_true_iff in Safe as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U;[injection E as -> ->;exact(IHp1 A X _ _ U)|exact(IHp2 B X _ _ E)].
- apply Bool.andb_true_iff in Safe as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;contradiction];destruct(negb _)in E;[exact(IHp1 A X _ _ E)|exact(IHp2 B X _ _ E)].
- destruct o as[[[[kind key]|][handler|]]|];try destruct kind;try discriminate Safe.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- _;contradiction].
destruct(clock st=?0);[injection E as<- _;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try solve[injection E as<- _;contradiction].
destruct(negb _)in E;[injection E as<- _;contradiction|];destruct(is_valid_value _ _ _ _);[discriminate E|injection E as<- _;contradiction].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- _;contradiction].
destruct(clock st=?0);[injection E as<- _;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try solve[injection E as<- _;contradiction].
destruct(_&&_)%bool;[|injection E as<- _;contradiction];destruct(evaluate(p,_))as[r z]eqn:B;injection E as ->_;exact(IHp Safe X _ _ B).
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- _;cbn[excluded local_control]in X,Safe;congruence||contradiction.
Qed.
Definition YaSl a ret:=exists x,number ret x/\ represents a 1 x.
Definition YaSm key aux:=If(Cmp Equal(Op Or[YQd key 1;YQd key 2;YQd key 3]) (panLang.Const(n2w 0)))
(If(Cmp Equal(YQd key 0) (panLang.Const(n2w 1))) (panLang.Return(Var Local aux))panLang.Skip)panLang.Skip.
Lemma YaSn {F} (s:state 64 F)a key aux:
YaSM s a key aux ->checks s(YaSm key aux) (fun u=>u=s) (YaSl a).
Proof.
intros(n&x& (v&V&i&j&k&l& -> & <-) & (q&Q&X) &Rep).
apply Ya80;[|intros _;apply Ya81;reflexivity].
intros w G NZ;cbn[eval YQd extra.OPT_MMAP]in G;rewrite V in G.
change(Some(ValWord(if bool_decide(word_or j(word_or k(word_or l(n2w 0)))=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide _)eqn:Z;[|injection G as<-;contradiction].
apply bool_decide_spec in Z;apply YaSh in Z as[->Z];apply YaSh in Z as[->Z];apply YaSh in Z as[->_].
apply Ya80;[|intros _;apply Ya81;reflexivity].
intros d D Nnz;cbn[eval YQd]in D;rewrite V in D.
change(Some(ValWord(if bool_decide(i=n2w 1)then n2w 1 else n2w 0))=Some(ValWord d))in D.
destruct(bool_decide _)eqn:I;[|injection D as<-;contradiction];apply bool_decide_spec in I;subst i.
apply Ya83;intros ret R;cbn[eval]in R;rewrite Q in R;injection R as<-;exists x;split;assumption.
Qed.
Lemma YeR {F} (s:state 64 F)p a:local_control false p=true ->
(forall t,evaluate(p,s)=(None,t) ->YaSS t a) ->
checks s p(fun t=>YaSS t a) (YaSl a).
Proof.
intros Safe Next r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSk false p(panSem.Return _)Safe eq_refl _ _ E)|apply Next,E].
Qed.
Lemma YaSo {F} (s:state 64 F)p q pre fall ret:
checks s p pre ret -> (forall u,pre u ->checks u q fall ret) ->checks s(Seq p q)fall ret.
Proof. intros P Q;apply Ya7z;intros r t E;specialize(P _ _ E);destruct r as[res|];[exact P|apply Q,P]. Qed.
Theorem YaSp {F} (s:state 64 F)a:code s=Yi ->YaSS s a ->
checks s YaOs(fun t=>YaSS t a) (YaSl a).
Proof.
intros C I;rewrite YaOw;destruct I as(U&V&M).
eapply YaSo;[exact(YaSn s a u_key x1_key U)|];intros z ->.
eapply YaSo;[exact(YaSn s a v_key x2_key V)|];intros z ->.
eapply YaSo with(pre:=fun t=>code t=Yi/\ YaSS t a).
- intros r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSk false(YaLx u_key x1_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(YaSQ s t a u_key x1_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)C M U E)as(Nu&Mt&Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|split;[exact Nu|split;[eapply(YaSN s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|exact Mt]]].
- intros t(Ct&Ut&Vt&Mt);eapply YaSo with(pre:=fun z=>code z=Yi/\ YaSS z a).
+intros r z E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSk false(YaLx v_key x2_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(YaSQ t z a v_key x2_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ct Mt Vt E)as(Nv&Mz&Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)Ct)|split;[eapply(YaSN t);[apply Keep;discriminate|apply Keep;discriminate|exact Ut]|exact(conj Nv Mz)]].
+intros z[Cz Iz];apply YeR;[reflexivity|intros last B;exact(YaSV z last a Cz Iz B)].
Qed.
Theorem YaSq {F} (s:state 64 F)a:code s=Yi ->YaSS s a ->
checks s YaPN(fun _=>False) (YaSl a).
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K C I r t E;change(YaPN)with(While(panLang.Const(n2w 1))YaOs)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact Logic.I|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaOs,dec_clock s))as[out u]eqn:B.
pose proof(YaSp(dec_clock s)a C I out u B)as Post.
destruct out as[res|];[destruct res|];try solve[injection E as<- <-;exact Post].
- exfalso;exact(YaSk true YaOs panSem.Break eq_refl Logic.I _ _ B).
- exfalso;exact(YaPT _ _ B).
- pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Post r t E).
Qed.
End Qa2Q.

Module Qa2R.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qa1b Qa1c.
Open Scope N_scope.

Import asm.
Import Qa1d Qa1e Qa1f QN QQ QeY Qa1g Qig Qa1y Qa20 Qa1a Qa21.
Local Opaque evaluate Yi.
Lemma YaSr {F} (s t:state 64 F)a b v:
code s=Yi ->YoC s(strlit "a")a ->YoC s(strlit "b")b ->b<=a ->
evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(a-b).
Proof.
intros C A B Le E;cbn[Yh guestFn_fq_sub body]in E.
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP7 F s _ _ a b args p ls sh cmp u C A B Args L Run)as ->.
rewrite(proj2(N.ltb_ge _ _)Le)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(n2w 0)) (set_locals(locals s)u)).
change(set_var(strlit "lt") (ValWord(YP9 false)) (set_locals(locals s)u))with mid in Tail.
assert(Am:YoC mid(strlit "a")a/\ YoC mid(strlit "b")b).
{ unfold mid,YoC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj A B). }
destruct Am as[Am Bm].
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaP8 F mid _ _ a b vs sub l shape d z Cmid Am Bm V Look R Le)as Diff.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in*.
assert(G:eval st(Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn[eval];unfold st,mid;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite G in Rest;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Rest;cbn iota in Rest.
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
change(evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body eval]in Rest;unfold st in Rest;cbn[set_var set_locals locals]in Rest;rewrite FLOOKUP_UPDATE in Rest.
change((if size_of_sh_with_ctxt(structs st) (shape_of d)<=?32 then(Some(panSem.Return d),empty_locals st)else(Some Error,st))=(Some(panSem.Return v),fin))in Rest.
destruct(size_of_sh_with_ctxt(structs st) (shape_of d)<=?32)in Rest;[injection Rest as ->_;exact Diff|discriminate Rest].
Qed.
Theorem YaSs {F} (s t:state 64 F)n v:
code s=Yi ->YoC s(strlit "a")n ->YoC s(strlit "b")n ->
evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
v=packed YaMF.
Proof.
intros C A B E;destruct(YaSr s t n n v C A B(N.le_refl n)E)as(a&b&c&d& -> &Eq).
rewrite N.sub_diag in Eq;change(packed[a;b;c;d]=packed YaMF);rewrite(YaMN _ _ _ _ Eq);reflexivity.
Qed.
End Qa2R.

Module Qvk.
Import Base Classical.
Import words.
Import lemmas.

Import panLang.
Import panSem.
Import QeY Qa1b Qa21 Qa6 Qhm.
Open Scope N_scope.

Fixpoint limb_writes(offset:N) (ws:list(word 64)) :YaAT:=
match ws with[]=>[] |w::tl=>(offset,w)::limb_writes(offset+8)tl end.

Lemma YaSt ws(base:word 64)offset dom mem next:
mem_stores(base+n2w offset)%w(List.map panSem.Word ws)dom mem=Some next ->
forall addr,next addr=written_value base(limb_writes offset ws)addr(mem addr).
Proof.
revert offset mem;induction ws as[|w ws IH];intros offset mem E addr.
- injection E as<-;reflexivity.
- cbn[List.map mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate].
replace((base+n2w offset)+byte.bytes_in_word)%w with(base+n2w(offset+8))%w in E
by(change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite(IH _ _ E),combin.APPLY_UPDATE_THM;cbn[limb_writes written_value];destruct(decide _),(decide _);congruence.
Qed.

Theorem YaSu {F} (s t:state 64 F)e v base offset a b c d:
eval s e=Some(ValWord(base+n2w offset)%w) ->eval s v=Some(quad a b c d) ->
evaluate(Store e v,s)=(None,t) ->forall addr,
memory t addr=written_value base(limb_writes offset[a;b;c;d])addr(memory s addr).
Proof.
intros A V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,V in Run.
change(flatten(quad a b c d))with(List.map panSem.Word[a;b;c;d])in Run.
cbn[ValWord]in Run;destruct(mem_stores _ _ _ _)as[m|]eqn:E;[injection Run as<-|discriminate].
exact(YaSt _ _ _ _ _ _ E).
Qed.

Lemma YaSv {F} (s t:state 64 F)e v base index a b c d:
index<13 ->eval s e=Some(ValWord(base+n2w(32*index))%w) ->eval s v=Some(quad a b c d) ->
evaluate(Store e v,s)=(None,t) ->forall i,i<dimword 64 ->
memory t(base+n2w i)%w=offset_value(limb_writes(32*index) [a;b;c;d])i(memory s(base+n2w i)%w).
Proof.
intros I A V E i Bound;rewrite(YaSu _ _ _ _ _ _ _ _ _ _ A V E),YTz;[reflexivity|exact Bound|].
cbn[limb_writes];repeat constructor;cbn[fst];change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition Ytr {F} (s:state 64 F)base slot limb:=
memory s(base+n2w(32*slot+8*limb))%w.

Corollary YaSw {F} (s t:state 64 F)e v base slot:
slot<13 ->eval s e=Some(ValWord(base+n2w(32*slot))%w) ->
eval s v=Some(quad(n2w 0) (n2w 0) (n2w 0) (n2w 0)) ->
evaluate(Store e v,s)=(None,t) ->
forall j k,j<13 ->k<4 ->Ytr t base j k=
if j=?slot then panSem.Word(n2w 0)else Ytr s base j k.
Proof.
intros B A V E j k J K;unfold Ytr;rewrite(YaSv _ _ _ _ _ _ _ _ _ _ B A V E)by(change(dimword 64)with 18446744073709551616;lia).
cbn[limb_writes offset_value];destruct(N.eqb_spec j slot);repeat match goal with|- context[?a=? ?b]=>destruct(N.eqb_spec a b)end;reflexivity||lia.
Qed.
End Qvk.

Module QfI.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qag QcD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint arithmetic_body(allow:mlstring->bool) (p:prog 64) :=
match p with
|panLang.Primitive _ _ _=>true
|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
|Seq p q|If _ p q=>arithmetic_body allow p&&arithmetic_body allow q
|Dec _ _ _ p|While _ p=>arithmetic_body allow p
|DecCall _ _ f _ p=>allow f&&arithmetic_body allow p
|_=>Ylx no_reads p end.
Lemma YSG {F} allow(env:@read_env F allow)p:
arithmetic_body allow p=true -> @Y3z F p.
Proof.
induction p;try solve[apply(Yf5 _ Yg5)].
all:cbn[arithmetic_body];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp A(set_locals _ st)_ _ C B).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:B;pose proof(IHp1 P _ _ _ C B)as D;destruct o;[injection E as<- <-;exact D|].
rewrite(IHp2 Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[exact(IHp1 P _ _ _ C E)|exact(IHp2 Q _ _ _ C E)].
- exact(Ya8i _ _(IHp A)_ _ _ C E).
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate A.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
all:rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
all:destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as D.
all:destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact D].
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ P _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool;[|injection E as<- <-;exact D];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
exact(eq_trans(IHp Q(set_var m v(set_locals(locals st)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)D).
Qed.
Fixpoint arithmetic_function(depth:nat)name:=
match depth with O=>false|S k=>match FLOOKUP Yi name with
|Some(_,(p,_))=>arithmetic_body(arithmetic_function k)p|None=>false end end.
Theorem Yta {F} k: @read_env F(arithmetic_function k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[arithmetic_function]in Safe.
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exact(YSG _ IH _ Safe).
Qed.
Lemma YaSx {F} : @Y1y F(strlit "fq_mul") /\ @Y1y F(strlit "fq_sub").
Proof. split;apply(Yta 2);vm_compute;reflexivity. Qed.
End QfI.

Module QxS.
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

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.
Import Qak QD1 Qat QaE QiZ.
Import Classical.
Local Opaque Yi.
Lemma YaSy {F} f arg pc ls sh rest(s t:state 64 F)value:
code s=Yi ->
lookup_code Yi f[ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq(panLang.Call(Some(None,None))f[Const arg])rest,s)=(Some(panSem.Return value),t) ->
exists rv u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return value),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite C in E. cbn[OPTION_BIND option.OPTION_BIND]in E. rewrite L in E.
destruct(clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Definition YaSz key:=FEMPTY|+ (strlit key,ValWord(n2w 1:word 64)).
Lemma YaT0:
lookup_code Yi(strlit "charge_gas") [ValWord(n2w 1)]=
Some(Yh guestFn_charge_gas,(YaSz "amount",One)) /\
lookup_code Yi(strlit "pc_add") [ValWord(n2w 1)]=
Some(Yh guestFn_pc_add,(YaSz "n",One)).
Proof.
split;unfold lookup_code.
- assert(H:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite H. match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
- assert(H:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
rewrite H. match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
Qed.

Lemma YaT1 {F} (s t:state 64 F)ev value(offset:N) :
offset<dimword 64 ->offset<>0 ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t(ev+n2w offset)%w=memory s(ev+n2w offset)%w/\ globals t=globals s.
Proof.
intros small nonzero Ev E;unfold Yh in E;cbn[guestFn_pc_add body]in E.
destruct(YcO _ _ _ _ _ _ E)as(u&write&ret).
destruct(YtD _ _ _ _ write)as[v V].
destruct(YAX _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ydx s _ ev 0 Ev)V write)as(_&_&other).
destruct(Ybj _ _ _ _ write)as[_ G].
rewrite evaluate_eqn in ret;cbn[evaluate_body eval]in ret;destruct(_<=?_)in ret;[injection ret as _<-|discriminate ret].
split;[|exact G]. apply other;intro Eq.
pose proof(proj1(Qa6.Ydn ev offset 0 small ltac:(vm_compute;reflexivity))Eq)as bad;exact(nonzero bad).
Qed.

Lemma YaT2 {F} (s t:state 64 F)ev value:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w/\ globals t=globals s.
Proof.
apply(YaT1 s t ev value 64);vm_compute;discriminate||reflexivity.
Qed.

Theorem YaT3 {F} (s t:state 64 F)ev before value k:
code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Yba(strlit "ev")64)=Some(ValWord before) ->
evaluate(Yh guestFn_op_jumpdest,s)=(Some(panSem.Return value),t) ->
source_work YI(Yh guestFn_op_jumpdest)s=Some k ->
exists after,memory t(ev+n2w 64)%w=panSem.Word after/\
w2n after+1=w2n before/\ k<=54*(w2n before-w2n after).
Proof.
intros C Ev bal E W. pose proof(YZa YI 1 _ _ YaEM s k C W)as work.
unfold Yh in E;cbn[guestFn_op_jumpdest body]in E.
destruct(YaSy _ _ _ _ _ _ _ _ _ C(proj1 YaT0)E)
as(rv&u&debit&tail).
set(entry:=set_locals(YaSz "amount") (dec_clock s))in*.
assert(arg:Ya entry(strlit "amount") (n2w 1))by
(unfold Ya,entry,YaSz;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(balance:eval entry(Yba(strlit "ev")64)=Some(ValWord before))by exact bal.
destruct(Y2w entry u ev before(n2w 1)rv Ev arg balance debit)as(after&stored&used).
assert(G:globals u=globals entry).
{ eapply(globals_check_sound(fun _=>false));[intros f H;discriminate H| |exact C|exact debit].
reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ debit)C)as Cu.
destruct(YaSy _ _ _ _ _ _(set_locals(locals s)u)_ _ Cu(proj2 YaT0)tail)
as(rv2&z&advance&done).
assert(EvU:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_=>
destruct(YaT2 start z ev rv2 EvU advance)as[keep _]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _<-|discriminate done].
exists after;split;[etransitivity;[exact keep|exact stored]|].
change(w2n after+1=w2n before)in used;lia.
Qed.
End QxS.

Module Qsg.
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

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.
Import Qak QD1 Qat QaE QiZ.
Import Classical.
Local Opaque Yi.
Import Qbm QxS.
Definition YaT4:prog 64:=Seq(panLang.Call(Some(None,None)) (strlit "op_jumpdest") [])
(panLang.Return(Const(n2w 0))).
Lemma YaT5:Ygc(n2w 91)dispatcher=Some(159,Some YaT4).
Proof. vm_compute;reflexivity. Qed.
Lemma YaT6:
lookup_code Yi(strlit "op_jumpdest") (@nil(panSem.v 64))=
Some(Yh guestFn_op_jumpdest,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yi(strlit "op_jumpdest")=Some([],(Yh guestFn_op_jumpdest,One)))
by(vm_compute;reflexivity). rewrite H.
match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Lemma YaT7 {F} f p(s t:state 64 F)rv:
code s=Yi ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
evaluate(Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return rv),t) ->
exists inner u,evaluate(p,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return inner),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros C L run. rewrite(evaluate_eqn(Seq _ _))in run;cbn[evaluate_body]in run;rewrite fix_clock_evaluate in run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in run;cbn[evaluate_body extra.OPT_MMAP]in run.
rewrite C,L in run;destruct(clock s=?0);[discriminate run|];rewrite fix_clock_evaluate in run.
destruct(evaluate(p,_))as[[r|]u]eqn:body;try discriminate run.
destruct r;try discriminate run. destruct(negb _)in run;[discriminate run|].
rewrite evaluate_eqn in run;cbn[evaluate_body eval]in run;destruct(_<=?_)in run;[injection run as _<-|discriminate run].
repeat eexists.
Qed.

Theorem YaT8 {F} (s t:state 64 F)ev before rv k:
code s=Yi ->Ya s(strlit "op") (n2w 91) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Yba(strlit "ev")64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work YI dispatcher s=Some k ->
exists after,memory t(ev+n2w 64)%w=panSem.Word after/\
w2n after+1=w2n before/\ k<=217*(w2n before-w2n after).
Proof.
intros C op Ev gas run W.
pose proof(YaEX _ _ _ s k jumpdest_dispatch_price C op W)as cap.
destruct(Yk4 _ _ _ YaT5 s op)as[_[path _]].
rewrite path in run. unfold YaT4 in run.
destruct(YaT7 _ _ _ _ _ C YaT6 run)as(ret&u&body&memory_eq&_).
set(entry:=set_locals FEMPTY(dec_clock s))in*.
destruct(YaN YI(Yh guestFn_op_jumpdest)entry)as[j J].
destruct(YaT3 entry u ev before _ j C Ev gas body J)as[after[balance[spent _]]].
exists after;rewrite memory_eq;split;[exact balance|lia].
Qed.

Definition YaT9:prog 64:=Seq(panLang.Call(Some(None,None)) (strlit "op_stop") [])
(panLang.Return(Const(n2w 0))).
Example stop_route:Ygc(n2w 0)dispatcher=Some(15,Some YaT9).
Proof. vm_compute;reflexivity. Qed.
Lemma YaTA:
lookup_code Yi(strlit "op_stop") (@nil(panSem.v 64))=
Some(Yh guestFn_op_stop,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yi(strlit "op_stop")=Some([],(Yh guestFn_op_stop,One)))
by(vm_compute;reflexivity). rewrite H.
match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.

Theorem YaTB {F} (s t:state 64 F)ev rv k:
code s=Yi ->Ya s(strlit "op") (n2w 0) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work YI dispatcher s=Some k ->
globals t=globals s/\ memory t(ev+n2w 104)%w=panSem.Word(n2w 0) /\ k<=43.
Proof.
intros C op Ev run W.
pose proof(YaEX _ _ _ s k stop_dispatch_price C op W)as cap.
destruct(Yk4 _ _ _ stop_route s op)as[_[path _]].
rewrite path in run. destruct(YaT7 _ _ _ _ _ C YaTA run)as(ret&u&body&mem&globals_eq).
set(entry:=set_locals FEMPTY(dec_clock s))in*.
unfold Yh in body;cbn[guestFn_op_stop panLang.body]in body.
destruct(YcO _ _ _ _ _ _ body)as(mid&flag&tail).
destruct(YbH entry mid _(Const(n2w 0))_(n2w 0) (Ydx entry _ ev 104 Ev)
(eq_refl(Some(ValWord(n2w 0:word 64))))flag)as(_&zero&_).
destruct(Ybj _ _ _ _ flag)as[_ G].
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ flag)C)as Cmid.
destruct(YaSy _ _ _ _ _ _ mid _ _ Cmid(proj2 YaT0)tail)
as(rv2&z&advance&done).
assert(EvU:FLOOKUP(globals mid) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_=>
destruct(YaT1 start z ev rv2 104 ltac:(vm_compute;reflexivity)ltac:(discriminate)EvU advance)as[keep same]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _<-|discriminate done].
rewrite globals_eq,mem. split;[etransitivity;[exact same|exact G]|].
split;[etransitivity;[exact keep|exact zero]|exact cap].
Qed.
End Qsg.

Module Qgw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbm Qy7 QD1 Qat QaE Qc2 QN QQ QU.
Open Scope N_scope.
Import QZP QT QbS Qnn Q4g Q2U QfG QbW Qa0u.


Import Qak QxS Qsg QcV.
Definition Yld f:prog 64:=Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))).
Definition YaTC(p:prog 64) :option { f|p=Yld f } :=
match p as q return option {f|q=Yld f} with
|Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const w)) =>
match decide(w=n2w 0)with left H=>Some(exist _ f(f_equal(fun v=>Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const v)))H))
|right _=>None end
|_=>None end.
Definition YaTD f(w:word 64)tail:=
Seq(panLang.Call(Some(None,None))f[Const w])tail.
Definition YaTE(p:prog 64) :option { wt:word 64*prog 64|
p=YaTD(strlit "charge_gas") (fst wt) (snd wt) } :=
match p as q return option {wt|q=YaTD(strlit "charge_gas") (fst wt) (snd wt)} with
|Seq(panLang.Call(Some(None,None))f[Const w])tail=>
match decide(f=strlit "charge_gas")with left H=>Some(exist _(w,tail) (f_equal(fun name=>YaTD name w tail)H))
|right _=>None end
|_=>None end.




Lemma YaTF(w:word 64) :
lookup_code Yi(strlit "charge_gas") [ValWord w]=Some(Yh guestFn_charge_gas,(FEMPTY|+ (strlit "amount",ValWord w),One)).
Proof.
unfold lookup_code. assert(L:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End Qgw.

Module Qa2S.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import Qag QnL Qa2P QGw Qdt Qgw.
Definition YHI name:exp 64:=Var Local(strlit name).
Definition YaTG(rest:prog 64) :=DecCall(strlit "need")One(strlit "add_sat")
[Op Add[YHI "access_cost";YHI "transfer_cost"];RField 0(YHI "x")]
(Seq(Call(Some(None,None)) (strlit "charge_gas") [YHI "need"])rest).
Definition YaTH rest:=Dec(strlit "transfer_cost")One(panLang.Const(n2w 0))
(Seq(If(Cmp Equal(YHI "vz") (panLang.Const(n2w 0)))
(Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip) (YaTG rest)).
Fixpoint find_fee_region(p:prog 64) :prog 64:=
match p with Dec key _ _ q=>if bool_decide(key=strlit "transfer_cost")then p else find_fee_region q
|DecCall _ _ _ _ q|Seq _ q=>find_fee_region q|_=>panLang.Skip end.









Definition YaTI(vz:word 64) :N:=if bool_decide(vz=n2w 0)then 11300 else 0.
End Qa2S.

Module Qa2T.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import Qag QnL Qa2P QGw Qdt Qgw Qa2S Qa0L QQi QxH QpD QGc Qa1Z.
Definition YaTJ:=match Yh guestFn_fq12_reduce with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition YaTK:=17044791524107625692989.
Definition YaTL:=6125082604576892342248509213403280048126.
Definition YaTM:=2+(1+((4+(4+YaTK)*11)+2)).
Example checked_fq_loops:
(YdJ(YaX YZb)YaTJ,
YaKU(YaX YZb) (Yh guestFn_fq_poly_deg))=
(Some YaTK,Some YaTL).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdJ YZb.
Theorem YaTN {F} : @Ycm F YI(Yh guestFn_fq12_reduce)YaTM.
Proof.
unfold YaTM.
lazymatch goal with|- @Ycm _ _ ?p _=>let full:=eval cbv[Yh guestFn_fq12_reduce body]in p in
lazymatch full with Dec ?key ?sh(panLang.Const ?w) (Seq(While _(Seq _ ?rest)) ?tail)=>
exact(@YaKv F key sh w rest tail YaTK 2 eq_refl
(@Ye6 F _ YaOX YaTJ YaTK(f_equal fst checked_fq_loops))
(@Ye6 F _ YaOX tail 2 eq_refl))end end.
Qed.
Definition YaTO:=YZb|+ (strlit "fq12_reduce",YaTM) |+ (strlit "fq_poly_deg",YaTL).
Lemma YaTP {F} : @Yds F(YaX YaTO).
Proof.
assert(R:FLOOKUP Yi(strlit "fq12_reduce")=Some([(strlit "t",One)],(Yh guestFn_fq12_reduce,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
pose proof(@YmM F _ _ _ _ _ _ YaOX R YaTN)as seed.
exact(@YmM F _ _ _ _ _ _ seed D(@YaKV F _ YaOX _ _(f_equal snd checked_fq_loops))).
Qed.
End Qa2T.

Module Qa2U.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import QbL QaD Qhm Qa6 Qa2P QTv QdY Qit Qa2T QQi Qqt Qi0.
Lemma YaTQ {F} g b base key scale price:
(forall(s t:state 64 F),mapped s ->evaluate(b,s)=(None,t) ->
exists w,eval s(indexed_address base key scale)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd) ->
no_continue_check b=true ->nested_stride base b=Some 0 ->nested_stride key b=Some 1 ->
0<scale<=32 -> @Ycm F YI b price ->let d:=YI(While g b)in
@Ycm F YI(While g b) (d+(d+price)*Yjo scale).
Proof.
intros inside control keep inc small paid d s r t k M E ok W.
set(rank:=fun st:state 64 F=>1+Y05 base key scale 1 st).
eapply N.le_trans with(m:=d+(d+price)*rank s).
- eapply(Ynt YI g b(fun st n=>mapped st/\ n=rank st)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[Map ->]_ _ _ Run nt;split;[intros h;exact(paid(dec_clock st)res u h Map Run nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
+exfalso;exact(YEd b control _ _ Run).
+destruct(inside(dec_clock st)u Map Run)as(w&A&Loc).
destruct(Ya7H _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
pose proof(YhS _ _ _ keep(dec_clock st)p P)as Base.
pose proof(YhS _ _ _ inc(dec_clock st)i I)as Next.
rewrite Run,(proj1 WORD_ADD_0)in Base;rewrite Run in Next.
exists(rank u);split;[|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
unfold rank,Y05;rewrite(Yus _ _ _ _ _ scale Base Next),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;rewrite N.mul_1_l;apply N.add_lt_mono_l,Ya24;assumption.
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Y05,Yjo;apply N.add_le_mono_l.
destruct(eval s _)as[[[w]| | ]|];try apply N.le_0_l.
unfold Ywk;rewrite N.mul_1_l;apply N.Div0.div_le_mono;lia.
Qed.
Definition YJE:=match Yh guestFn_fq_poly_submul with Dec _ _ _(Seq(While g p)_)=>(g,p)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YaTR:=indexed_address(strlit "b") (strlit "i")32.
Lemma YaTS {F} (s t:state 64 F) :mapped s ->evaluate(snd YJE,s)=(None,t) ->
exists w,eval s YaTR=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdU _ _ _ _ _ _ E)as(v&u&Read&_).
change(eval s(panLang.Load(Comb[One;One;One;One])YaTR)=Some v)in Read.
cbn[eval]in Read;destruct(eval s YaTR)as[[[w]| | ]|]eqn:A;try discriminate Read.
exists w;split;[reflexivity|].
unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec(pred_set.IN w(memaddrs s)))as[Loc|]in Read;[|destruct(is_wf_shape _ _)in Read;discriminate Read].
rewrite(proj2 M)in Loc;destruct(YB5 _ Loc);lia.
Qed.
Definition YaTT c(g:exp 64)p:=option_map(fun cost=>(YI(While g p)+cost)*Yjo 32) (YdJ c p).
Definition YaTU c:=normal_quote_using(YaTT c)c(Yh guestFn_fq_poly_submul).
Lemma YaTV {F} c n: @Yds F c ->YaTU c=Some n -> @Ycm F YI(Yh guestFn_fq_poly_submul)n.
Proof.
intro env;apply YBe;[exact env|];cbn[Yh guestFn_fq_poly_submul body loop_obligations];repeat split.
intros j Q;change(YaTT c(fst YJE) (snd YJE)=Some j)in Q;unfold YaTT in Q.
destruct(YdJ c(snd YJE))as[b|]eqn:B;[|discriminate Q];injection Q as<-.
exact(YaTQ(fst YJE) (snd YJE) (strlit "b") (strlit "i")32 b YaTS eq_refl eq_refl eq_refl ltac:(lia) (@Ye6 F _ env _ _ B)).
Qed.
Definition YaTW:=3291293366691.
Example checked_submul:YaTU(YaX YaTO)=Some YaTW.
Proof. vm_compute;reflexivity. Qed.
Definition YaTX:=YaTO|+ (strlit "fq_poly_submul",YaTW).
Theorem YaTY {F} : @Yds F(YaX YaTX).
Proof.
assert(D:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
exact(@YmM F _ _ _ _ _ _ YaTP D(@YaTV F _ _ YaTP checked_submul)).
Qed.
End Qa2U.

Module Qa2V.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD.
Definition YaTZ:exp 64:=Op Add[Var Local(strlit "a");Panop Mul[Op Add[Var Local(strlit "s");Var Local(strlit "i")];panLang.Const(n2w 32)]].
Definition YaTa:prog 64:=panLang.Call(Some(Some(Local,strlit "ai"),None)) (strlit "fq_sub") [Var Local(strlit "ai");Var Local(strlit "p")].
Definition YaTb:prog 64:=Assign Local(strlit "i") (Op Add[Var Local(strlit "i");panLang.Const(n2w 1)]).
Definition YaTc:=Seq YaTa(Seq(panLang.Store YaTZ(Var Local(strlit "ai")))YaTb).


Lemma YaTd {F} (s:state 64 F)base shift i:
Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
eval s YaTZ=Some(ValWord(base+n2w(32*(shift+i)))%w).
Proof.
intros A S I;cbn[YaTZ eval extra.OPT_MMAP];rewrite A,S,I.
change(Some(ValWord(base+(((n2w shift+(n2w i+n2w 0))*n2w 32)+n2w 0))%w)=Some(ValWord(base+n2w(32*(shift+i)))%w)).
rewrite !(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem YaTe {F} (s t:state 64 F)n base shift i:
code s=Yi ->YoC s(strlit "ai")n ->YoC s(strlit "p")n ->
Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
shift+i<13 ->evaluate(YaTc,s)=(None,t) ->
forall j k,j<13 ->k<4 ->Ytr t base j k=
if j=?shift+i then panSem.Word(n2w 0)else Ytr s base j k.
Proof.
intros C(av&A&An) (pv&P&Pn)Base Sh Id Bound E.
destruct(Ya4 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMX _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_sub,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:ret=packed YaMF)by
(apply(YaSs entry done_ n ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact R])end.
subst ret.
assert(V:eval mid(Var Local(strlit "ai"))=Some(packed YaMF))by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTZ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTd;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YSG F(arithmetic_function 2) (Yta 2)YaTa ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@Yf5 F _ Yg5 YaTb eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
intros j k J K;pose proof(YaSw mid z _ _ base(shift+i)Bound At V Store j k J K)as H.
unfold Ytr in*;rewrite End,<-Frame;exact H.
Qed.
End Qa2V.

Module Qa2W.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw.
Lemma YaTf {F} (s:state 64 F)n:
code s=Yi ->YoC s(strlit "a")n ->YoC s(strlit "m")Yhi ->
checks s YaPZ(fun _=>False) (YaSl n).
Proof.
intros C(av&A&An) (mv&M&Mn).
do 4(apply Ya84;intros ? ?).
match goal with H:eval s _=Some ?v|- _=>change(FLOOKUP(locals s)(strlit "a")=Some v)in H;rewrite A in H;injection H as<- end.
match goal with H:eval(set_var _ _ s)_=Some ?v|- _=>cbn[eval set_var locals set_locals]in H;rewrite FLOOKUP_UPDATE in H;change(FLOOKUP(locals s)(strlit "m")=Some v)in H;rewrite M in H;injection H as<- end.
repeat match goal with H:eval _ _=Some _|- _=>injection H as<- end.
eapply YaSo;[apply YaSq;[exact C|]|intros u Bad;contradiction].
destruct(YaSL n)as[I J].
unfold YaSS,YaSM;split;[exists n,1|split;[exists Yhi,0|]].
all:try split;try exact I;try exact J;try match goal with|- YoC _ x1_key 1/\ _=>split end;try match goal with|- YoC _ x2_key 0/\ _=>split end.
all:try exact I;try exact J.
all:unfold YoC;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;exact M|].
all:try exact An;try exact Mn.
all:do 4 eexists;split;reflexivity.
Qed.

Theorem YaTg {F} (s t:state 64 F)n ret:
code s=Yi ->YoC s(strlit "a")n ->YoC s(strlit "m")Yhi ->
0<n ->evaluate(inverse_body,s)=(Some(panSem.Return ret),t) ->YaSl n ret.
Proof.
intros C(av&A&An)M Pos Run.
destruct An as(i&j&k&l& -> &V).
destruct(YPJ s t(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YaPY _(or_intror(ex_intro _ ret eq_refl))Run)
as(args&p&ls&sh&flag&u&last&Args&Look&Test&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Yg9)],(YaPb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
assert(NZ:Yi6 i j k l<>YI1).
{ intro E;injection E as I J K L;subst;change(0<0)in Pos;lia. }
assert(Flag:flag=ValWord(n2w 0)).
{ eapply YaSi;[|exact NZ|exact Test];cbn[set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
subst flag.
set(st:=set_var(strlit "az") (ValWord(n2w 0)) (set_locals(locals s)u))in*.
assert(Ct:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)C).
assert(Ready:checks st YaPZ(fun _=>False) (YaSl n)).
{ apply YaTf;[exact Ct|exists(quad i j k l);split;[|exists i,j,k,l;auto]|destruct M as(v&L&Nm);exists v;split;[|exact Nm]].
all:unfold st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(Ready(Some(panSem.Return ret))last).
assert(G:eval st(Cmp Equal(Var Local(strlit "az")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn[eval st set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exact(guard_return _ _ _ _ _ _ _ G Tail).
Qed.
End Qa2W.

Module Qa2X.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Definition YaTh:=panLang.RStruct(List.map literal[4332616871279656263;10917124144477883021;13281191951274694749;3486998266802970665]).
Definition YaTi:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Lemma YaTj:number YaTi Yhi.
Proof. do 4 eexists;split;reflexivity. Qed.
Lemma YaTk {F} fn pred: @pair_contract F fn pred ->forall(s t:state 64 F)x y a b p ls sh v,
code s=Yi ->number x a ->number y b ->
lookup_code(code s)fn[x;y]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->pred a b v.
Proof.
intros Contract s t x y a b p ls sh v C X Y L E.
set(call:=set_var(strlit "b")y(set_var(strlit "a")x s)).
assert(A:FLOOKUP(locals call)(strlit "a")=Some x/\ FLOOKUP(locals call)(strlit "b")=Some y)
by(unfold call;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct A as[A B];apply(Contract call(strlit "a") (strlit "b")a b[x;y]p ls sh v t C).
- exists x;auto.
- exists y;auto.
- cbn[extra.OPT_MMAP eval];rewrite A,B;reflexivity.
- exact L.
- exact E.
Qed.
Definition YaTl:=[reg "r";YaTh].
Definition YaTm:=panLang.Call None(strlit "u256_sub")YaTl:prog 64.
Definition YaTn:=Cmp Equal(reg "lt") (literal 0).
Definition reduction_tail:=Seq(If YaTn YaTm panLang.Skip) (panLang.Return(reg "r")).
Definition YaTo:=DecCall(strlit "lt")One(strlit "u256_lt")YaTl reduction_tail.
Lemma YaTp:YaPy=Dec(strlit "r")Yg9 YaRv YaTo.
Proof. reflexivity. Qed.
Lemma reduce_args {F} (s:state 64 F)x:eval s(reg "r")=Some x ->
extra.OPT_MMAP(eval s)YaTl=Some[x;YaTi].
Proof. intros V;cbn[YaTl extra.OPT_MMAP];rewrite V;reflexivity. Qed.
Lemma YaTq {F} (s t:state 64 F)x n r:
code s=Yi ->eval s(reg "r")=Some x ->number x n ->Yhi<=n ->
evaluate(YaTm,s)=(r,t) ->
r<>None/\ forall v,r=Some(panSem.Return v) ->number v(n-Yhi).
Proof.
intros C V X Le E;unfold YaTm in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(reduce_args _ _ V)in E.
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection E as<- _;split;discriminate].
destruct(clock s=?0);[injection E as<- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[res|]u]eqn:Run;try destruct res;try solve[injection E as<- _;split;discriminate].
destruct(negb _)in E;[injection E as<- _;split;discriminate|];injection E as<- _;split;[discriminate|intros v' [= <-]].
exact(YaTk _ _ YaP8 s u _ _ n Yhi _ _ _ _ C X YaTj L Run Le).
Qed.
Lemma YaTr {F} (s:state 64 F)raw n:
code s=Yi ->eval s(reg "r")=Some raw ->number raw n ->
eval s YaTn=Some(ValWord(if n<?Yhi then n2w 0 else n2w 1)) ->
checks s reduction_tail(fun _=>False) (fun v=>number v(YaQw n)).
Proof.
intros C R X G;apply Ya7z,Ya80;unfold YaQw;destruct(N.ltb_spec n Yhi)as[Small|Large].
- intros w Z NZ;rewrite G in Z;injection Z as<-;contradiction.
- intros w Z NZ r t E;destruct(YaTq s t raw n r C R X Large E)as[No Post];destruct r as[res|];[destruct res;try exact Logic.I;apply Post;reflexivity|contradiction].
- intros _;apply Ya81,Ya83;intros v E;rewrite R in E;injection E as<-;exact X.
- intros Z;rewrite G in Z;discriminate.
Qed.
Theorem YaTs {F} (s t:state 64 F)raw n v:
code s=Yi ->eval s YaRv=Some raw ->number raw n ->
evaluate(YaPy,s)=(Some(panSem.Return v),t) ->number v(YaQw n).
Proof.
intros C Packed Raw E;rewrite YaTp in E.
assert(H:checks s(Dec(strlit "r")Yg9 YaRv YaTo) (fun _=>False) (fun v=>number v(YaQw n))).
{ apply Ya84;intros x V;rewrite Packed in V;injection V as<-.
set(entry:=set_var(strlit "r")raw s).
assert(R:eval entry(reg "r")=Some raw)by(cbn[reg eval];unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|].
all:unfold YaTo in Run;match type of Run with evaluate(_,_)=(?rr,_)=>destruct(YPJ _ _ _ _ _ _ _ rr ltac:(first[left;reflexivity|right;eexists;reflexivity])Run)
as(vs&p&ls&sh&ret&z&last&Args&Lookup&Body&Tail&End)end;
rewrite(reduce_args _ _ R)in Args;injection Args as<-;
pose proof(YaTk _ _ YaP7 entry z _ _ n Yhi _ _ _ _ C Raw YaTj Lookup Body)as ->;
set(mid:=set_var(strlit "lt") (ValWord(YP9(n<?Yhi))) (set_locals(locals entry)z))in*;
assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C);
assert(Rm:eval mid(reg "r")=Some raw)by(unfold mid,entry;cbn[reg eval locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity);
assert(LT:eval mid YaTn=Some(ValWord(if n<?Yhi then n2w 0 else n2w 1)))by
(unfold mid;cbn[YaTn reg literal eval locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(n<?Yhi);reflexivity);
exact(YaTr mid raw n CM Rm Raw LT _ _ Tail). }
exact(H _ _ E).
Qed.
Import Qa2E.
Lemma YaTt {F} ops(s t:state 64 F) :YaRP s t ops ->code t=code s.
Proof.
intros Run;pose proof(Run panLang.Skip)as E;rewrite(evaluate_eqn panLang.Skip)in E;
exact(evaluate_code_invariant _ _ _ _ E).
Qed.
Theorem YaTu {F} (s t:state 64 F)a b v:
code s=Yi ->YaRg s a b 0 ->List.length a=8%nat ->List.length b=8%nat ->
Yu7 a<Yhi ->Yu7 b<Yhi ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) ->number v(YaRZ a b).
Proof.
intros C Entry A B Ra Rb E;pose proof(YaRn 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaRZ;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u&Eu&Fu&Rl).
pose proof(YaRp 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z& (_&_&_&Carry&_) &Out&Rh).
assert(Code:code z=Yi)by(rewrite(YaTt _ u z Rh),(YaTt _ s u Rl);exact C).
assert(Calc:YaRq a b=(ds,last))by(unfold YaRq;rewrite L;exact U).
destruct(YaRr a b ds last A B Ra Rb Calc)as(Len&Small&_).
destruct(YaRx z ds last Len Small Out Carry)as(raw&V&Num).
rewrite YaPz in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(YaTs z t raw _ v Code V Num E).
Qed.
End Qa2X.

Module Qa2Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2X Qa2E Qa2K Qa1e.
Definition YaTv(ws:list(word 64)):=List.flat_map(fun w=>[YC8(w2n w);YZd(w2n w)])ws.
Lemma YaTw ws:List.Forall(fun n=>n<base32) (YaTv ws).
Proof.
induction ws as[|w ws IH];[constructor|];cbn[YaTv List.flat_map List.app];constructor;[apply YaQ3|constructor;[apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt w)]|exact IH]].
Qed.
Lemma YaTx ws:Yu7(YaTv ws)=limbs_value ws.
Proof.
induction ws as[|w ws IH];[reflexivity|];change(YC8(w2n w)+base32*(YZd(w2n w)+base32*Yu7(YaTv ws))=w2n w+18446744073709551616*limbs_value ws).
rewrite IH;pose proof(YaQ2(w2n w));unfold base32 in*;lia.
Qed.
Lemma YaTy ds:List.Forall(fun n=>n<base32)ds ->split_digits(List.length ds) (Yu7 ds)=ds.
Proof.
intros H;induction H as[|x ds X H IH];[reflexivity|].
change(YC8(x+base32*Yu7 ds)::split_digits(List.length ds) (YZd(x+base32*Yu7 ds))=x::ds).
replace(base32*Yu7 ds)with(Yu7 ds*base32)by ring.
unfold YC8,YZd;rewrite N.Div0.mod_add,N.mod_small by exact X.
rewrite N.div_add by discriminate;rewrite N.div_small by exact X;exact(f_equal(cons x)IH).
Qed.
Inductive digit_source:=low_limb(key:mlstring)(i:nat)|high_limb(key:mlstring)(i:nat)|zero_limb.
Definition YaTz src:exp 64:=match src with
|low_limb key i=>low32(YQd key(N.of_nat i))
|high_limb key i=>high32(YQd key(N.of_nat i))
|zero_limb=>literal 0 end.
Definition YaU0 key:=List.flat_map(fun i=>[low_limb key i;high_limb key i]) (List.seq 0 4).
Definition YaU1:=["pr";"L";"H";"c";"col";"col2";"dg"]++factors++outputs.
Definition YaU2:=List.combine input_a(YaU0(strlit "a")) ++List.combine input_b(YaU0(strlit "b")) ++List.map(fun k=>(k,zero_limb))YaU1.
Definition YaU3 steps tail:=List.fold_right(fun step body=>Dec(strlit(fst step))One(YaTz(snd step))body)tail steps.
Lemma YaU4:Yh guestFn_fq_mul=YaU3 YaU2 accumulator.
Proof. reflexivity. Qed.
Definition YaU5(a b:list(word 64))src:=match src with
|low_limb key i=>YC8(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0)))
|high_limb key i=>YZd(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0)))
|zero_limb=>0 end.
Fixpoint setup_state {F} a b(steps:list(string*digit_source)) (s:state 64 F):=
match steps with[]=>s| (key,src)::rest=>setup_state a b rest(YYw key(YaU5 a b src)s)end.
Definition field_value {F} (s:state 64 F)key ws:=Yik s key ws.
Lemma YaU6 {F} (s:state 64 F)key a b c d i: (i<4)%nat ->field_value s key[a;b;c;d] ->
eval s(YQd key(N.of_nat i))=Some(ValWord(n2w(w2n(List.nth i[a;b;c;d] (n2w 0))))).
Proof.
intros I V;unfold field_value,Yik in V;cbn[YQd eval];rewrite V.
do 4(destruct i as[|i];[cbn[N.of_nat List.nth];rewrite n2w_w2n;reflexivity|]);lia.
Qed.
Definition YaU7 step:=let '(key,src):=step in
negb(bool_decide(strlit key=strlit "a")) &&negb(bool_decide(strlit key=strlit "b")) &&
match src with low_limb name i|high_limb name i=>(bool_decide(name=strlit "a") ||bool_decide(name=strlit "b")) &&Nat.ltb i 4|zero_limb=>true end.
Lemma YaU8:List.forallb YaU7 YaU2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaU9 {F} steps tail(s:state 64 F)a b c d e f g h(P:panSem.v 64->Prop):
List.forallb YaU7 steps=true ->field_value s(strlit "a") [a;b;c;d] ->field_value s(strlit "b") [e;f;g;h] ->
checks(setup_state[a;b;c;d] [e;f;g;h]steps s)tail(fun _=>True)P ->
checks s(YaU3 steps tail) (fun _=>True)P.
Proof.
revert s;induction steps as[|[key src]steps IH];intros s Safe A B Tail;[exact Tail|].
apply Bool.andb_true_iff in Safe as[Key Safe];unfold YaU7 in Key;apply Bool.andb_true_iff in Key as[Keys Source];apply Bool.andb_true_iff in Keys as[Ka Kb].
assert(NE:forall x y:mlstring,negb(bool_decide(x=y))=true ->x<>y)by(intros x y H ->;unfold bool_decide in H;destruct(decide _);congruence||discriminate).
apply NE in Ka;apply NE in Kb;apply Ya84;intros v V.
assert(Value:eval s(YaTz src)=Some(ValWord(n2w(YaU5[a;b;c;d] [e;f;g;h]src)))).
{ destruct src as[name i|name i|];[| |reflexivity].
all:apply Bool.andb_true_iff in Source as[Names I];apply Nat.ltb_lt in I;apply Bool.orb_true_iff in Names;destruct Names as[N|N];apply bool_decide_spec in N;subst name;cbn[YaTz YaU5].
all:repeat match goal with|- context[if decide ?D then _ else _]=>destruct(decide D);try solve[congruence|exfalso;discriminate]end.
all:first[apply YaQa|apply high_value];[apply YaU6;assumption|exact(w2n_lt _)].
}
change(eval s(YaTz src)=Some v)in V;rewrite Value in V;injection V as<-;apply IH;[exact Safe| | |exact Tail].
all:unfold field_value,Yik in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);cbn[fst]in*;congruence.
Qed.
Fixpoint initialized_by(steps:list(string*digit_source))key:option digit_source:=
match steps with[]=>None| (j,src)::rest=>match initialized_by rest key with Some x=>Some x|None=>if decide(key=j)then Some src else None end end.
Lemma YaUA {F} steps a b(s:state 64 F)key:
FLOOKUP(locals(setup_state a b steps s))(strlit key)=
match initialized_by steps key with Some src=>Some(ValWord(n2w(YaU5 a b src)))|None=>FLOOKUP(locals s)(strlit key)end.
Proof.
revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state initialized_by];rewrite IH;destruct(initialized_by steps key);[reflexivity|].
cbn[YYw set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _), (decide _);congruence.
Qed.
Lemma YaUB {F} steps a b(s:state 64 F)key src:initialized_by steps key=Some src ->
YqL(setup_state a b steps s)key(YaU5 a b src).
Proof. intro E;unfold YqL,Ya;rewrite YaUA,E;reflexivity. Qed.
Lemma YaUC {F} steps a b(s:state 64 F):code(setup_state a b steps s)=code s.
Proof. revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state];rewrite IH;reflexivity. Qed.
Lemma YaUD {F} (s:state 64 F)a b c d e f g h:
let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in
YaRg(setup_state xs ys YaU2 s) (YaTv xs) (YaTv ys)0.
Proof.
intros xs ys;set(st:=setup_state xs ys YaU2 s).
assert(Zero:forall name,List.In name YaRJ ->YqL st name 0).
{ assert(All:List.forallb(fun key=>match initialized_by YaU2 key with Some zero_limb=>true|_=>false end)YaRJ=true)by(vm_compute;reflexivity).
intros name InN;apply List.forallb_forall with(x:=name)in All;[|exact InN].
destruct(initialized_by YaU2 name)as[[k i|k i|]|]eqn:D;try discriminate All;
exact(YaUB YaU2 xs ys s name zero_limb D). }
split;[intros key I;exists 0;apply Zero,I|].
split;[apply Zero;declared|];split;[apply Zero;declared|];split;[apply Zero;declared|];split;[reflexivity|].
assert(Small:forall ds i,List.nth i(YaTv ds)0<base32).
{ intros ds i;destruct(Nat.lt_ge_cases i(List.length(YaTv ds))).
- pose proof(YaTw ds)as Hs;rewrite List.Forall_forall in Hs;apply Hs,List.nth_In;assumption.
- rewrite List.nth_overflow by assumption;reflexivity. }
split;intros i I;split;try apply Small;do 8(destruct i as[|i];[
lazymatch goal with|- YqL _(YHH ?ks ?idx)_=>
let src:=eval vm_compute in(initialized_by YaU2(YHH ks idx))in
lazymatch src with Some ?source=>exact(YaUB YaU2 xs ys s(YHH ks idx)source eq_refl)end end|]);lia.
Qed.
Theorem YaUE {F} (s t:state 64 F)a b c d e f g h v:
let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yi ->
Yik s(strlit "a")xs ->Yik s(strlit "b")ys ->
limbs_value xs<Yhi ->limbs_value ys<Yhi ->
evaluate(Yh guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B X Y E;rewrite YaU4 in E.
set(st:=setup_state xs ys YaU2 s).
assert(Hx:split_digits 8(limbs_value xs)=YaTv xs).
{ rewrite<-YaTx;exact(YaTy _(YaTw xs)). }
assert(Hy:split_digits 8(limbs_value ys)=YaTv ys).
{ rewrite<-YaTx;exact(YaTy _(YaTw ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(YaU9 YaU2 accumulator s a b c d e f g h
(fun ret=>number ret(YaRZ(YaTv xs) (YaTv ys)))YaU8 A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(YaTu st u(YaTv xs) (YaTv ys));[unfold st;rewrite YaUC;exact Code|apply YaUD|reflexivity|reflexivity|rewrite YaTx;exact X|rewrite YaTx;exact Y|exact Run].
Qed.
End Qa2Y.

Module Qa2Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa2W Qa2Y.
Lemma YaUF {F} (s t:state 64 F)fn es ret:
evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->
exists args p ls sh u,extra.OPT_MMAP(eval s)es=Some args/\ lookup_code(code s)fn args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate|];injection E as ->_;exists args,p,ls,sh,u;auto.
Qed.
Definition YaUG n ret:=exists x,represents n 1 x/\ number ret(bn_mul x Y09).
Theorem YaUH {F} (s t:state 64 F)n ret:
code s=Yi ->YoC s(strlit "a")n ->0<n ->
evaluate(Yh guestFn_fq_inv,s)=(Some(panSem.Return ret),t) ->YaUG n ret.
Proof.
intros C(av&A&An)Pos Run.
let form:=eval cbv[Yh guestFn_fq_inv body]in(Yh guestFn_fq_inv)in
lazymatch form with DecCall ?key ?shape ?fn ?es ?tail=>destruct(YPJ s t key shape fn es tail _(or_intror(ex_intro _ ret eq_refl))Run)
as(args&p&ls&sh&inv&u&last&Args&Look&Inv&Tail&_)end.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "modinv_bin")=Some([(strlit "a",Yg9);(strlit "m",Yg9)],(inverse_body,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Inv with evaluate(_,?entry)=_=>pose proof(YaTg entry u n inv C)as H end.
destruct H as(x&X&Rep);[exists av;split;[|exact An]|exists(quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665));split;[|do 4 eexists;split;reflexivity]|exact Pos|exact Inv|].
1,2:cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
exists x;split;[exact Rep|].
lazymatch type of Tail with evaluate(panLang.Call None ?fn ?es,?st)=_=>set(mid:=st)in*;destruct(YaUF mid last fn es ret Tail)
as(vs&q&bindings&shape&done_&Vs&Found&Mul)end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inv)C).
cbn[extra.OPT_MMAP eval mid set_var set_locals locals]in Vs;rewrite FLOOKUP_UPDATE in Vs;injection Vs as<-.
assert(Dm:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_mul,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Found;rewrite Cm,Dm in Found;destruct(_&&_)%bool;[injection Found as<- <- <-|discriminate Found].
destruct X as(a&b&c&d& -> & <-).
lazymatch type of Mul with evaluate(_,?entry)=_=>eapply(YaUE entry done_ a b c d(n2w 12812017116984455391) (n2w 7129779742913871286) (n2w 17257524443456604923) (n2w 2377177743836652868))end;[exact Cm| | |exact(proj1 Rep)|vm_compute;reflexivity|exact Mul].
all:unfold Yik;cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary YaUI n ret top:YaUG n ret ->top<Yhi ->n<Yhi ->
exists inverse,number ret inverse/\ inverse<Yhi/\ bn_mul(bn_mul top inverse)n=top.
Proof.
intros(x& (Bound&Eq) &Value)T Nn;exists(bn_mul x Y09);split;[exact Value|split].
- exact(proj1(YaS7 x Y09 Bound ltac:(vm_compute;reflexivity))).
- exact(YaSA top n x T Nn Bound ltac:(rewrite N.mul_comm;exact Eq)).
Qed.
End Qa2Z.

Module Qa2a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y.
Definition Yvm {F} (s:state 64 F)base slot n:=
exists a b c d,limbs_value[a;b;c;d]=n/\ Ytr s base slot 0=panSem.Word a/\
Ytr s base slot 1=panSem.Word b/\ Ytr s base slot 2=panSem.Word c/\ Ytr s base slot 3=panSem.Word d.
Lemma YaUJ {F} (s:state 64 F)addr base slot n v:
eval s addr=Some(ValWord(base+n2w(32*slot))%w) ->Yvm s base slot n ->
eval s(panLang.Load Yg9 addr)=Some v ->number v n.
Proof.
intros A(a&b&c&d&Num&M0&M1&M2&M3)E;cbn[eval]in E;rewrite A in E;destruct(is_wf_shape _ _)in E;[|discriminate E].
cbn[ValWord Yg9 mem_load mem_load_f]in E.
repeat match type of E with context[classical_dec ?P]=>destruct(classical_dec P)in E;[|discriminate E]end.
unfold Ytr in*.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in E.
repeat rewrite<-WORD_ADD_ASSOC in E;repeat rewrite word_add_n2w in E.
rewrite N.add_0_r in M0;rewrite M0 in E.
change(8*1)with 8 in M1;change(8*2)with 16 in M2;change(8*3)with 24 in M3.
change(8+8)with 16 in E;change(8+16)with 24 in E;rewrite M1,M2,M3 in E;injection E as<-;exists a,b,c,d;auto.
Qed.
Lemma YaUK {F} (s t:state 64 F)q b p l shape v av bv:
number av q ->number bv b ->q<Yhi ->b<Yhi ->code s=Yi ->
lookup_code(code s) (strlit "fq_mul") [av;bv]=Some(p,(l,shape)) ->
evaluate(p,set_locals l(dec_clock s))=(Some(panSem.Return v),t) ->
number v(bn_mul q b).
Proof.
intros(a&b0&c&d& -> & <-) (e&f&g&h& -> & <-)Q B C L E.
assert(D:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_mul,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply(YaUE(set_locals _(dec_clock s))t a b0 c d e f g h v C);[| |exact Q|exact B|exact E];reflexivity.
Qed.

Lemma Y0a {F} (s t:state 64 F)base i n:
memory t=memory s ->Yvm s base i n ->Yvm t base i n.
Proof. unfold Yvm,Ytr;intros ->;auto. Qed.

Theorem YaUL {F} (s t:state 64 F)dst src shift i quotient lead top:
code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->
Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
YoC s(strlit "q")quotient ->Yvm s src i lead ->Yvm s dst(shift+i)top ->
quotient<Yhi ->lead<Yhi ->bn_mul quotient lead=top ->shift+i<13 ->
evaluate(snd YJE,s)=(None,t) ->
forall j k,j<13 ->k<4 ->Ytr t dst j k=
if j=?shift+i then panSem.Word(n2w 0)else Ytr s dst j k.
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Lb Product Bound Run.
destruct(YdU _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUJ s YaTR src i lead bi);[|exact Lead|exact Read].
unfold YaTR;rewrite(Yus _ _ _ _ _ 32 B I);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YaUK sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr;rewrite Product in Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(YdU _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUJ sp YaTZ dst(shift+i)top ai(YaTd sp dst shift i Da Ss Ii));[apply(Y0a s);assumption|exact Ai]. }
assert(Post:forall j k,j<13 ->k<4 ->Ytr fin dst j k=
if j=?shift+i then panSem.Word(n2w 0)else Ytr sa dst j k).
{ apply(YaTe sa fin top dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | | | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii. }
intros j k J K;specialize(Post j k J K);unfold Ytr in*;cbn[YcQ set_locals memory sa sp set_var]in*;rewrite Memory in Post;exact Post.
Qed.
End Qa2a.

Module Qa2b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY.
Lemma YaUM {F} (s t:state 64 F)key f es params body sh:
FLOOKUP(code s)f=Some(params,(body,sh)) ->
evaluate(panLang.Call(Some(Some(Local,key),None))f es,s)=(None,t) ->
exists v,FLOOKUP(locals t)key=Some v/\ shape_of v=sh.
Proof.
intros D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];unfold lookup_code in E;rewrite D in E;destruct(_&&_)%bool;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u];try destruct r;try discriminate E.
destruct(bool_decide _)eqn:Sh;cbn[negb]in E;[|discriminate];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
exists v;split;[cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|apply bool_decide_spec in Sh;exact Sh].
Qed.
Definition YaUN(base addr:word 64)j:=
forall k,k<4 ->addr<>(base+n2w(32*j+8*k))%w.
Lemma YaUO {F} (s t:state 64 F)base shift i:
code s=Yi ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
evaluate(YaTc,s)=(None,t) ->forall addr,YaUN base addr(shift+i) ->memory t addr=memory s addr.
Proof.
intros C A S I E addr Out.
destruct(Ya4 _ _ _ _ E)as(mid&Sub&Rest);destruct(Ya4 _ _ _ _ Rest)as(z&Store&Inc).
assert(D:FLOOKUP(code s) (strlit "fq_sub")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_sub,Yg9)))by(rewrite C;vm_compute;reflexivity).
destruct(YaUM _ _ _ _ _ _ _ _ D Sub)as(v&Val&Shape).
destruct(YIP v Shape)as(a&b&c&d& ->).
destruct(YaMX _ _ _ _ _ Sub)as(args&p&ls&sh&ret&done_&Args&Look&R&Loc).
assert(At:eval mid YaTZ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTd;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YSG F(arithmetic_function 2) (Yta 2)YaTa ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@Yf5 F _ Yg5 YaTb eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
rewrite End,(YaSu mid z YaTZ(Var Local(strlit "ai"))base _ a b c d At Val Store addr),Frame.
cbn[limb_writes written_value].
set(j:=shift+i)in*.
assert(O0:addr<>(base+n2w(32*j))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite<-N.add_assoc;repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.
Theorem YaUP {F} (s t:state 64 F)base shift i:
code s=Yi ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
evaluate(snd YJE,s)=(None,t) ->forall addr,YaUN base addr(shift+i) ->memory t addr=memory s addr.
Proof.
intros C A Sh I E addr Out;destruct(YdU _ _ _ _ _ _ E)as(bi&u&Read&Bind& ->).
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&shape&prod&z&last&Vs&Look&Mul&Decl& ->).
destruct(YdU _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
assert(Memory:memory z=memory s).
{ change(code s)with(code(set_var(strlit "bi")bi s))in C;rewrite C in Look.
exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock(set_var(strlit "bi")bi s)))z _ C Mul)). }
lazymatch type of Write with evaluate(_,?st)=_=>set(sa:=st)in*end.
assert(Fmem:=YaUO sa fin base shift i(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Args:Ya sa(strlit "a")base/\ Ya sa(strlit "s") (n2w shift) /\ Ya sa(strlit "i") (n2w i)).
{ unfold sa,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Da&Ds&Di);specialize(Fmem Da Ds Di Write addr Out).
change(memory fin addr=memory s addr);change(memory fin addr=memory z addr)in Fmem;rewrite Memory in Fmem;exact Fmem.
Qed.
End Qa2b.

Module QcK.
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
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR.
Definition YaUQ {F} (s:state 64 F)fp:=
exists hp sp,YaL s hp fp sp/\ YbI hp fp sp.
Lemma YaUR {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->evaluate(snd Ylq,s)=(None,t) ->YaUQ t fp.
Proof.
intros(M&P&O&Top&Md&Ch&Own&Kind)Run.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Room:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Size)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)
as(next&m&_&Pt&Ot&_);exists next,sp;auto.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w& [= <-] & ->);exists hp,sp;auto.
+destruct f as[|slot].
*destruct(YaG4 s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md ltac:(lia)Cap Ch Run)
as(prev&_&_&_&Pt&Ot&_);exists(Yab hp(n2w 56)),sp;exact(conj Pt Ot).
*destruct(proj1 Own)as(br&Br&Safe).
destruct(YaFw s t hp fp sp scratchEnd br root child slot fs(w2n sp-w2n fp)
M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(top&frames&mode&_&_&Pt&_);exists hp,sp;auto.
- destruct(YaHh s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &m&_&Pt&Ot&_).
exists next,sp';auto.
Qed.

Fixpoint falls_through(p:prog 64) :bool:=
match p with Dec _ _ _ q|DecCall _ _ _ _ q=>falls_through q
|Seq x y|If _ x y=>falls_through x&&falls_through y
|panLang.Call(Some(_,None))_ _|panLang.Skip=>true
|_=>ordinary_code p end.
Lemma Yio {F} p:falls_through p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[falls_through];intros H st t r E;try solve[exact(YaBd _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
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
Lemma YaUS {F} (s t:state 64 F)r:evaluate(snd Ylq,s)=(r,t) ->YaBc r.
Proof. apply Yio;vm_compute;reflexivity. Qed.

Import Qiw.
Lemma witness_scan_frame {F} rank(s:state 64 F)fp:
Y4l s rank ->YaUQ s fp ->forall r t,
evaluate(witness_scan,s)=(r,t) ->successful r ->r=None/\ YaUQ t fp.
Proof.
revert s;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s ranked frame r t E good.
destruct ranked as[(-> &stop)|(hp&fp' &sp&root&fs&mode&config& ->)].
- rewrite(YaAB s stop)in E;injection E as<- <-;auto.
- assert(same:fp'=fp).
{ destruct frame as(h&sp0& (_&Fp&_) &_).
destruct config as(_& (_&Fp' &_) &_);rewrite Fp in Fp';injection Fp' as ->;reflexivity. }
subst fp'. unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst Ylq))as[[[v]| | ]|];try solve[injection E as<- _;contradiction].
destruct(bool_decide _);[injection E as<- <-;auto|].
destruct(clock s=?0);[injection E as<- _;contradiction|].
destruct(evaluate(snd Ylq,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUS _ _ _ B)as exit;destruct res;try contradiction;injection E as<- _;contradiction.
+destruct(YaHz(dec_clock s)u hp fp sp root fs mode config B)as(n&lt&next).
exact(IH n lt u next(YaUR(dec_clock s)u hp fp sp root fs mode config B)r t E good).
Qed.

Definition YaUT {F} (s:state 64 F)p fp:=forall v t,
evaluate(p,s)=(Some(panSem.Return v),t) ->YaUQ t fp.
Lemma YaUU {F} p(s:state 64 F)fp:
after_declarations s p(fun u=>YaUT u(drop_declarations p)fp) ->YaUT s p fp.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg&u&V&run& ->).
exact(IH p _(H _ V)v u run).
Qed.
Theorem YaUV {F} (s:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
YaUT s(Yh guestFn__decode_witness_node_body)fp.
Proof.
intros M P O;apply YaUU.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YaUT.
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
assert(start:YaUQ entry fp)by(exists hp,sp;split;assumption).
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as eq _;subst res;destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(bad&_);discriminate bad.
- destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(_&done).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact done.
Qed.
End QcK.

Module Qa2c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU.
Definition YaUW:=While(fst YJE) (snd YJE).
Lemma YaUX {F} (s:state 64 F)n i:
Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w i) ->n<13 ->i<=13 ->
eval s(fst YJE)=Some(ValWord(if i<=?n then n2w 1 else n2w 0)).
Proof.
intros D I N B;change(fst YJE)with(@Cmp 64 NotLower(Var Local(strlit "db")) (Var Local(strlit "i"))).
cbn[eval];rewrite D,I;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.ltb_spec n i),(N.leb_spec i n);try lia;reflexivity.
Qed.
Lemma YaUY {F} n(P:N->state 64 F->Prop) :
n<13 ->
(forall i(s t:state 64 F),i<=n ->Ya s(strlit "i") (n2w i) ->P i s ->evaluate(snd YJE,dec_clock s)=(None,t) ->P(i+1)t) ->
forall(s t:state 64 F)i r,
Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w i) ->i<=n+1 ->P i s ->
(r=None \/exists v,r=Some(panSem.Return v)) ->evaluate(YaUW,s)=(r,t) ->
r=None/\ P(n+1)t.
Proof.
intros Cap Step s;remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K t i r D I B Inv Good E;unfold YaUW in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaUX _ _ _ D I Cap ltac:(lia))in E.
destruct(N.leb_spec i n)as[Active|Over];[|change((None,s)=(r,t))in E;injection E as<- <-;replace(n+1)with i by lia;auto].
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Zero;[destruct Good as[->|[rv ->]];discriminate E|apply N.eqb_neq in Zero].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YJE,dec_clock s))as[out u]eqn:Body.
pose proof(Yio(snd YJE)eq_refl(dec_clock s)u out Body)as Flow.
destruct out as[exit|];[destruct exit;try contradiction;destruct Good as[->|[rv ->]];discriminate E|].
assert(Next:Ya u(strlit "i") (n2w(i+1))).
{ pose proof(YhS(strlit "i") (snd YJE)1 eq_refl(dec_clock s) (n2w i)I)as Nxt;rewrite Body in Nxt;rewrite<-word_add_n2w;exact Nxt. }
assert(Db:Ya u(strlit "db") (n2w n)).
{ unfold Ya;rewrite(Ybk(strlit "db") (snd YJE)eq_refl _ _ _ Body Logic.I);exact D. }
pose proof(evaluate_clock _ _ _ _ Body)as Time;cbn[clock dec_clock set_clock]in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(i+1)r Db Next ltac:(lia) (Step _ _ _ Active I Inv Body)Good E).
Qed.

Lemma YaUZ {F} n(P:N->state 64 F->Prop) (s t:state 64 F)ret:
n<13 ->Ya s(strlit "db") (n2w n) ->P 0(set_var(strlit "i")(ValWord(n2w 0))s) ->
(forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->
evaluate(snd YJE,dec_clock u)=(None,v) ->P(i+1)v) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
exists last,P(n+1)last/\ memory t=memory last.
Proof.
intros Cap Db Start Step E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin&V&Body& ->);injection V as<-.
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
lazymatch type of Body with context[evaluate(?p,?u)]=>change(evaluate(p,u))with(evaluate(YaUW,entry))in Body end.
destruct(evaluate(YaUW,entry))as[r last]eqn:L.
assert(Good:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Body as ->_;eauto|auto]. }
assert(D:Ya entry(strlit "db") (n2w n) /\ Ya entry(strlit "i") (n2w 0)).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct D as[D I];destruct(YaUY n P Cap Step entry last 0 r D I ltac:(lia)Start Good L)as[->Post].
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;destruct(_<=?_)in Body;[injection Body as<- <-|discriminate Body].
exists last;auto.
Qed.
End Qa2c.

Module Qa2d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ.
Lemma YaUa base j k slot:j<13 ->k<4 ->slot<13 ->j<>slot ->
YaUN base(base+n2w(32*j+8*k))%w slot.
Proof.
intros J K B Diff l L Eq;apply Ydn in Eq;try(change(dimword 64)with 18446744073709551616);lia.
Qed.
Definition Yz9(dst src:word 64) :=
forall i j k,i<13 ->j<13 ->k<4 ->YaUN dst(src+n2w(32*j+8*k))%w i.
Lemma YaUb dst src:
w2n dst+416<=dimword 64 ->w2n src+416<=dimword 64 ->
(w2n dst+416<=w2n src \/w2n src+416<=w2n dst) ->Yz9 dst src.
Proof.
intros D S Gap i j k I J K l L Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Lemma YaUc {F} (s t:state 64 F)base i n:
(forall k,k<4 ->Ytr t base i k=Ytr s base i k) ->
Yvm s base i n ->Yvm t base i n.
Proof.
intros T(a&b&c&d&V&A&B&C&D);exists a,b,c,d;rewrite !T by lia;auto.
Qed.
Definition division_args {F} (s:state 64 F)dst src shift q:=
code s=Yi/\ Ya s(strlit "a")dst/\ Ya s(strlit "b")src/\
Ya s(strlit "s") (n2w shift) /\ YoC s(strlit "q")q.
Lemma YaUd {F} (s t:state 64 F)dst src shift q:
division_args s dst src shift q ->evaluate(snd YJE,dec_clock s)=(None,t) ->
division_args t dst src shift q.
Proof.
intros(C&A&B&Sh&v&Q&V)E;unfold division_args.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
unfold Ya;split;[rewrite(Ybk(strlit "a") (snd YJE)eq_refl _ _ _ E Logic.I);exact A|].
split;[rewrite(Ybk(strlit "b") (snd YJE)eq_refl _ _ _ E Logic.I);exact B|].
split;[rewrite(Ybk(strlit "s") (snd YJE)eq_refl _ _ _ E Logic.I);exact Sh|].
exists v;split;[rewrite(Ybk(strlit "q") (snd YJE)eq_refl _ _ _ E Logic.I);exact Q|exact V].
Qed.
Definition YaUe {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=
division_args s dst src shift q/\ Yvm s src n lead/\
(if i<=?n then Yvm s dst(shift+n)top else
forall k,k<4 ->Ytr s dst(shift+n)k=panSem.Word(n2w 0)) /\
forall j k,shift+n<j<13 ->k<4 ->Ytr s dst j k=Ytr orig dst j k.
Lemma YaUf {F} (orig s t:state 64 F)dst src shift n q lead top i:
shift+n<13 ->Yz9 dst src ->q<Yhi ->lead<Yhi ->bn_mul q lead=top ->
i<=n ->Ya s(strlit "i") (n2w i) ->YaUe orig dst src shift n q lead top i s ->
evaluate(snd YJE,dec_clock s)=(None,t) ->YaUe orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q L Product Active I(Args&Src&Top&High)Run.
pose proof(YaUd _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C&A&B&Sh&Qn).
pose proof(YaUP(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YaUc s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+destruct(N.leb_spec(i+1)n)as[Earlier|Last].
*apply(YaUc s);[intros k K;apply Frame,YaUa;lia|exact Top].
*assert(i=n)by lia;subst i;intros k K.
pose proof(YaUL(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q L Product Cap Run(shift+n)k Cap K)as Z.
rewrite N.eqb_refl in Z;exact Z.
+intros j k J K;rewrite<- (High j k J K);apply Frame,YaUa;lia.
Qed.
Theorem YaUg {F} (s t:state 64 F)dst src shift n q lead top ret:
division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->
Yvm s src n lead ->Yvm s dst(shift+n)top ->shift+n<13 ->Yz9 dst src ->
q<Yhi ->lead<Yhi ->bn_mul q lead=top ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
(forall k,k<4 ->Ytr t dst(shift+n)k=panSem.Word(n2w 0)) /\
(forall j k,shift+n<j<13 ->k<4 ->Ytr t dst j k=Ytr s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q L Product E.
set(P:=YaUe s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YaUe;destruct Args as(C&A&B&Sh&v&V&Val).
split;[unfold division_args,Ya,YoC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YaUZ n P s t ret ltac:(lia)D Start
(fun i u v=>YaUf s u v dst src shift n q lead top i Cap Disjoint Q L Product)E)as(last&Post&Mem).
destruct Post as(_&_&Zero&High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
unfold Ytr in*;rewrite Mem;auto.
Qed.
End Qa2d.

Module Qa2e.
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
Import QT QN QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c Qa28 Qdl Qmk.
Local Opaque evaluate.
Definition zero_parts:=match YaPj with Dec _ _ _(Seq(While g b)_)=>(g,b)|_=>(Const(n2w 0),panLang.Skip)end.
Definition YaUh(bs:list(word 64)) :word 64:=
if List.forallb(fun w=>bool_decide(w=n2w 0))bs then n2w 1 else n2w 0.
Lemma YaUi {F} (s:state 64 F)p i byte:
Ya s(strlit "p")p ->Ya s YB0 i ->prefix_byte s(p+i)%w byte ->
evaluate(snd zero_parts,s)=
if decide(byte=n2w 0)then(None,set_var YB0(ValWord(YaB6 i))s)
else(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros P I(raw&Read& ->).
set(byte:=w2w raw:word 64).
set(e:=LoadByte(Op Add[Var Local(strlit "p");Var Local YB0]):exp 64).
assert(A:eval s e=Some(ValWord byte)).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YB0])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord byte));rewrite(Ya7q _ _ _ _ _ P I);cbn[ValWord];rewrite Read;reflexivity. }
change(snd zero_parts)with(Seq(If(Cmp NotEqual e(Const(n2w 0))) (panLang.Return(Const(n2w 0)))panLang.Skip) (Assign Local YB0(QU.increment YB0(n2w 1)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord(if decide(byte=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold e;rewrite A;cbn[word_cmp ValWord];unfold bool_decide;repeat destruct(decide _);congruence||reflexivity. }
rewrite G;fold byte;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body];change(eval _(QU.increment YB0(n2w 1)))with(eval s(QU.increment YB0(n2w 1)));rewrite(QU.Ybd _ _ _ _ I),(YaQP s _ _ _ I);reflexivity.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YaUj {F} bs(s:state 64 F)p i n:
Ya s(strlit "p")p ->Ya s YB0 i ->Ya s(strlit "n")n ->
w2n i+N.of_nat(List.length bs)=w2n n ->length_bytes s p i bs ->
checks s(While(fst zero_parts) (snd zero_parts))
(fun _=>YaUh bs=n2w 1) (fun v=>v=ValWord(YaUh bs)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes r t E;
change(fst zero_parts)with(Cmp Lower(Var Local YB0) (Var Local(strlit "n")):exp 64)in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local YB0) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(D:(w2n i<? w2n n)=false)by(apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change((None,s)=(r,t))in E;injection E as<- <-;reflexivity.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUi(dec_clock s)p i b P I Byte)in E.
unfold YaUh;cbn[List.forallb];unfold bool_decide;destruct(decide(b=n2w 0))as[Z|NZ];cbn[andb].
+set(u:=set_var YB0(ValWord(YaB6 i)) (dec_clock s))in*.
eapply(IH u(YaB6 i));[| | | | |exact E].
*unfold u,Ya,YB0;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YB0;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB6,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB7 s);[reflexivity|reflexivity|reflexivity|exact Rest].
+injection E as<- <-;reflexivity.
Qed.
Theorem YaUk {F} (s t:state 64 F)p n bs v:
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
N.of_nat(List.length bs)=w2n n ->length_bytes s p(n2w 0)bs ->
evaluate(YaPj,s)=(Some(panSem.Return v),t) ->v=ValWord(YaUh bs).
Proof.
intros P L Width Bytes E.
assert(H:checks s YaPj(fun _=>False) (fun x=>x=ValWord(YaUh bs))).
{ apply Ya84;intros i[= <-];apply Ya7z.
set(st:=set_var YB0(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YB0(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YB0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(YaUj bs st p(n2w 0)n P' I L' Width(YaB7 s st _ _ _ eq_refl eq_refl eq_refl Bytes)r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];apply Ya83;intros x[= <-];rewrite Post;reflexivity. }
exact(H _ _ E).
Qed.
End Qa2e.

Module Qa2f.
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
Import QT QN QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c Qa28 Qdl Qmk Qa22 Qa2e Qhm Qig Qag QcD.
Local Opaque evaluate Yi.
Definition YaUl {F} (s:state 64 F)base index bytes:=
N.of_nat(List.length bytes)=32/\ length_bytes s(Ygp base index 32) (n2w 0)bytes.
Lemma YaUm:FLOOKUP Yi(strlit "is_zero_bytes")=
Some([(strlit "p",One);(strlit "n",One)],(YaPj,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YaUn {F}:@Y3z F YaPC.
Proof.
apply(@Yf5 F(grant(strlit "is_zero_bytes")no_reads)).
- apply Ya8k;[apply Yg5|];apply(Ya8j no_reads _ _ _ _ YaUm Yg5);reflexivity.
- reflexivity.
Qed.
Lemma YaUo {F} (s t:state 64 F)p i bs r:
code s=Yi ->Ya s(strlit "a")p ->Ya s Y9e i ->
YaUl s p i bs ->r=None \/ (exists v,r=Some(panSem.Return v)) ->
evaluate(YaPB,s)=(r,t) ->
r=if decide(YaUh bs=n2w 0)then Some(panSem.Return(ValWord i))else None.
Proof.
intros C A I[Width Bytes]Good E.
unfold YaPB in E;cbn[Yh guestFn_fq_poly_deg body]in E.
destruct(YPJ _ _ _ _ _ _ _ _ Good E)as(args&pc&ls&sh&ret&u&last&Args&Lookup&Call&Tail&End).
change(extra.OPT_MMAP(eval s) [indexed_address(strlit "a")Y9e 32;Const(n2w 32)]=Some args)in Args;
cbn[extra.OPT_MMAP]in Args;rewrite(Yus _ _ _ _ _ 32 A I)in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,YaUm in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- <- <-.
match type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ptr:Ya entry(strlit "p") (Ygp p i 32) /\ Ya entry(strlit "n") (n2w 32)).
{ unfold Ya,entry;change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord(Ygp p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "p")=Some(ValWord(Ygp p i 32)) /\ FLOOKUP(FEMPTY|+ (strlit "p",ValWord(Ygp p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite !FLOOKUP_UPDATE;auto. }
destruct Ptr as[P Nn];pose proof(YaUk entry u _ _ bs _ P Nn Width(YaB7 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)Call)as ->.
set(st:=set_var(strlit "z") (ValWord(YaUh bs)) (set_locals(locals s)u))in*.
assert(Z:Ya st(strlit "z") (YaUh bs))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ii:Ya st Y9e i)by(unfold st,Ya,Y9e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
assert(G:eval st(Cmp Equal(Var Local(strlit "z")) (Const(n2w 0)))=Some(ValWord(if decide(YaUh bs=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Z;cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);reflexivity. }
rewrite G in Tail;destruct(decide _)in*.
- change(evaluate(panLang.Return(Var Local Y9e),st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Ii in Tail;injection Tail as<- _;reflexivity.
- change(evaluate(panLang.Skip,st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
Qed.
End Qa2f.

Module Qa2g.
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
Import QT QN QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c Qa28 Qdl Qmk Qa22 Qa2e Qhm Qig Qag QcD Qa2f QdY QGc Qx3 Qi0 QaP.
Local Opaque evaluate Yi.
 
Fixpoint coefficient_view {F} (s:state 64 F)p(count:word 64) (cs:list(list(word 64))) :=
match cs with[]=>True|bs::rest=>let i:=(count-n2w 1)%w in YaUl s p i bs/\ coefficient_view s p i rest end.
Fixpoint first_nonzero(count:word 64) (cs:list(list(word 64))) :option(word 64) :=
match cs with[]=>None|bs::rest=>let i:=(count-n2w 1)%w in
if decide(YaUh bs=n2w 0)then Some i else first_nonzero i rest end.
Lemma YaUp {F} (s t:state 64 F)base cs:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
forall w,coefficient_view s base w cs ->coefficient_view t base w cs.
Proof.
intros M D B;induction cs as[|b cs IH];intros w H;[exact I|];destruct H as[[Width Bytes]Tail];split.
- split;[exact Width|eapply YaB7;eassumption].
- apply IH,Tail.
Qed.
Lemma YaUq {F} (s t:state 64 F)p w bs r:
code s=Yi ->Ya s(strlit "a")p ->Ya s Y9e w ->
YaUl s p(w-n2w 1)%w bs ->r=None \/ (exists v,r=Some(panSem.Return v)) ->
evaluate(YaPC,s)=(r,t) ->
r=if decide(YaUh bs=n2w 0)then Some(panSem.Return(ValWord(w-n2w 1)%w))else None.
Proof.
intros C A W[Width Bytes]Good E;unfold YaPC in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(YwU _))in E.
cbn[YwU evaluate_body]in E.
assert(V:eval s(Op Sub[Var Local Y9e;Const(n2w 1)])=Some(ValWord(w-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite W;reflexivity).
rewrite V,(YaQP _ _ _ _ W)in E.
set(mid:=set_var Y9e(ValWord(w-n2w 1)%w)s);change(evaluate(YaPB,mid)=(r,t))in E.
eapply(YaUo mid t p _ bs r C);[| | |exact Good|exact E].
- unfold mid,Ya,Y9e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Width|eapply(YaB7 s);[reflexivity|reflexivity|reflexivity|exact Bytes]].
Qed.
Lemma YaUr {F} cs(s:state 64 F)p w:
code s=Yi ->Ya s(strlit "a")p ->Ya s Y9e w ->
N.of_nat(List.length cs)=w2n w ->coefficient_view s p w cs ->
checks s YaPD(fun _=>first_nonzero w cs=None) (fun v=>exists d,first_nonzero w cs=Some d/\ v=ValWord d).
Proof.
revert s w;induction cs as[|b cs IH];intros s w C A W Len View r t E;
unfold YaPD in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(positive_guard Y9e)=Some(ValWord(if 0<? w2n w then n2w 1 else n2w 0)))by
(cbn[positive_guard eval];rewrite W;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(B:(0<? w2n w)=false)by(apply N.ltb_ge;cbn in Len;lia).
rewrite B in E;change((None,s)=(r,t))in E;injection E as<- <-;reflexivity.
- change(N.of_nat(Datatypes.S(List.length cs))=w2n w)in Len;rewrite Nat2N.inj_succ in Len.
assert(B:(0<? w2n w)=true)by(apply N.ltb_lt;lia);rewrite B in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaPC,dec_clock s))as[out u]eqn:Step;destruct View as[[Width Bytes]Rest].
assert(Byte:YaUl(dec_clock s)p(w-n2w 1)%w b)by(split;[exact Width|exact(YaB7 s(dec_clock s)_ _ _ eq_refl eq_refl eq_refl Bytes)]).
destruct out as[exit|];[destruct exit|];try solve[injection E as<- <-;exact Logic.I].
+exfalso;exact(break_free_sound YaPC eq_refl _ _ Step).
+exfalso;pose proof(YhS(strlit "a")YaPC 0 eq_refl(dec_clock s)p A)as K;rewrite Step in K;exact K.
+injection E as<- <-;pose proof(YaUq(dec_clock s)u p w b _ C A W Byte(or_intror(ex_intro _ _ eq_refl))Step)as H;
cbn[first_nonzero];destruct(decide _)in*;[injection H as ->;eexists;auto|discriminate H].
+pose proof(YaUq(dec_clock s)u p w b _ C A W Byte(or_introl eq_refl)Step)as H;
cbn[first_nonzero];destruct(decide _)in*;[discriminate H|].
pose proof(YaUn(dec_clock s)u _ C Step)as Mem;apply(f_equal fst)in Mem.
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Endian&_).
refine(IH u(w-n2w 1)%w _ _ _ _ _ r t _);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)| | | | |exact E].
*unfold Ya;rewrite(Ybk(strlit "a")YaPC eq_refl _ _ _ Step I);exact A.
*exact(YaKM Y9e YaPB(dec_clock s)u w _ W eq_refl Step I).
*rewrite word_sub_w2n;[change(N.of_nat(List.length cs)=w2n w-1);lia|rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n w);lia].
*exact(YaUp s u p cs Mem Dom Endian _ Rest).
Qed.
Definition YaUs(d:option(word 64)):=match d with Some w=>w|None=>(n2w 0-n2w 1)%w end.
Theorem YaUt {F} (s t:state 64 F)p w cs v:
code s=Yi ->Ya s(strlit "a")p ->Ya s(strlit "n")w ->
N.of_nat(List.length cs)=w2n w ->coefficient_view s p w cs ->
evaluate(Yh guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
v=ValWord(YaUs(first_nonzero w cs)).
Proof.
intros C A W Len View E.
assert(H:checks s(Yh guestFn_fq_poly_deg) (fun _=>False) (fun v=>v=ValWord(YaUs(first_nonzero w cs)))).
{ apply Ya84;intros x Init;cbn[eval]in Init;rewrite W in Init;injection Init as<-.
apply Ya7z;set(st:=set_var Y9e(ValWord w)s).
assert(V:Ya st(strlit "a")p/\ Ya st Y9e w)by(unfold st,Ya,Y9e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct V as[P I];intros r u R;pose proof(YaUr cs st p w C P I Len(YaUp s st p cs eq_refl eq_refl eq_refl _ View)r u R)as Post.
destruct r as[res|];[destruct res;try exact Logic.I;destruct Post as(d&D& ->);rewrite D;reflexivity|].
apply Ya83;intros z[= <-];rewrite Post;reflexivity. }
exact(H _ _ E).
Qed.
End Qa2g.

Module Qa2h.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ.
Definition YaUu:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Definition YaUv:exp 64:=panLang.RStruct[panLang.Const(n2w 4332616871279656263);panLang.Const(n2w 10917124144477883021);panLang.Const(n2w 13281191951274694749);panLang.Const(n2w 3486998266802970665)].
Lemma YaUw:number YaUu Yhi.
Proof. do 4 eexists;split;reflexivity. Qed.
Definition YaUx:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");YaUv]:prog 64.
Lemma YaUy {F} (s t:state 64 F)d v:code s=Yi ->YoC s(strlit "d")d ->
evaluate(Seq YaUx(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->
number v((d+Yhi)mod YTx).
Proof.
intros C(dv&D&Num)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaUx,s))as[[res|]u]eqn:Step.
- injection E as ->_;exfalso;exact(YaMZ _ _ _ _ _ _ Step).
- destruct(YaMX _ _ _ _ _ Step)as(args&p&ls&sh&w&z&A&L&Run&Slots).
cbn[extra.OPT_MMAP eval YaUv]in A;rewrite D in A;injection A as<-.
set(st:=set_var(strlit "m")YaUu s).
pose proof(@YaS1 F st(strlit "d") (strlit "m")d Yhi[dv;YaUu]p ls sh w z C)as H.
assert(Out:number w((d+Yhi)mod YTx)).
{ apply H;[exists dv;split;[|exact Num]|exists YaUu;split;[|exact YaUw]| |exact L|].
1,2:unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
- unfold st;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,D;reflexivity.
- unfold st;exact Run. }
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Slots,FLOOKUP_UPDATE in E.
change((if size_of_sh_with_ctxt(structs u)(shape_of w)<=?32 then(Some(panSem.Return w),empty_locals u)else(Some Error,u))=(Some(panSem.Return v),t))in E.
destruct(size_of_sh_with_ctxt(structs u)(shape_of w)<=?32);[injection E as ->_;exact Out|discriminate E].
Qed.
Theorem YaUz {F} (s t:state 64 F)x y v:
code s=Yi ->YoC s(strlit "a")x ->YoC s(strlit "b")y ->
x<Yhi ->y<Yhi ->evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v(Y12 x y Yhi).
Proof.
intros C X Y Xb Yb E;unfold Y12;destruct(N.ltb_spec x y)as[Lt|Ge];[|exact(YaSr s t x y v C X Y Ge E)].
cbn[Yh guestFn_fq_sub body]in E.
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP7 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
rewrite(proj2(N.ltb_lt _ _)Lt)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(YP9 true)) (set_locals(locals s)u))in*.
assert(Xm:YoC mid(strlit "a")x/\ YoC mid(strlit "b")y).
{ unfold mid,YoC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm&Ym).
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaRz F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in*.
assert(Cst:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:YoC st(strlit "d") (YaRy x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(n2w 1)))by(unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If guard YaUx panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
rewrite<-(YaSB x y Yhi Lt Yb Xb ltac:(vm_compute;reflexivity));apply(YaUy st fin _ v Cst Dst).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Rest.
Qed.
End Qa2h.

Module Qa2i.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa6 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c.
Lemma YaV0 {F} (s t:state 64 F)e exp base i n v:
i<13 ->eval s e=Some(ValWord(base+n2w(32*i))%w) ->eval s exp=Some v ->number v n ->
evaluate(panLang.Store e exp,s)=(None,t) ->Yvm t base i n.
Proof.
intros I A V(a&b&c&d& -> &Nn)E;exists a,b,c,d;split;[exact Nn|].
unfold Ytr;repeat split;rewrite(YaSv _ _ _ _ _ _ _ _ _ _ I A V E)by(change(dimword 64)with 18446744073709551616;lia).
all:cbn[limb_writes offset_value];repeat match goal with|- context[?x=? ?y]=>destruct(N.eqb_spec x y)end;reflexivity||lia.
Qed.
Theorem YaV1 {F} (s t:state 64 F)x y base shift i:
code s=Yi ->YoC s(strlit "ai")x ->YoC s(strlit "p")y ->x<Yhi ->y<Yhi ->
Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
shift+i<13 ->evaluate(YaTc,s)=(None,t) ->
Yvm t base(shift+i) (Y12 x y Yhi).
Proof.
intros C(av&A&An) (pv&P&Pn)Xb Yb Base Sh Id Bound E.
destruct(Ya4 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMX _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_sub,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y12 x y Yhi))by
(apply(YaUz entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Xb|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTZ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTd;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@Yf5 F _ Yg5 YaTb eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(Y0a z t);[exact(f_equal fst End)|exact(YaV0 mid z YaTZ(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YaV2 {F} (s t:state 64 F)dst src shift i quotient lead top:
code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->
Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
YoC s(strlit "q")quotient ->Yvm s src i lead ->Yvm s dst(shift+i)top ->
quotient<Yhi ->lead<Yhi ->top<Yhi ->shift+i<13 ->
evaluate(snd YJE,s)=(None,t) ->
Yvm t dst(shift+i) (Y12 top(bn_mul quotient lead)Yhi).
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Lb Tb Bound Run.
destruct(YdU _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUJ s YaTR src i lead bi);[|exact Lead|exact Read].
unfold YaTR;rewrite(Yus _ _ _ _ _ 32 B I);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YaUK sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(YdU _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUJ sp YaTZ dst(shift+i)top ai(YaTd sp dst shift i Da Ss Ii));[apply(Y0a s);assumption|exact Ai]. }
change(Yvm fin dst(shift+i) (Y12 top(bn_mul quotient lead)Yhi)).
apply(YaV1 sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact Tb|exact(proj1(YaS7 quotient lead Qb Lb))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.

Definition YQY {F} (s:state 64 F)base:=
forall j,j<13 ->exists x,Yvm s base j x/\ x<Yhi.
Lemma YaV3 {F} (s t:state 64 F)dst src shift i q:
division_args s dst src shift q ->Ya s(strlit "i") (n2w i) ->
YQY s dst ->YQY s src ->q<Yhi ->shift+i<13 ->Yz9 dst src ->
evaluate(snd YJE,dec_clock s)=(None,t) ->YQY t dst/\ YQY t src.
Proof.
intros(C&A&B&Sh&Qn)I D S Q Cap Apart E.
destruct(D(shift+i)Cap)as(x&X&Xb);destruct(S i ltac:(lia))as(y&Y&Yb).
pose proof(YaV2(dec_clock s)t dst src shift i q y x C A B Sh I Qn Y X Q Yb Xb Cap E)as Stored.
pose proof(YaUP(dec_clock s)t dst shift i C A Sh I E)as Frame.
split;intros j J.
- destruct(N.eq_dec j(shift+i))as[->|Diff].
+exists(Y12 x(bn_mul q y)Yhi);split;[exact Stored|].
pose proof(proj1(YaS7 q y Q Yb));unfold Y12;destruct(N.ltb_spec x(bn_mul q y));lia.
+destruct(D j J)as(z&Z&Zb);exists z;split;[apply(YaUc s);[intros k K;apply Frame,YaUa;lia|exact Z]|exact Zb].
- destruct(S j J)as(z&Z&Zb);exists z;split;[apply(YaUc s);[intros k K;apply Frame,Apart;lia|exact Z]|exact Zb].
Qed.
Theorem YaV4 {F} (s t:state 64 F)dst src shift n q ret:
division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->
YQY s dst ->YQY s src ->q<Yhi ->shift+n<13 ->Yz9 dst src ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
YQY t dst/\ YQY t src.
Proof.
intros Args Db D S Q Cap Apart E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q/\ YQY u dst/\ YQY u src).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C&A&B&Sh&v&V&Val);unfold P;split;[|auto].
unfold division_args,YoC,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YJE,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I(Ar&Du&Su)Body;split;[exact(YaUd _ _ _ _ _ _ Ar Body)|exact(YaV3 u v dst src shift i q Ar I Du Su Q ltac:(lia)Apart Body)]. }
destruct(YaUZ n P s t ret ltac:(lia)Db Start Step E)as(last& (_&Dt&St) &Mem).
split;intros j J;first[destruct(Dt j J)as(x&X&Xb);exists x;split;[exact(Y0a last t dst j x Mem X)|exact Xb]|destruct(St j J)as(x&X&Xb);exists x;split;[exact(Y0a last t src j x Mem X)|exact Xb]].
Qed.
End Qa2i.

Module QTX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Definition Yyz {F} (s:state 64 F)base:=
forall j k,j<13 ->k<4 ->let p:=(base+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs s p.







Definition YVv {F} (s:state 64 F)base cutoff:=
forall j k,cutoff<=j<13 ->k<4 ->Ytr s base j k=panSem.Word(n2w 0).
End QTX.

Module QUe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX.
Definition YaV5 {F} (s:state 64 F)base j k:=match Ytr s base j k with panSem.Word w=>w end.
Definition YaV6 {F} (s:state 64 F)base j b:word 64:=
w2w(get_byte(n2w(b mod 8)) (YaV5 s base j(b/8)) (be s)).
Fixpoint sample_bytes(count:nat) (offset:N) (f:N->word 64) :=
match count with O=>[]|S k=>f offset::sample_bytes k(offset+1)f end.
Lemma YaV7 count off f:List.length(sample_bytes count off f)=count.
Proof. revert off;induction count;intros;cbn;auto. Qed.
Lemma YaV8 count off f:
List.forallb(fun w=>bool_decide(w=n2w 0)) (sample_bytes count off f)=true<->
forall b,off<=b<off+N.of_nat count ->f b=n2w 0.
Proof.
revert off;induction count as[|count IH];intros off;[cbn;split;intros;lia||reflexivity|].
cbn[sample_bytes List.forallb];rewrite Bool.andb_true_iff,bool_decide_spec,IH,Nat2N.inj_succ;split.
- intros[H R]b B;destruct(N.eq_dec off b)as[<-|D];[exact H|apply R;lia].
- intro R;split;[apply R;lia|intros;apply R;lia].
Qed.
Lemma YaV9 {F} (s:state 64 F)base j k:Ytr s base j k=panSem.Word(YaV5 s base j k).
Proof. unfold YaV5;destruct(Ytr s base j k);reflexivity. Qed.
Lemma YaVA(x:word8): (w2w x:word 64)=n2w 0 ->x=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold w2w in E;rewrite w2n_n2w,N.mod_small in E by(pose proof(w2n_lt x);change(w2n x<18446744073709551616);change(w2n x<256)in H;lia).
change(w2n x=0)in E;rewrite<-(n2w_w2n x),E;reflexivity.
Qed.
Lemma YaVB {F} (s:state 64 F)base j b:
j<13 ->b<32 ->Yyz s base ->
prefix_byte s(base+n2w(32*j+b))%w(YaV6 s base j b).
Proof.
intros J B Range;set(k:=b/8);set(lane:=b mod 8).
assert(K:k<4)by(apply N.div_lt_upper_bound;lia).
assert(L:lane<8)by(apply N.mod_lt;lia).
assert(Split:b=8*k+lane)by(exact(N.div_mod b 8 ltac:(discriminate))).
destruct(Range j k J K)as(Align&Domain).
set(p:=(base+n2w(32*j+8*k))%w)in*.
assert(Addr:(base+n2w(32*j+b))%w=(p+n2w lane)%w)by(unfold p;rewrite<-WORD_ADD_ASSOC,word_add_n2w;replace(32*j+8*k+lane)with(32*j+b)by lia;reflexivity).
assert(Aligned:byte_align(p+n2w lane)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact L|change(lane<18446744073709551616);lia]]. }
assert(Low:w2n(p+n2w lane)%w mod 8=lane).
{ apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small lane)by lia;pose proof(w2n_lt p)as Fit;change(w2n p<18446744073709551616)in Fit.
assert(Room:w2n p+lane<18446744073709551616)by lia;rewrite(N.mod_small _ _ Room),N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
exists(get_byte(n2w lane) (YaV5 s base j k) (be s));split;[|reflexivity].
rewrite Addr;unfold mem_load_byte;rewrite Aligned.
pose proof(YaV9 s base j k)as W;change(memory s p=panSem.Word(YaV5 s base j k))in W;rewrite W.
destruct(classical_dec _);[|contradiction];f_equal;rewrite<-(get_byte_cycle(p+n2w lane)%w _ _ ltac:(change(8<=64);lia)).
change(dimindex 64/8)with 8;rewrite Low;reflexivity.
Qed.
Definition YaVC {F} (s:state 64 F)base j:=sample_bytes 32 0(YaV6 s base j).
Lemma YaVD {F} (s:state 64 F)base j:j<13 ->Yyz s base ->
YaUl s base(n2w j) (YaVC s base j).
Proof.
intros J Region;split;[unfold YaVC;rewrite YaV7;reflexivity|].
assert(Run:forall(count:nat)off,off+N.of_nat count<=32 ->
length_bytes s(Ygp base(n2w j)32) (n2w off) (sample_bytes count off(YaV6 s base j))).
{ induction count as[|count IH];intros off Room;[exact Logic.I|];rewrite Nat2N.inj_succ in Room;split.
- unfold Ygp;rewrite word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,(N.mul_comm j 32);apply YaVB;try assumption;lia.
- unfold YaB6;rewrite word_add_n2w;apply IH;lia. }
apply Run;reflexivity.
Qed.

Definition YYU {F} (s:state 64 F)base j:=forall k,k<4 ->Ytr s base j k=panSem.Word(n2w 0).
Lemma YaVE {F} (s:state 64 F)base j:
(forall b,b<32 ->YaV6 s base j b=n2w 0) <->YYU s base j.
Proof.
split.
- intros Z k K;rewrite YaV9;f_equal;apply(word_eq_of_get_byte _ _(be s)).
{ split;[change(8<=64);lia|exists 8;reflexivity]. }
intros lane L;change(lane<8)in L;specialize(Z(lane+k*8)ltac:(lia)).
unfold YaV6 in Z;rewrite N.Div0.mod_add,N.div_add in Z by discriminate.
rewrite(N.mod_small _ _ L),(N.div_small _ _ L),N.add_0_l in Z.
rewrite get_byte_n2w_0;apply YaVA,Z.
- intros Zero b B;assert(K:b/8<4)by(apply N.div_lt_upper_bound;lia).
specialize(Zero _ K);rewrite YaV9 in Zero;injection Zero as Z;unfold YaV6;rewrite Z,get_byte_n2w_0;reflexivity.
Qed.
Lemma YaVF {F} (s:state 64 F)base j:
YaUh(YaVC s base j)=if decide(YYU s base j)then n2w 1 else n2w 0.
Proof.
unfold YaUh,YaVC;destruct(List.forallb _ _)eqn:All;destruct(decide _)as[Z|NZ];try reflexivity.
- exfalso;apply NZ,YaVE;intros b B;apply(proj1(YaV8 32 0(YaV6 s base j))All);change(0<=b<32);lia.
- assert(Good:List.forallb(fun w:word 64=>bool_decide(w=n2w 0)) (sample_bytes 32 0(YaV6 s base j))=true).
{ apply YaV8;intros b B;apply(proj2(YaVE s base j)Z);exact(proj2 B). }
congruence.
Qed.
Lemma YaVG {F} (s:state 64 F)base j x:Yvm s base j x ->
(YYU s base j<->x=0).
Proof.
intros(a&b&c&d&Nn&A&B&C&D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;subst x;reflexivity.
- intros ->;pose proof(YaMN a b c d Nn)as Dig;injection Dig as -> -> -> ->.
intros k K;assert(k=0 \/k=1 \/k=2 \/k=3)by lia;destruct H as[->|[->|[->| ->]]];assumption.
Qed.
End QUe.

Module QTP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Fixpoint descending_samples {F} (s:state 64 F)base(n:nat) :=
match n with O=>[]|S k=>YaVC s base(N.of_nat k)::descending_samples s base k end.
Fixpoint highest_slot {F} (s:state 64 F)base(n:nat) :option N:=
match n with O=>None|S k=>if decide(YYU s base(N.of_nat k))then highest_slot s base k else Some(N.of_nat k)end.
Lemma YaVH k: (n2w(N.of_nat(S k))-n2w 1:word 64)%w=n2w(N.of_nat k).
Proof. rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat k))with(N.of_nat k+1)by lia;rewrite<-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YaVI {F} (s:state 64 F)base n:Yyz s base ->N.of_nat n<=13 ->
coefficient_view s base(n2w(N.of_nat n)) (descending_samples s base n).
Proof.
intros A;induction n as[|k IH];intro B;[exact Logic.I|];cbn[descending_samples coefficient_view];rewrite YaVH;rewrite Nat2N.inj_succ in B.
split;[apply YaVD;assumption||lia|apply IH;lia].
Qed.
Lemma YaVJ {F} (s:state 64 F)base n:
first_nonzero(n2w(N.of_nat n)) (descending_samples s base n)=option_map n2w(highest_slot s base n).
Proof.
induction n as[|k IH];[reflexivity|];cbn[descending_samples highest_slot first_nonzero];rewrite YaVH,YaVF.
destruct(decide(YYU s base(N.of_nat k)));[exact IH|reflexivity].
Qed.
Lemma YaVK {F} (s:state 64 F)base n:
match highest_slot s base n with
|Some d=>d<N.of_nat n/\ ~YYU s base d/\ forall j,d<j<N.of_nat n ->YYU s base j
|None=>forall j,j<N.of_nat n ->YYU s base j end.
Proof.
induction n as[|k IH];[cbn;intros;lia|];cbn[highest_slot];rewrite Nat2N.inj_succ.
destruct(decide(YYU s base(N.of_nat k)))as[Z|NZ].
- destruct(highest_slot s base k)as[d|];[destruct IH as(B&H&High);split;[lia|split;[exact H|]]|];
intros j J;destruct(N.eq_dec j(N.of_nat k))as[->|D];try exact Z;first[apply High;lia|apply IH;lia].
- split;[lia|split;[exact NZ|intros;lia]].
Qed.
Theorem YaVL {F} (s t:state 64 F)base v:
code s=Yi ->Ya s(strlit "a")base ->Ya s(strlit "n") (n2w 13) ->
Yyz s base ->evaluate(Yh guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
(v=ValWord(n2w 0-n2w 1)%w/\ YVv s base 0) \/
exists d,d<13/\ v=ValWord(n2w d) /\ ~YYU s base d/\ YVv s base(d+1).
Proof.
intros C A Nn Access E;pose proof(YaUt s t base(n2w 13) (descending_samples s base 13)v C A Nn ltac:(reflexivity)
(YaVI s base 13 Access ltac:(reflexivity))E)as Eq.
change(n2w 13:word 64)with(n2w(N.of_nat 13):word 64)in Eq;rewrite YaVJ in Eq.
pose proof(YaVK s base 13)as Spec;destruct(highest_slot s base 13)as[d|];cbn[option_map YaUs]in Eq.
- destruct Spec as(B&H&High);right;exists d;split;[exact B|split;[exact Eq|split;[exact H|]]].
intros j k J K;apply High;lia.
- left;split;[exact Eq|intros j k J K;apply Spec;lia].
Qed.
End QTP.

Module QTY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay.
Lemma YaVM {F} (s t:state 64 F)dst src shift n q ret addr:
division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->shift+n<13 ->
(forall j,j<13 ->YaUN dst addr j) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Args Db Cap Out E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q/\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C&A&B&Sh&v&V&Val);split;[|reflexivity].
unfold division_args,YoC,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YJE,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I(Ar&Mem)Body;split;[exact(YaUd _ _ _ _ _ _ Ar Body)|].
destruct Ar as(C&A&B&S&Q);rewrite<-Mem;exact(YaUP(dec_clock u)v dst shift i C A S I Body addr(Out(shift+i)ltac:(lia))). }
destruct(YaUZ n P s t ret ltac:(lia)Db Start Step E)as(last& (_&Cell) &Mem);rewrite Mem;exact Cell.
Qed.
Definition YaVN(key:mlstring):=panLang.Call(Some(Some(Local,strlit "d0"),None)) (strlit "fq_poly_deg") [Var Local key;panLang.Const(n2w 13)]:prog 64.
Definition YaVO {F} (s:state 64 F)base(v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w/\ YVv s base 0) \/
exists d,d<13/\ v=ValWord(n2w d) /\ ~YYU s base d/\ YVv s base(d+1).
Lemma YaVP {F} (s t:state 64 F)key base:
code s=Yi ->Ya s key base ->Yyz s base ->
evaluate(YaVN key,s)=(None,t) ->
exists v,locals t=locals s|+ (strlit "d0",v) /\ memory t=memory s/\ YaVO s base v.
Proof.
intros C Ptr Access E.
destruct(YaMX _ _ _ _ _ E)as(vs&p&ls&sh&v&z&Args&Look&Callee&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exists v;split;[exact Loc|split].
- exact(f_equal fst(@YSG F(arithmetic_function 2) (Yta 2) (YaVN key)ltac:(vm_compute;reflexivity)s t _ C E)).
- lazymatch type of Callee with evaluate(_,?entry)=_=>exact(YaVL entry z base v C eq_refl eq_refl Access Callee)end.
Qed.
Definition YaVQ:=panLang.Call(Some(None,None)) (strlit "fq_poly_submul")
[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]:prog 64.
Lemma YaVR {F} (s t:state 64 F)dst src d n q:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d ->
YoC s(strlit "cf")q ->evaluate(YaVQ,s)=(None,t) ->
exists(entry final:state 64 F)ret,division_args entry dst src(d-n)q/\ Ya entry(strlit "db") (n2w n) /\
memory entry=memory s/\ evaluate(Yh guestFn_fq_poly_submul,entry)=(Some(panSem.Return ret),final) /\
memory t=memory final/\ locals t=locals s.
Proof.
intros C D S D0 D1 Le(v&V&Num)Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&E&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D,S,V,D0,D1 in Args;injection Args as<-.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(Decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Yg9);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?entry)=_=>exists entry,z,ret end;split;[|split;[reflexivity|auto]].
unfold division_args;split;[exact C|split;[reflexivity|split;[reflexivity|split;[|exists v;split;[reflexivity|exact Num]]]]].
change(Some(@ValWord 64(n2w d-n2w n)%w)=Some(ValWord(n2w(d-n))));rewrite Sub;reflexivity.
Qed.

Definition division_tail:=Seq YaVQ(YaVN(strlit "r0")).
Definition YYM {F} (s:state 64 F)base limit(v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w/\ YVv s base 0) \/
exists j,j<limit/\ v=ValWord(n2w j) /\ ~YYU s base j/\ YVv s base(j+1).
Lemma YaVS {F} (s t:state 64 F)base d v:memory t=memory s ->
YVv s base d ->YaVO s base v ->YYM t base d v.
Proof.
intros Mem Z H;unfold YaVO,YYM,YYU,YVv,Ytr in*;rewrite Mem.
destruct H as[Neg|(j&J&Eq&NZ&High)];[left;exact Neg|right;exists j;repeat split;try assumption].
destruct(N.lt_ge_cases j d);[assumption|exfalso;apply NZ;intros;apply Z;lia].
Qed.
Lemma YaVT {F} (s t:state 64 F)dst src d n q lead top:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->
YoC s(strlit "cf")q ->Yvm s src n lead ->Yvm s dst d top ->
YQY s dst ->YQY s src ->Yz9 dst src ->Yyz s dst ->
q<Yhi ->lead<Yhi ->bn_mul q lead=top ->YVv s dst(d+1) ->
evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s|+ (strlit "d0",v) /\ YYM t dst d v/\
YQY t dst/\ YQY t src/\ Yvm t src n lead.
Proof.
intros C D S D0 D1 Bound Qn Lead Top Rd Rs Apart Access Q L Product High E.
destruct(Ya4 _ _ _ _ E)as(u&Sub&Deg).
destruct(YaVR s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent&fin&ret&Args&Db&Me&R&Mu&Loc).
assert(Sum:d-n+n=d)by lia.
assert(Re:forall base,YQY s base ->YQY ent base).
{ intros base Arr j J;destruct(Arr j J)as(x&X&Xb);exists x;split;[apply(Y0a s);assumption|exact Xb]. }
destruct(YaV4 ent fin dst src(d-n)n q ret Args Db(Re _ Rd) (Re _ Rs)Q ltac:(lia)Apart R)as(Td&Ts).
assert(TL:Yvm fin src n lead).
{ apply(YaUc ent);[|apply(Y0a s);assumption].
intros k K;apply(YaVM ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros j J;apply Apart;lia|exact R]. }
assert(Lead':Yvm ent src n lead)by(apply(Y0a s);assumption).
assert(Top':Yvm ent dst(d-n+n)top)by(rewrite Sum;apply(Y0a s);assumption).
destruct(YaUg ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q L Product R)as[Zero Rest];rewrite Sum in Zero,Rest.
assert(Zu:YVv u dst d).
{ intros j k J K;unfold Ytr;rewrite Mu;change(Ytr fin dst j k=panSem.Word(n2w 0)).
destruct(N.eq_dec j d)as[->|Diff];[apply Zero,K|rewrite Rest by lia;unfold Ytr;rewrite Me;apply High;lia]. }
assert(Au:Yyz u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold Yyz in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVP u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[exact(YaVS u t dst d v Mt Zu Know)|]].
assert(Mem:memory t=memory fin)by(rewrite Mt,Mu;reflexivity).
split;[|split];try exact(Y0a fin t src n lead Mem TL).
all:intros j J;first[destruct(Td j J)as(x&X&Xb);exists x;split;[exact(Y0a fin t dst j x Mem X)|exact Xb]|destruct(Ts j J)as(x&X&Xb);exists x;split;[exact(Y0a fin t src j x Mem X)|exact Xb]].
Qed.
End QTY.

Module QTZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK.
Definition YaVU:=panLang.Load Yg9(indexed_address(strlit "r0")(strlit "d0")32).
Definition YaVV:exp 64:=Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")].
Definition YaVW:exp 64:=Op Add[Var Local(strlit "q");Panop Mul[YaVV;panLang.Const(n2w 32)]].
Definition division_iteration:=Dec(strlit "top")Yg9 YaVU
(DecCall(strlit "cf")Yg9(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")]
(Seq(panLang.Store YaVW(Var Local(strlit "cf")))division_tail)).
Fixpoint first_while(p:prog 64):option(prog 64):=
match p with While _ _=>Some p|Dec _ _ _ b|DecCall _ _ _ _ b=>first_while b
|Seq a b|If _ a b=>match first_while a with Some x=>Some x|None=>first_while b end|_=>None end.
Definition YQf:exp 64:=Cmp NotLess(Var Local(strlit "d0")) (Var Local(strlit "d1")).


Definition YaVX {F} (s t:state 64 F)base:=
forall j k,j<13 ->k<4 ->Ytr t base j k=Ytr s base j k.
Lemma YaVY {F} (s t:state 64 F)base:YaVX s t base ->YQY s base ->YQY t base.
Proof. intros Same Arr j J;destruct(Arr j J)as(x&X&Xb);exists x;split;[apply(YaUc s);[intros;apply Same;assumption|exact X]|exact Xb]. Qed.
Lemma YaVZ {F} (s t:state 64 F)base d:YaVX s t base ->YVv s base d ->YVv t base d.
Proof. intros Same Z j k J K;rewrite Same by lia;apply Z;assumption. Qed.
Lemma YaVa {F} (s t:state 64 F)qbase d n cf x:
Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->
n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->
evaluate(panLang.Store YaVW(Var Local(strlit "cf")),s)=(None,t) ->
forall base,Yz9 qbase base ->YaVX s t base.
Proof.
intros Q D Nn Bound V(a&b&c&e& -> &Num)Store base Apart j k J K.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVW=Some(ValWord(qbase+n2w(32*(d-n)))%w)).
{ cbn[YaVW YaVV eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qbase+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qbase+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
unfold Ytr;set(addr:=(base+n2w(32*j+8*k))%w).
rewrite(YaSu s t YaVW(Var Local(strlit "cf"))qbase _ a b c e At V Store addr).
assert(Out:YaUN qbase addr(d-n))by(apply Apart;lia).
cbn[limb_writes written_value];assert(O0:addr<>(qbase+n2w(32*(d-n)))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite<-N.add_assoc;repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.

Theorem YaVb {F} (s t:state 64 F)dst src qbase d n lead inverse:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse ->YaUG lead inverse ->
n<=d<13 ->Yvm s src n lead ->lead<Yhi ->YQY s dst ->YQY s src ->
Yz9 dst src ->Yz9 qbase dst ->Yz9 qbase src ->
Yyz s dst ->YVv s dst(d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ YYM t dst d v/\
YQY t dst/\ YQY t src/\ Yvm t src n lead.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Lb Rd Rs Apart Qd Qs Access High E.
destruct(Rd d(proj2 Bound))as(top&Top&Tb).
destruct(YaUI lead inverse top Inv Tb Lb)as(x&X&Xb&Cancel).
destruct(YdU _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUJ s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yus _ _ _ _ _ 32 D D0);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as<-.
pose proof(YaUK st z top x p ls sh cf tv inverse Tn X Tb Xb C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qbase/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Same:forall base,Yz9 qbase base ->YaVX s mid base).
{ intros base Ab j k J K;rewrite(YaVa sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold Ytr;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaK.Ybj _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:Yyz mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold Yyz in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ YoC mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,YoC;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
destruct(YaVT mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn
(YaUc s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead)
(YaUc s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)
(YaVY s mid dst(Same dst Qd)Rd) (YaVY s mid src(Same src Qs)Rs)Apart Ac
(proj1(YaS7 top x Tb Xb))Lb Cancel(YaVZ s mid dst(d+1) (Same dst Qd)High)End)as(v&Loc&Cert&DA&SA&Lead').
exists v;split;[|exact(conj Cert(conj DA(conj SA Lead')))].
cbn[YcQ set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End QTZ.

Module Qa2j.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import Qag QnL Qa2P QGw Qdt Qa2S Qa0L QQi QxH QpD Qqt Qc7 Qc2 Qa2U Qgw Qbm Qc9.
Definition pre_guard i:exp 64:=Cmp Equal(Var Local(strlit "idx")) (panLang.Const i).
Definition YaVc i name tail:=Seq(If(pre_guard i) (Yld name)panLang.Skip)tail.
Inductive pre_plan:prog 64 ->Type:=
|Last p:pre_plan p
|Arm i name tail:pre_plan tail ->pre_plan(YaVc i name tail).
Definition YNK:=Yh guestFn_run_precompile.
Definition YaVd:pre_plan YNK.
Proof.
unfold YNK;cbn[Yh guestFn_run_precompile body];
repeat first[refine(Arm _ _ _ _)|exact(Last _)].
Defined.
Definition YaVe(d:option bool) (left right:option N) :=match d with
|Some true=>left|Some false=>right|None=>YAz N.max left right end.
Fixpoint pre_price decide c p(plan:pre_plan p) :=match plan with
|Last q=>YdJ c q
|Arm i name tail rest=>YjB 5(YaVe(decide i) (YdJ c(Yld name))
(YjB 1(pre_price decide c tail rest)))
end.









Definition YaVf:= [strlit "blake2_g";strlit "blake2b_f";strlit "st_le64";strlit "pre_blake2f";strlit "pre_identity"].
Definition YaVg:=List.fold_left Yua YaVf YaTX.
Theorem YaVh {F} : @Yds F(YaX YaVg).
Proof. exact(QbK.Yoz Yua(fun m=>@Yds F(YaX m)) (@YI6 F)YaVf YaTX YaTY). Qed.
End Qa2j.

Module Qa2k.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qa1b Qa1c.
Open Scope N_scope.

Import asm.
Import Qa1d Qa1e Qa1f QN QQ QeY Qa1g Qig Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbW Qc9 QO8 Qa1c.
Local Opaque evaluate Yi.
Import QhL Qa2j QoW QcV QbK QGc Qqt QbS.
Definition YaVi:=List.fold_left Yua[strlit "fn_inv";strlit "fp_inv";strlit "ec_to_affine"] (YaPh YaVg).
Definition YaVj:=YaKY YaVi(strlit "ec_mul2").
Definition YaVk:= [strlit "secp256k1_recover";strlit "secp256k1_ecrecover";strlit "pre_ecrecover"].
Definition YaVl:=List.fold_left Yua YaVk YaVj.
Lemma YaVm {F} : @Yds F(YaX YaVl).
Proof.
apply(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)).
apply YaKZ,(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)).
apply YaPi,YaVh.
Qed.
End Qa2k.
