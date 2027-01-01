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
Module Qa2P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa0M Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa1d Qa20 Qa2L Qf6 Qa2M Qa1z Qa2N Qss.
Fixpoint local_control(allow_return:bool) (p:prog 64):bool:=match p with panLang.Skip|Assign Local _ _|panLang.Call(Some(Some(Local,_),None))_ _=>true|Seq l r|If _ l r=>local_control allow_return l&&local_control allow_return r|DecCall _ _ _ _ q|While _ q=>local_control allow_return q|panLang.Return _=>allow_return|_=>false end.
Definition excluded(allow_return:bool) (r:result 64):Prop:=match r with panSem.Break=>True|panSem.Return _=>allow_return=false|_=>False end.
Lemma YaSb {F} allow g b out:excluded allow out -> (forall s t:state 64 F,evaluate(b,s)<>(Some out,t)) ->forall s t:state 64 F,evaluate(While g b,s)<>(Some out,t).
Proof.
intros X No s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Eq t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
1:destruct r;try solve[discriminate E|injection E as<- <-;exact(No _ _ B)].
all:exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma YaSc {F} allow p out:local_control allow p=true ->excluded allow out ->forall s t:state 64 F,evaluate(p,s)<>(Some out,t).
Proof.
induction p;intro Safe;try discriminate Safe;intro X;try solve[apply YaSb with(allow:=allow);[exact X|apply IHp;assumption]].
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
Definition YaSd a ret:=exists x,number ret x/\ represents a 1 x.
Definition YaSe key aux:=If(Cmp Equal(Op Or[YTZ key 1;YTZ key 2;YTZ key 3]) (panLang.Const(n2w 0))) (If(Cmp Equal(YTZ key 0) (panLang.Const(n2w 1))) (panLang.Return(Var Local aux))panLang.Skip)panLang.Skip.
Lemma YaSf {F} (s:state 64 F)a key aux:YaSE s a key aux ->checks s(YaSe key aux) (fun u=>u=s) (YaSd a).
Proof.
intros(n&x& (v&V&i&j&k&l& -> & <-) & (q&Q&X) &Rep).
apply Ya80;[|intros _;apply Ya81;reflexivity].
intros w G NZ;cbn[eval YTZ extra.OPT_MMAP]in G;rewrite V in G.
change(Some(ValWord(if bool_decide(word_or j(word_or k(word_or l(n2w 0)))=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide _)eqn:Z;[|injection G as<-;contradiction].
apply bool_decide_spec in Z;apply YaSZ in Z as[->Z];apply YaSZ in Z as[->Z];apply YaSZ in Z as[->_].
apply Ya80;[|intros _;apply Ya81;reflexivity].
intros d D Nnz;cbn[eval YTZ]in D;rewrite V in D.
change(Some(ValWord(if bool_decide(i=n2w 1)then n2w 1 else n2w 0))=Some(ValWord d))in D.
destruct(bool_decide _)eqn:I;[|injection D as<-;contradiction];apply bool_decide_spec in I;subst i.
apply Ya83;intros ret R;cbn[eval]in R;rewrite Q in R;injection R as<-;exists x;split;assumption.
Qed.
Lemma Yfm {F} (s:state 64 F)p a:local_control false p=true -> (forall t,evaluate(p,s)=(None,t) ->YaSK t a) ->checks s p(fun t=>YaSK t a) (YaSd a).
Proof.
intros Safe Next r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSc false p(panSem.Return _)Safe eq_refl _ _ E)|apply Next,E].
Qed.
Lemma YaSg {F} (s:state 64 F)p q pre fall ret:checks s p pre ret -> (forall u,pre u ->checks u q fall ret) ->checks s(Seq p q)fall ret.
Proof. intros P Q;apply Ya7z;intros r t E;specialize(P _ _ E);destruct r as[res|];[exact P|apply Q,P]. Qed.
Theorem YaSh {F} (s:state 64 F)a:code s=Yi ->YaSK s a ->checks s YaOl(fun t=>YaSK t a) (YaSd a).
Proof.
intros C I;rewrite YaOp;destruct I as(U&V&M).
eapply YaSg;[exact(YaSf s a u_key x1_key U)|];intros z ->.
eapply YaSg;[exact(YaSf s a v_key x2_key V)|];intros z ->.
eapply YaSg with(pre:=fun t=>code t=Yi/\ YaSK t a).
- intros r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSc false(YaLr u_key x1_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(YaSI s t a u_key x1_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)C M U E)as(Nu&Mt&Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|split;[exact Nu|split;[eapply(YaSF s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|exact Mt]]].
- intros t(Ct&Ut&Vt&Mt);eapply YaSg with(pre:=fun z=>code z=Yi/\ YaSK z a).
+intros r z E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSc false(YaLr v_key x2_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(YaSI t z a v_key x2_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ct Mt Vt E)as(Nv&Mz&Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)Ct)|split;[eapply(YaSF t);[apply Keep;discriminate|apply Keep;discriminate|exact Ut]|exact(conj Nv Mz)]].
+intros z[Cz Iz];apply Yfm;[reflexivity|intros last B;exact(YaSN z last a Cz Iz B)].
Qed.
Theorem YaSi {F} (s:state 64 F)a:code s=Yi ->YaSK s a ->checks s YaPH(fun _=>False) (YaSd a).
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K C I r t E;change(YaPH)with(While(panLang.Const(n2w 1))YaOl)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact Logic.I|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaOl,dec_clock s))as[out u]eqn:B.
pose proof(YaSh(dec_clock s)a C I out u B)as Post.
destruct out as[res|];[destruct res|];try solve[injection E as<- <-;exact Post].
- exfalso;exact(YaSc true YaOl panSem.Break eq_refl Logic.I _ _ B).
- exfalso;exact(YaPN _ _ B).
- pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Post r t E).
Qed.
End Qa2P.
Module Qa2Q.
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
Import QT Qa1b.
Open Scope N_scope.
Import asm.
Import Qa1c Qa1e QN Qa1f QkO Qa1x Qa1Z Qa20.
Local Opaque evaluate Yi.
Lemma YaSj {F} (s t:state 64 F)a b v:code s=Yi ->Yqb s(strlit "a")a ->Yqb s(strlit "b")b ->b<=a ->evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(a-b).
Proof.
intros C A B Le E;cbn[Yh guestFn_fq_sub body]in E.
destruct(YTx _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP0 F s _ _ a b args p ls sh cmp u C A B Args L Run)as ->.
rewrite(proj2(N.ltb_ge _ _)Le)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(n2w 0)) (set_locals(locals s)u)).
change(set_var(strlit "lt") (ValWord(YTR false)) (set_locals(locals s)u))with mid in Tail.
assert(Am:Yqb mid(strlit "a")a/\ Yqb mid(strlit "b")b).
{ unfold mid,Yqb;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj A B). }
destruct Am as[Am Bm].
destruct(YTx _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaP1 F mid _ _ a b vs sub l shape d z Cmid Am Bm V Look R Le)as Diff.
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
Theorem YaSk {F} (s t:state 64 F)n v:code s=Yi ->Yqb s(strlit "a")n ->Yqb s(strlit "b")n ->evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->v=packed YaM7.
Proof.
intros C A B E;destruct(YaSj s t n n v C A B(N.le_refl n)E)as(a&b&c&d& -> &Eq).
rewrite N.sub_diag in Eq;change(packed[a;b;c;d]=packed YaM7);rewrite(YaMF _ _ _ _ Eq);reflexivity.
Qed.
End Qa2Q.
Module QvM.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import QfR Qa7.
Open Scope N_scope.
Fixpoint limb_writes(offset:N) (ws:list(word 64)) :YaAP:=match ws with[]=>[] |w::tl=>(offset,w)::limb_writes(offset+8)tl end.
Lemma YaSl ws(base:word 64)offset dom mem next:mem_stores(base+n2w offset)%w(List.map panSem.Word ws)dom mem=Some next ->forall addr,next addr=written_value base(limb_writes offset ws)addr(mem addr).
Proof.
revert offset mem;induction ws as[|w ws IH];intros offset mem E addr.
- injection E as<-;reflexivity.
- cbn[List.map mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate].
replace((base+n2w offset)+byte.bytes_in_word)%w with(base+n2w(offset+8))%w in E by(change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite(IH _ _ E),combin.APPLY_UPDATE_THM;cbn[limb_writes written_value];destruct(decide _),(decide _);congruence.
Qed.
Theorem YaSm {F} (s t:state 64 F)e v base offset a b c d:eval s e=Some(ValWord(base+n2w offset)%w) ->eval s v=Some(quad a b c d) ->evaluate(Store e v,s)=(None,t) ->forall addr,memory t addr=written_value base(limb_writes offset[a;b;c;d])addr(memory s addr).
Proof.
intros A V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,V in Run.
change(flatten(quad a b c d))with(List.map panSem.Word[a;b;c;d])in Run.
cbn[ValWord]in Run;destruct(mem_stores _ _ _ _)as[m|]eqn:E;[injection Run as<-|discriminate].
exact(YaSl _ _ _ _ _ _ E).
Qed.
Lemma YaSn {F} (s t:state 64 F)e v base index a b c d:index<13 ->eval s e=Some(ValWord(base+n2w(32*index))%w) ->eval s v=Some(quad a b c d) ->evaluate(Store e v,s)=(None,t) ->forall i,i<dimword 64 ->memory t(base+n2w i)%w=offset_value(limb_writes(32*index) [a;b;c;d])i(memory s(base+n2w i)%w).
Proof.
intros I A V E i Bound;rewrite(YaSm _ _ _ _ _ _ _ _ _ _ A V E),YXF;[reflexivity|exact Bound|].
cbn[limb_writes];repeat constructor;cbn[fst];change(dimword 64)with 18446744073709551616;lia.
Qed.
Definition Yvj {F} (s:state 64 F)base slot limb:=memory s(base+n2w(32*slot+8*limb))%w.
Corollary YaSo {F} (s t:state 64 F)e v base slot:slot<13 ->eval s e=Some(ValWord(base+n2w(32*slot))%w) ->eval s v=Some(quad(n2w 0) (n2w 0) (n2w 0) (n2w 0)) ->evaluate(Store e v,s)=(None,t) ->forall j k,j<13 ->k<4 ->Yvj t base j k=if j=?slot then panSem.Word(n2w 0)else Yvj s base j k.
Proof.
intros B A V E j k J K;unfold Yvj;rewrite(YaSn _ _ _ _ _ _ _ _ _ _ B A V E)by(change(dimword 64)with 18446744073709551616;lia).
cbn[limb_writes offset_value];destruct(N.eqb_spec j slot);repeat match goal with|- context[?a=? ?b]=>destruct(N.eqb_spec a b)end;reflexivity||lia.
Qed.
End QvM.
Module QfV.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qaj Qdb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint arithmetic_body(allow:mlstring->bool) (p:prog 64) :=match p with|panLang.Primitive _ _ _=>true|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f|Seq p q|If _ p q=>arithmetic_body allow p&&arithmetic_body allow q|Dec _ _ _ p|While _ p=>arithmetic_body allow p|DecCall _ _ f _ p=>allow f&&arithmetic_body allow p|_=>YmY no_reads p end.
Lemma YVf {F} allow(env:@read_env F allow)p:arithmetic_body allow p=true -> @Y59 F p.
Proof.
induction p;try solve[apply(YgH _ Yh3)].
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
- exact(Ya8g _ _(IHp A)_ _ _ C E).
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
Fixpoint arithmetic_function(depth:nat)name:=match depth with O=>false|S k=>match FLOOKUP Yi name with|Some(_,(p,_))=>arithmetic_body(arithmetic_function k)p|None=>false end end.
Theorem Yt3 {F} k: @read_env F(arithmetic_function k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[arithmetic_function]in Safe.
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exact(YVf _ IH _ Safe).
Qed.
Lemma YaSp {F} : @Y58 F(strlit "fq_mul") /\ @Y58 F(strlit "fq_sub").
Proof. split;apply(Yt3 2);vm_compute;reflexivity. Qed.
End QfV.
Module QCv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Q53 QaK QaO Qa7.
Import option.
Import Qa0d Qf0 QtK.
Import SourceSemantics Parameters.
Import QaO QaK QeL.
Import GasLimit.
Import Qam QBT Qao Qay Ql3.
Import Classical.
Local Opaque Yi.
Lemma YaSq {F} f arg pc ls sh rest(s t:state 64 F)value:code s=Yi ->lookup_code Yi f[ValWord arg]=Some(pc,(ls,sh)) ->evaluate(Seq(panLang.Call(Some(None,None))f[Const arg])rest,s)=(Some(panSem.Return value),t) ->exists rv u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\ evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return value),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite C in E. cbn[OPTION_BIND option.OPTION_BIND]in E. rewrite L in E.
destruct(clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Definition YaSr key:=FEMPTY|+ (strlit key,ValWord(n2w 1:word 64)).
Lemma YaSs:lookup_code Yi(strlit "charge_gas") [ValWord(n2w 1)]=Some(Yh guestFn_charge_gas,(YaSr "amount",One)) /\ lookup_code Yi(strlit "pc_add") [ValWord(n2w 1)]=Some(Yh guestFn_pc_add,(YaSr "n",One)).
Proof.
split;unfold lookup_code.
- assert(H:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite H. match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
- assert(H:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
rewrite H. match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
Qed.
Lemma YaSt {F} (s t:state 64 F)ev value(offset:N) :offset<dimword 64 ->offset<>0 ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return value),t) ->memory t(ev+n2w offset)%w=memory s(ev+n2w offset)%w/\ globals t=globals s.
Proof.
intros small nonzero Ev E;unfold Yh in E;cbn[guestFn_pc_add body]in E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&write&ret).
destruct(Yvb _ _ _ _ write)as[v V].
destruct(YB5 _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbT _ _ _ _ _ _(YdQ s _ ev 0 Ev)V write)as(_&_&other).
destruct(Ybr _ _ _ _ write)as[_ G].
rewrite evaluate_eqn in ret;cbn[evaluate_body eval]in ret;destruct(_<=?_)in ret;[injection ret as _<-|discriminate ret].
split;[|exact G]. apply other;intro Eq.
pose proof(proj1(Qa7.YdI ev offset 0 small ltac:(vm_compute;reflexivity))Eq)as bad;exact(nonzero bad).
Qed.
Lemma YaSu {F} (s t:state 64 F)ev value:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return value),t) ->memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w/\ globals t=globals s.
Proof.
apply(YaSt s t ev value 64);vm_compute;discriminate||reflexivity.
Qed.
Theorem YaSv {F} (s t:state 64 F)ev before value k:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")64)=Some(ValWord before) ->evaluate(Yh guestFn_op_jumpdest,s)=(Some(panSem.Return value),t) ->source_work YA(Yh guestFn_op_jumpdest)s=Some k ->exists after,memory t(ev+n2w 64)%w=panSem.Word after/\ w2n after+1=w2n before/\ k<=54*(w2n before-w2n after).
Proof.
intros C Ev bal E W. pose proof(YMb YA 1 _ _ YaEH s k C W)as work.
unfold Yh in E;cbn[guestFn_op_jumpdest body]in E.
destruct(YaSq _ _ _ _ _ _ _ _ _ C(proj1 YaSs)E)as(rv&u&debit&tail).
set(entry:=set_locals(YaSr "amount") (dec_clock s))in*.
assert(arg:Ya entry(strlit "amount") (n2w 1))by(unfold Ya,entry,YaSr;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(balance:eval entry(Ybc(strlit "ev")64)=Some(ValWord before))by exact bal.
destruct(YWQ entry u ev before(n2w 1)rv Ev arg balance debit)as(after&stored&used).
assert(G:globals u=globals entry).
{ eapply(globals_check_sound(fun _=>false));[intros f H;discriminate H| |exact C|exact debit].
reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ debit)C)as Cu.
destruct(YaSq _ _ _ _ _ _(set_locals(locals s)u)_ _ Cu(proj2 YaSs)tail)as(rv2&z&advance&done).
assert(EvU:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_=>destruct(YaSu start z ev rv2 EvU advance)as[keep _]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _<-|discriminate done].
exists after;split;[etransitivity;[exact keep|exact stored]|].
change(w2n after+1=w2n before)in used;lia.
Qed.
End QCv.
Module Qxi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Q53 QaK QaO Qa7.
Import option.
Import Qa0d Qf0 QtK.
Import SourceSemantics Parameters.
Import QaO QaK.
Import GasLimit.
Import Qam Qao Qay.
Import Classical.
Local Opaque Yi.
Import Qbc QCv.
Definition YaSw:prog 64:=Seq(panLang.Call(Some(None,None)) (strlit "op_jumpdest") []) (panLang.Return(Const(n2w 0))).
Lemma YaSx:Ygr(n2w 91)dispatcher=Some(159,Some YaSw).
Proof. vm_compute;reflexivity. Qed.
Lemma YaSy:lookup_code Yi(strlit "op_jumpdest") (@nil(panSem.v 64))=Some(Yh guestFn_op_jumpdest,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yi(strlit "op_jumpdest")=Some([],(Yh guestFn_op_jumpdest,One)))by(vm_compute;reflexivity). rewrite H.
match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Lemma YaSz {F} f p(s t:state 64 F)rv:code s=Yi ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->evaluate(Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return rv),t) ->exists inner u,evaluate(p,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return inner),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros C L run. rewrite(evaluate_eqn(Seq _ _))in run;cbn[evaluate_body]in run;rewrite fix_clock_evaluate in run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in run;cbn[evaluate_body extra.OPT_MMAP]in run.
rewrite C,L in run;destruct(clock s=?0);[discriminate run|];rewrite fix_clock_evaluate in run.
destruct(evaluate(p,_))as[[r|]u]eqn:body;try discriminate run.
destruct r;try discriminate run. destruct(negb _)in run;[discriminate run|].
rewrite evaluate_eqn in run;cbn[evaluate_body eval]in run;destruct(_<=?_)in run;[injection run as _<-|discriminate run].
repeat eexists.
Qed.
Theorem YaT0 {F} (s t:state 64 F)ev before rv k:code s=Yi ->Ya s(strlit "op") (n2w 91) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")64)=Some(ValWord before) ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YA dispatcher s=Some k ->exists after,memory t(ev+n2w 64)%w=panSem.Word after/\ w2n after+1=w2n before/\ k<=217*(w2n before-w2n after).
Proof.
intros C op Ev gas run W.
pose proof(YaER _ _ _ s k jumpdest_dispatch_price C op W)as cap.
destruct(Yl2 _ _ _ YaSx s op)as[_[path _]].
rewrite path in run. unfold YaSw in run.
destruct(YaSz _ _ _ _ _ C YaSy run)as(ret&u&body&memory_eq&_).
set(entry:=set_locals FEMPTY(dec_clock s))in*.
destruct(Yaz YA(Yh guestFn_op_jumpdest)entry)as[j J].
destruct(YaSv entry u ev before _ j C Ev gas body J)as[after[balance[spent _]]].
exists after;rewrite memory_eq;split;[exact balance|lia].
Qed.
Definition YaT1:prog 64:=Seq(panLang.Call(Some(None,None)) (strlit "op_stop") []) (panLang.Return(Const(n2w 0))).
Example stop_route:Ygr(n2w 0)dispatcher=Some(15,Some YaT1).
Proof. vm_compute;reflexivity. Qed.
Lemma YaT2:lookup_code Yi(strlit "op_stop") (@nil(panSem.v 64))=Some(Yh guestFn_op_stop,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yi(strlit "op_stop")=Some([],(Yh guestFn_op_stop,One)))by(vm_compute;reflexivity). rewrite H.
match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Theorem YaT3 {F} (s t:state 64 F)ev rv k:code s=Yi ->Ya s(strlit "op") (n2w 0) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YA dispatcher s=Some k ->globals t=globals s/\ memory t(ev+n2w 104)%w=panSem.Word(n2w 0) /\ k<=43.
Proof.
intros C op Ev run W.
pose proof(YaER _ _ _ s k stop_dispatch_price C op W)as cap.
destruct(Yl2 _ _ _ stop_route s op)as[_[path _]].
rewrite path in run. destruct(YaSz _ _ _ _ _ C YaT2 run)as(ret&u&body&mem&globals_eq).
set(entry:=set_locals FEMPTY(dec_clock s))in*.
unfold Yh in body;cbn[guestFn_op_stop panLang.body]in body.
destruct(Yc4 _ _ _ _ _ _ body)as(mid&flag&tail).
destruct(YbT entry mid _(Const(n2w 0))_(n2w 0) (YdQ entry _ ev 104 Ev) (eq_refl(Some(ValWord(n2w 0:word 64))))flag)as(_&zero&_).
destruct(Ybr _ _ _ _ flag)as[_ G].
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ flag)C)as Cmid.
destruct(YaSq _ _ _ _ _ _ mid _ _ Cmid(proj2 YaSs)tail)as(rv2&z&advance&done).
assert(EvU:FLOOKUP(globals mid) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_=>destruct(YaSt start z ev rv2 104 ltac:(vm_compute;reflexivity)ltac:(discriminate)EvU advance)as[keep same]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _<-|discriminate done].
rewrite globals_eq,mem. split;[etransitivity;[exact same|exact G]|].
split;[etransitivity;[exact keep|exact zero]|exact cap].
Qed.
End Qxi.
Module QfQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QN.
Open Scope N_scope.
Import QT.
Definition Ykv f:prog 64:=Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))).
Definition YaT4(p:prog 64) :option { f|p=Ykv f } :=match p as q return option {f|q=Ykv f} with|Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const w)) =>match decide(w=n2w 0)with left H=>Some(exist _ f(f_equal(fun v=>Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const v)))H)) |right _=>None end|_=>None end.
Definition YaT5 f(w:word 64)tail:=Seq(panLang.Call(Some(None,None))f[Const w])tail.
Definition YaT6(p:prog 64) :option { wt:word 64*prog 64|p=YaT5(strlit "charge_gas") (fst wt) (snd wt) } :=match p as q return option {wt|q=YaT5(strlit "charge_gas") (fst wt) (snd wt)} with|Seq(panLang.Call(Some(None,None))f[Const w])tail=>match decide(f=strlit "charge_gas")with left H=>Some(exist _(w,tail) (f_equal(fun name=>YaT5 name w tail)H)) |right _=>None end|_=>None end.
Lemma Y73(w:word 64) :lookup_code Yi(strlit "charge_gas") [ValWord w]=Some(Yh guestFn_charge_gas,(FEMPTY|+ (strlit "amount",ValWord w),One)).
Proof.
unfold lookup_code. assert(L:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End QfQ.
Module Qa2R.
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
Import QT QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7.
Local Opaque evaluate.
Import Qa2O.
Definition YKv name:exp 64:=Var Local(strlit name).
Definition YaT7(rest:prog 64) :=DecCall(strlit "need")One(strlit "add_sat") [Op Add[YKv "access_cost";YKv "transfer_cost"];RField 0(YKv "x")] (Seq(Call(Some(None,None)) (strlit "charge_gas") [YKv "need"])rest).
Definition YaT8 rest:=Dec(strlit "transfer_cost")One(panLang.Const(n2w 0)) (Seq(If(Cmp Equal(YKv "vz") (panLang.Const(n2w 0))) (Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip) (YaT7 rest)).
Fixpoint find_fee_region(p:prog 64) :prog 64:=match p with Dec key _ _ q=>if bool_decide(key=strlit "transfer_cost")then p else find_fee_region q|DecCall _ _ _ _ q|Seq _ q=>find_fee_region q|_=>panLang.Skip end.
Definition YaT9(vz:word 64) :N:=if bool_decide(vz=n2w 0)then 11300 else 0.
End Qa2R.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbn Qpk Qbx Qao Qa8 Qa7.
Local Opaque evaluate.
Import Qa2O QSF QK3 Qa1Y.
Definition YaTA:=match Yh guestFn_fq12_reduce with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition YaTB:=17044791524107625692989.
Definition YaTC:=6125082604576892342248509213403280048126.
Definition YaTD:=2+(1+((4+(4+YaTB)*11)+2)).
Example checked_fq_loops: (Yda(YaI Y3p)YaTA,YaKO(YaI Y3p) (Yh guestFn_fq_poly_deg))= (Some YaTB,Some YaTC).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yda Y3p.
Theorem YaTE {F} : @Yb1 F YA(Yh guestFn_fq12_reduce)YaTD.
Proof.
unfold YaTD.
lazymatch goal with|- @Yb1 _ _ ?p _=>let full:=eval cbv[Yh guestFn_fq12_reduce body]in p in lazymatch full with Dec ?key ?sh(panLang.Const ?w) (Seq(While _(Seq _ ?rest)) ?tail)=>exact(@YaKn F key sh w rest tail YaTB 2 eq_refl(@YdY F _ YaOQ YaTA YaTB(f_equal fst checked_fq_loops)) (@YdY F _ YaOQ tail 2 eq_refl))end end.
Qed.
Definition YaTF:=Y3p|+ (strlit "fq12_reduce",YaTD) |+ (strlit "fq_poly_deg",YaTC).
Lemma YaTG {F} : @Ydq F(YaI YaTF).
Proof.
assert(R:FLOOKUP Yi(strlit "fq12_reduce")=Some([(strlit "t",One)],(Yh guestFn_fq12_reduce,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
pose proof(@YlX F _ _ _ _ _ _ YaOQ R YaTE)as seed.
exact(@YlX F _ _ _ _ _ _ seed D(@YaKP F _ YaOQ _ _(f_equal snd checked_fq_loops))).
Qed.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbn Qpk Qbx Qao Qa8 Qa7.
Local Opaque evaluate.
Import QaC QhC Qa7 Qa2O QJP Qdo Qfj Qa2S QSF Qpk Qlv.
Lemma YaTH {F} g b base key scale price: (forall(s t:state 64 F),mapped s ->evaluate(b,s)=(None,t) ->exists w,eval s(indexed_address base key scale)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd) ->no_continue_check b=true ->nested_stride base b=Some 0 ->nested_stride key b=Some 1 ->0<scale<=32 -> @Yb1 F YA b price ->let d:=YA(While g b)in @Yb1 F YA(While g b) (d+(d+price)*Yko scale).
Proof.
intros inside control keep inc small paid d s r t k M E ok W.
set(rank:=fun st:state 64 F=>1+Y5u base key scale 1 st).
eapply N.le_trans with(m:=d+(d+price)*rank s).
- eapply(Yos YA g b(fun st n=>mapped st/\ n=rank st)price); [|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[Map ->]_ _ _ Run nt;split;[intros h;exact(paid(dec_clock st)res u h Map Run nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
+exfalso;exact(YD6 b control _ _ Run).
+destruct(inside(dec_clock st)u Map Run)as(w&A&Loc).
destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
pose proof(YhI _ _ _ keep(dec_clock st)p P)as Base.
pose proof(YhI _ _ _ inc(dec_clock st)i I)as Next.
rewrite Run,(proj1 WORD_ADD_0)in Base;rewrite Run in Next.
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ scale Base Next),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;rewrite N.mul_1_l;apply N.add_lt_mono_l,Ya26;assumption.
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Y5u,Yko;apply N.add_le_mono_l.
destruct(eval s _)as[[[w]| | ]|];try apply N.le_0_l.
unfold Yye;rewrite N.mul_1_l;apply N.Div0.div_le_mono;lia.
Qed.
Definition YMG:=match Yh guestFn_fq_poly_submul with Dec _ _ _(Seq(While g p)_)=>(g,p)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YaTI:=indexed_address(strlit "b") (strlit "i")32.
Lemma YaTJ {F} (s t:state 64 F) :mapped s ->evaluate(snd YMG,s)=(None,t) ->exists w,eval s YaTI=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&Read&_).
change(eval s(panLang.Load(Comb[One;One;One;One])YaTI)=Some v)in Read.
cbn[eval]in Read;destruct(eval s YaTI)as[[[w]| | ]|]eqn:A;try discriminate Read.
exists w;split;[reflexivity|].
unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec(pred_set.IN w(memaddrs s)))as[Loc|]in Read;[|destruct(is_wf_shape _ _)in Read;discriminate Read].
rewrite(proj2 M)in Loc;destruct(YDy _ Loc);lia.
Qed.
Definition YaTK c(g:exp 64)p:=option_map(fun cost=>(YA(While g p)+cost)*Yko 32) (Yda c p).
Definition YaTL c:=normal_quote_using(YaTK c)c(Yh guestFn_fq_poly_submul).
Lemma YaTM {F} c n: @Ydq F c ->YaTL c=Some n -> @Yb1 F YA(Yh guestFn_fq_poly_submul)n.
Proof.
intro env;apply YCj;[exact env|];cbn[Yh guestFn_fq_poly_submul body loop_obligations];repeat split.
intros j Q;change(YaTK c(fst YMG) (snd YMG)=Some j)in Q;unfold YaTK in Q.
destruct(Yda c(snd YMG))as[b|]eqn:B;[|discriminate Q];injection Q as<-.
exact(YaTH(fst YMG) (snd YMG) (strlit "b") (strlit "i")32 b YaTJ eq_refl eq_refl eq_refl ltac:(lia) (@YdY F _ env _ _ B)).
Qed.
Definition YaTN:=3291293366691.
Example checked_submul:YaTL(YaI YaTF)=Some YaTN.
Proof. vm_compute;reflexivity. Qed.
Definition YaTO:=YaTF|+ (strlit "fq_poly_submul",YaTN).
Theorem YaTP {F} : @Ydq F(YaI YaTO).
Proof.
assert(D:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
exact(@YlX F _ _ _ _ _ _ YaTG D(@YaTM F _ _ YaTG checked_submul)).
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
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR Qa1e QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1f Qa1y Qa20 Qa2O QaZ Qa2Q QvM QfV Qaj Qdb.
Definition YaTQ:exp 64:=Op Add[Var Local(strlit "a");Panop Mul[Op Add[Var Local(strlit "s");Var Local(strlit "i")];panLang.Const(n2w 32)]].
Definition YaTR:prog 64:=panLang.Call(Some(Some(Local,strlit "ai"),None)) (strlit "fq_sub") [Var Local(strlit "ai");Var Local(strlit "p")].
Definition YaTS:prog 64:=Assign Local(strlit "i") (Op Add[Var Local(strlit "i");panLang.Const(n2w 1)]).
Definition YaTT:=Seq YaTR(Seq(panLang.Store YaTQ(Var Local(strlit "ai")))YaTS).
Lemma YaTU {F} (s:state 64 F)base shift i:Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->eval s YaTQ=Some(ValWord(base+n2w(32*(shift+i)))%w).
Proof.
intros A S I;cbn[YaTQ eval extra.OPT_MMAP];rewrite A,S,I.
change(Some(ValWord(base+(((n2w shift+(n2w i+n2w 0))*n2w 32)+n2w 0))%w)=Some(ValWord(base+n2w(32*(shift+i)))%w)).
rewrite !(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem YaTV {F} (s t:state 64 F)n base shift i:code s=Yi ->Yqb s(strlit "ai")n ->Yqb s(strlit "p")n ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->shift+i<13 ->evaluate(YaTT,s)=(None,t) ->forall j k,j<13 ->k<4 ->Yvj t base j k=if j=?shift+i then panSem.Word(n2w 0)else Yvj s base j k.
Proof.
intros C(av&A&An) (pv&P&Pn)Base Sh Id Bound E.
destruct(Ya5 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya5 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMP _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_sub,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:ret=packed YaM7)by(apply(YaSk entry done_ n ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact R])end.
subst ret.
assert(V:eval mid(Var Local(strlit "ai"))=Some(packed YaM7))by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTQ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTU;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YVf F(arithmetic_function 2) (Yt3 2)YaTR ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@YgH F _ Yh3 YaTS eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
intros j k J K;pose proof(YaSo mid z _ _ base(shift+i)Bound At V Store j k J K)as H.
unfold Yvj in*;rewrite End,<-Frame;exact H.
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
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa0M Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa20 Qa2L Qa2M Qa1z Qa2N Qss QeM Qa2P Qir Qa2O QEh.
Lemma YaTW {F} (s:state 64 F)n:code s=Yi ->Yqb s(strlit "a")n ->Yqb s(strlit "m")Yik ->checks s YaPT(fun _=>False) (YaSd n).
Proof.
intros C(av&A&An) (mv&M&Mn).
do 4(apply Ya84;intros ? ?).
match goal with H:eval s _=Some ?v|- _=>change(FLOOKUP(locals s)(strlit "a")=Some v)in H;rewrite A in H;injection H as<- end.
match goal with H:eval(set_var _ _ s)_=Some ?v|- _=>cbn[eval set_var locals set_locals]in H;rewrite FLOOKUP_UPDATE in H;change(FLOOKUP(locals s)(strlit "m")=Some v)in H;rewrite M in H;injection H as<- end.
repeat match goal with H:eval _ _=Some _|- _=>injection H as<- end.
eapply YaSg;[apply YaSi;[exact C|]|intros u Bad;contradiction].
destruct(YaSD n)as[I J].
unfold YaSK,YaSE;split;[exists n,1|split;[exists Yik,0|]].
all:try split;try exact I;try exact J;try match goal with|- Yqb _ x1_key 1/\ _=>split end;try match goal with|- Yqb _ x2_key 0/\ _=>split end.
all:try exact I;try exact J.
all:unfold Yqb;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;exact M|].
all:try exact An;try exact Mn.
all:do 4 eexists;split;reflexivity.
Qed.
Theorem YaTX {F} (s t:state 64 F)n ret:code s=Yi ->Yqb s(strlit "a")n ->Yqb s(strlit "m")Yik ->0<n ->evaluate(inverse_body,s)=(Some(panSem.Return ret),t) ->YaSd n ret.
Proof.
intros C(av&A&An)M Pos Run.
destruct An as(i&j&k&l& -> &V).
destruct(YTx s t(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YaPS _(or_intror(ex_intro _ ret eq_refl))Run)as(args&p&ls&sh&flag&u&last&Args&Look&Test&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",YhN)],(YaPV,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
assert(NZ:YjS i j k l<>YLQ).
{ intro E;injection E as I J K L;subst;change(0<0)in Pos;lia. }
assert(Flag:flag=ValWord(n2w 0)).
{ eapply YaSa;[|exact NZ|exact Test];cbn[set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
subst flag.
set(st:=set_var(strlit "az") (ValWord(n2w 0)) (set_locals(locals s)u))in*.
assert(Ct:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)C).
assert(Ready:checks st YaPT(fun _=>False) (YaSd n)).
{ apply YaTW;[exact Ct|exists(quad i j k l);split;[|exists i,j,k,l;auto]|destruct M as(v&L&Nm);exists v;split;[|exact Nm]].
all:unfold st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(Ready(Some(panSem.Return ret))last).
assert(G:eval st(Cmp Equal(Var Local(strlit "az")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn[eval st set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exact(guard_return _ _ _ _ _ _ _ G Tail).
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
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2F Qa2E Qa2A Qa20 QfR Qa2G QN QT QkO Qa0M Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Definition YaTY:=panLang.RStruct(List.map literal[4332616871279656263;10917124144477883021;13281191951274694749;3486998266802970665]).
Definition YaTZ:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Lemma YaTa:number YaTZ Yik.
Proof. do 4 eexists;split;reflexivity. Qed.
Lemma YaTb {F} fn pred: @pair_contract F fn pred ->forall(s t:state 64 F)x y a b p ls sh v,code s=Yi ->number x a ->number y b ->lookup_code(code s)fn[x;y]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->pred a b v.
Proof.
intros Contract s t x y a b p ls sh v C X Y L E.
set(call:=set_var(strlit "b")y(set_var(strlit "a")x s)).
assert(A:FLOOKUP(locals call)(strlit "a")=Some x/\ FLOOKUP(locals call)(strlit "b")=Some y)by(unfold call;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct A as[A B];apply(Contract call(strlit "a") (strlit "b")a b[x;y]p ls sh v t C).
- exists x;auto.
- exists y;auto.
- cbn[extra.OPT_MMAP eval];rewrite A,B;reflexivity.
- exact L.
- exact E.
Qed.
Definition YaTc:=[reg "r";YaTY].
Definition YaTd:=panLang.Call None(strlit "u256_sub")YaTc:prog 64.
Definition YaTe:=Cmp Equal(reg "lt") (literal 0).
Definition reduction_tail:=Seq(If YaTe YaTd panLang.Skip) (panLang.Return(reg "r")).
Definition YaTf:=DecCall(strlit "lt")One(strlit "u256_lt")YaTc reduction_tail.
Lemma YaTg:YaPr=Dec(strlit "r")YhN YaRn YaTf.
Proof. reflexivity. Qed.
Lemma reduce_args {F} (s:state 64 F)x:eval s(reg "r")=Some x ->extra.OPT_MMAP(eval s)YaTc=Some[x;YaTZ].
Proof. intros V;cbn[YaTc extra.OPT_MMAP];rewrite V;reflexivity. Qed.
Lemma YaTh {F} (s t:state 64 F)x n r:code s=Yi ->eval s(reg "r")=Some x ->number x n ->Yik<=n ->evaluate(YaTd,s)=(r,t) ->r<>None/\ forall v,r=Some(panSem.Return v) ->number v(n-Yik).
Proof.
intros C V X Le E;unfold YaTd in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(reduce_args _ _ V)in E.
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection E as<- _;split;discriminate].
destruct(clock s=?0);[injection E as<- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[res|]u]eqn:Run;try destruct res;try solve[injection E as<- _;split;discriminate].
destruct(negb _)in E;[injection E as<- _;split;discriminate|];injection E as<- _;split;[discriminate|intros v' [= <-]].
exact(YaTb _ _ YaP1 s u _ _ n Yik _ _ _ _ C X YaTa L Run Le).
Qed.
Lemma YaTi {F} (s:state 64 F)raw n:code s=Yi ->eval s(reg "r")=Some raw ->number raw n ->eval s YaTe=Some(ValWord(if n<?Yik then n2w 0 else n2w 1)) ->checks s reduction_tail(fun _=>False) (fun v=>number v(YaQp n)).
Proof.
intros C R X G;apply Ya7z,Ya80;unfold YaQp;destruct(N.ltb_spec n Yik)as[Small|Large].
- intros w Z NZ;rewrite G in Z;injection Z as<-;contradiction.
- intros w Z NZ r t E;destruct(YaTh s t raw n r C R X Large E)as[No Post];destruct r as[res|];[destruct res;try exact Logic.I;apply Post;reflexivity|contradiction].
- intros _;apply Ya81,Ya83;intros v E;rewrite R in E;injection E as<-;exact X.
- intros Z;rewrite G in Z;discriminate.
Qed.
Theorem YaTj {F} (s t:state 64 F)raw n v:code s=Yi ->eval s YaRn=Some raw ->number raw n ->evaluate(YaPr,s)=(Some(panSem.Return v),t) ->number v(YaQp n).
Proof.
intros C Packed Raw E;rewrite YaTg in E.
assert(H:checks s(Dec(strlit "r")YhN YaRn YaTf) (fun _=>False) (fun v=>number v(YaQp n))).
{ apply Ya84;intros x V;rewrite Packed in V;injection V as<-.
set(entry:=set_var(strlit "r")raw s).
assert(R:eval entry(reg "r")=Some raw)by(cbn[reg eval];unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|].
all:unfold YaTf in Run;match type of Run with evaluate(_,_)=(?rr,_)=>destruct(YTx _ _ _ _ _ _ _ rr ltac:(first[left;reflexivity|right;eexists;reflexivity])Run)as(vs&p&ls&sh&ret&z&last&Args&Lookup&Body&Tail&End)end;rewrite(reduce_args _ _ R)in Args;injection Args as<-;pose proof(YaTb _ _ YaP0 entry z _ _ n Yik _ _ _ _ C Raw YaTa Lookup Body)as ->;set(mid:=set_var(strlit "lt") (ValWord(YTR(n<?Yik))) (set_locals(locals entry)z))in*;assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C);assert(Rm:eval mid(reg "r")=Some raw)by(unfold mid,entry;cbn[reg eval locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity);assert(LT:eval mid YaTe=Some(ValWord(if n<?Yik then n2w 0 else n2w 1)))by(unfold mid;cbn[YaTe reg literal eval locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(n<?Yik);reflexivity);exact(YaTi mid raw n CM Rm Raw LT _ _ Tail). }
exact(H _ _ E).
Qed.
Import Qa2D.
Lemma YaTk {F} ops(s t:state 64 F) :YaRH s t ops ->code t=code s.
Proof.
intros Run;pose proof(Run panLang.Skip)as E;rewrite(evaluate_eqn panLang.Skip)in E;exact(evaluate_code_invariant _ _ _ _ E).
Qed.
Theorem YaTl {F} (s t:state 64 F)a b v:code s=Yi ->YaRY s a b 0 ->List.length a=8%nat ->List.length b=8%nat ->Yw1 a<Yik ->Yw1 b<Yik ->evaluate(accumulator,s)=(Some(panSem.Return v),t) ->number v(YaRR a b).
Proof.
intros C Entry A B Ra Rb E;pose proof(YaRf 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaRR;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u&Eu&Fu&Rl).
pose proof(YaRh 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z& (_&_&_&Carry&_) &Out&Rh).
assert(Code:code z=Yi)by(rewrite(YaTk _ u z Rh),(YaTk _ s u Rl);exact C).
assert(Calc:YaRi a b=(ds,last))by(unfold YaRi;rewrite L;exact U).
destruct(YaRj a b ds last A B Ra Rb Calc)as(Len&Small&_).
destruct(YaRp z ds last Len Small Out Carry)as(raw&V&Num).
rewrite YaPs in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(YaTj z t raw _ v Code V Num E).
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
Import Qa23 Qa24 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2F Qa2E Qa2A Qa28 Qa20 Qa1a QN QT QkO Qa0M Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2W Qa2D Qa2J Qa1d.
Definition YaTm(ws:list(word 64)):=List.flat_map(fun w=>[YFG(w2n w);Y3r(w2n w)])ws.
Lemma YaTn ws:List.Forall(fun n=>n<base32) (YaTm ws).
Proof.
induction ws as[|w ws IH];[constructor|];cbn[YaTm List.flat_map List.app];constructor;[apply YaPw|constructor;[apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt w)]|exact IH]].
Qed.
Lemma YaTo ws:Yw1(YaTm ws)=limbs_value ws.
Proof.
induction ws as[|w ws IH];[reflexivity|];change(YFG(w2n w)+base32*(Y3r(w2n w)+base32*Yw1(YaTm ws))=w2n w+18446744073709551616*limbs_value ws).
rewrite IH;pose proof(YaPv(w2n w));unfold base32 in*;lia.
Qed.
Lemma YaTp ds:List.Forall(fun n=>n<base32)ds ->split_digits(List.length ds) (Yw1 ds)=ds.
Proof.
intros H;induction H as[|x ds X H IH];[reflexivity|].
change(YFG(x+base32*Yw1 ds)::split_digits(List.length ds) (Y3r(x+base32*Yw1 ds))=x::ds).
replace(base32*Yw1 ds)with(Yw1 ds*base32)by ring.
unfold YFG,Y3r;rewrite N.Div0.mod_add,N.mod_small by exact X.
rewrite N.div_add by discriminate;rewrite N.div_small by exact X;exact(f_equal(cons x)IH).
Qed.
Inductive digit_source:=low_limb(key:mlstring)(i:nat)|high_limb(key:mlstring)(i:nat)|zero_limb.
Definition YaTq src:exp 64:=match src with|low_limb key i=>low32(YTZ key(N.of_nat i)) |high_limb key i=>high32(YTZ key(N.of_nat i)) |zero_limb=>literal 0 end.
Definition YaTr key:=List.flat_map(fun i=>[low_limb key i;high_limb key i]) (List.seq 0 4).
Definition YaTs:=["pr";"L";"H";"c";"col";"col2";"dg"]++factors++outputs.
Definition YaTt:=List.combine input_a(YaTr(strlit "a")) ++List.combine input_b(YaTr(strlit "b")) ++List.map(fun k=>(k,zero_limb))YaTs.
Definition YaTu steps tail:=List.fold_right(fun step body=>Dec(strlit(fst step))One(YaTq(snd step))body)tail steps.
Lemma YaTv:Yh guestFn_fq_mul=YaTu YaTt accumulator.
Proof. reflexivity. Qed.
Definition YaTw(a b:list(word 64))src:=match src with|low_limb key i=>YFG(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0))) |high_limb key i=>Y3r(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0))) |zero_limb=>0 end.
Fixpoint setup_state {F} a b(steps:list(string*digit_source)) (s:state 64 F):=match steps with[]=>s| (key,src)::rest=>setup_state a b rest(Y2H key(YaTw a b src)s)end.
Definition field_value {F} (s:state 64 F)key ws:=Yjg s key ws.
Lemma YaTx {F} (s:state 64 F)key a b c d i: (i<4)%nat ->field_value s key[a;b;c;d] ->eval s(YTZ key(N.of_nat i))=Some(ValWord(n2w(w2n(List.nth i[a;b;c;d] (n2w 0))))).
Proof.
intros I V;unfold field_value,Yjg in V;cbn[YTZ eval];rewrite V.
do 4(destruct i as[|i];[cbn[N.of_nat List.nth];rewrite n2w_w2n;reflexivity|]);lia.
Qed.
Definition YaTy step:=let '(key,src):=step in negb(bool_decide(strlit key=strlit "a")) &&negb(bool_decide(strlit key=strlit "b")) &&match src with low_limb name i|high_limb name i=>(bool_decide(name=strlit "a") ||bool_decide(name=strlit "b")) &&Nat.ltb i 4|zero_limb=>true end.
Lemma YaTz:List.forallb YaTy YaTt=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaU0 {F} steps tail(s:state 64 F)a b c d e f g h(P:panSem.v 64->Prop):List.forallb YaTy steps=true ->field_value s(strlit "a") [a;b;c;d] ->field_value s(strlit "b") [e;f;g;h] ->checks(setup_state[a;b;c;d] [e;f;g;h]steps s)tail(fun _=>True)P ->checks s(YaTu steps tail) (fun _=>True)P.
Proof.
revert s;induction steps as[|[key src]steps IH];intros s Safe A B Tail;[exact Tail|].
apply Bool.andb_true_iff in Safe as[Key Safe];unfold YaTy in Key;apply Bool.andb_true_iff in Key as[Keys Source];apply Bool.andb_true_iff in Keys as[Ka Kb].
assert(NE:forall x y:mlstring,negb(bool_decide(x=y))=true ->x<>y)by(intros x y H ->;unfold bool_decide in H;destruct(decide _);congruence||discriminate).
apply NE in Ka;apply NE in Kb;apply Ya84;intros v V.
assert(Value:eval s(YaTq src)=Some(ValWord(n2w(YaTw[a;b;c;d] [e;f;g;h]src)))).
{ destruct src as[name i|name i|];[| |reflexivity].
all:apply Bool.andb_true_iff in Source as[Names I];apply Nat.ltb_lt in I;apply Bool.orb_true_iff in Names;destruct Names as[N|N];apply bool_decide_spec in N;subst name;cbn[YaTq YaTw].
all:repeat match goal with|- context[if decide ?D then _ else _]=>destruct(decide D);try solve[congruence|exfalso;discriminate]end.
all:first[apply YaQT|apply high_value];[apply YaTx;assumption|exact(w2n_lt _)].
}
change(eval s(YaTq src)=Some v)in V;rewrite Value in V;injection V as<-;apply IH;[exact Safe| | |exact Tail].
all:unfold field_value,Yjg in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);cbn[fst]in*;congruence.
Qed.
Fixpoint initialized_by(steps:list(string*digit_source))key:option digit_source:=match steps with[]=>None| (j,src)::rest=>match initialized_by rest key with Some x=>Some x|None=>if decide(key=j)then Some src else None end end.
Lemma YaU1 {F} steps a b(s:state 64 F)key:FLOOKUP(locals(setup_state a b steps s))(strlit key)=match initialized_by steps key with Some src=>Some(ValWord(n2w(YaTw a b src)))|None=>FLOOKUP(locals s)(strlit key)end.
Proof.
revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state initialized_by];rewrite IH;destruct(initialized_by steps key);[reflexivity|].
cbn[Y2H set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _), (decide _);congruence.
Qed.
Lemma YaU2 {F} steps a b(s:state 64 F)key src:initialized_by steps key=Some src ->Ysr(setup_state a b steps s)key(YaTw a b src).
Proof. intro E;unfold Ysr,Ya;rewrite YaU1,E;reflexivity. Qed.
Lemma YaU3 {F} steps a b(s:state 64 F):code(setup_state a b steps s)=code s.
Proof. revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state];rewrite IH;reflexivity. Qed.
Lemma YaU4 {F} (s:state 64 F)a b c d e f g h:let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in YaRY(setup_state xs ys YaTt s) (YaTm xs) (YaTm ys)0.
Proof.
intros xs ys;set(st:=setup_state xs ys YaTt s).
assert(Zero:forall name,List.In name YaRC ->Ysr st name 0).
{ assert(All:List.forallb(fun key=>match initialized_by YaTt key with Some zero_limb=>true|_=>false end)YaRC=true)by(vm_compute;reflexivity).
intros name InN;apply List.forallb_forall with(x:=name)in All;[|exact InN].
destruct(initialized_by YaTt name)as[[k i|k i|]|]eqn:D;try discriminate All;exact(YaU2 YaTt xs ys s name zero_limb D). }
split;[intros key I;exists 0;apply Zero,I|].
split;[apply Zero;declared|];split;[apply Zero;declared|];split;[apply Zero;declared|];split;[reflexivity|].
assert(Small:forall ds i,List.nth i(YaTm ds)0<base32).
{ intros ds i;destruct(Nat.lt_ge_cases i(List.length(YaTm ds))).
- pose proof(YaTn ds)as Hs;rewrite List.Forall_forall in Hs;apply Hs,List.nth_In;assumption.
- rewrite List.nth_overflow by assumption;reflexivity. }
split;intros i I;split;try apply Small;do 8(destruct i as[|i];[lazymatch goal with|- Ysr _(YKt ?ks ?idx)_=>let src:=eval vm_compute in(initialized_by YaTt(YKt ks idx))in lazymatch src with Some ?source=>exact(YaU2 YaTt xs ys s(YKt ks idx)source eq_refl)end end|]);lia.
Qed.
Theorem YaU5 {F} (s t:state 64 F)a b c d e f g h v:let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yi ->Yjg s(strlit "a")xs ->Yjg s(strlit "b")ys ->limbs_value xs<Yik ->limbs_value ys<Yik ->evaluate(Yh guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B X Y E;rewrite YaTv in E.
set(st:=setup_state xs ys YaTt s).
assert(Hx:split_digits 8(limbs_value xs)=YaTm xs).
{ rewrite<-YaTo;exact(YaTp _(YaTn xs)). }
assert(Hy:split_digits 8(limbs_value ys)=YaTm ys).
{ rewrite<-YaTo;exact(YaTp _(YaTn ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(YaU0 YaTt accumulator s a b c d e f g h(fun ret=>number ret(YaRR(YaTm xs) (YaTm ys)))YaTz A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(YaTl st u(YaTm xs) (YaTm ys));[unfold st;rewrite YaU3;exact Code|apply YaU4|reflexivity|reflexivity|rewrite YaTo;exact X|rewrite YaTo;exact Y|exact Run].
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
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa1d Qa20 Qa2L Qa2J Qir Qa2O Qa2V Qa2X.
Lemma YaU6 {F} (s t:state 64 F)fn es ret:evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->exists args p ls sh u,extra.OPT_MMAP(eval s)es=Some args/\ lookup_code(code s)fn args=Some(p,(ls,sh)) /\ evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate|];injection E as ->_;exists args,p,ls,sh,u;auto.
Qed.
Definition YaU7 n ret:=exists x,represents n 1 x/\ number ret(bn_mul x Y5A).
Theorem YaU8 {F} (s t:state 64 F)n ret:code s=Yi ->Yqb s(strlit "a")n ->0<n ->evaluate(Yh guestFn_fq_inv,s)=(Some(panSem.Return ret),t) ->YaU7 n ret.
Proof.
intros C(av&A&An)Pos Run.
let form:=eval cbv[Yh guestFn_fq_inv body]in(Yh guestFn_fq_inv)in lazymatch form with DecCall ?key ?shape ?fn ?es ?tail=>destruct(YTx s t key shape fn es tail _(or_intror(ex_intro _ ret eq_refl))Run)as(args&p&ls&sh&inv&u&last&Args&Look&Inv&Tail&_)end.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "modinv_bin")=Some([(strlit "a",YhN);(strlit "m",YhN)],(inverse_body,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Inv with evaluate(_,?entry)=_=>pose proof(YaTX entry u n inv C)as H end.
destruct H as(x&X&Rep);[exists av;split;[|exact An]|exists(quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665));split;[|do 4 eexists;split;reflexivity]|exact Pos|exact Inv|].
1,2:cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
exists x;split;[exact Rep|].
lazymatch type of Tail with evaluate(panLang.Call None ?fn ?es,?st)=_=>set(mid:=st)in*;destruct(YaU6 mid last fn es ret Tail)as(vs&q&bindings&shape&done_&Vs&Found&Mul)end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inv)C).
cbn[extra.OPT_MMAP eval mid set_var set_locals locals]in Vs;rewrite FLOOKUP_UPDATE in Vs;injection Vs as<-.
assert(Dm:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_mul,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in Found;rewrite Cm,Dm in Found;destruct(_&&_)%bool;[injection Found as<- <- <-|discriminate Found].
destruct X as(a&b&c&d& -> & <-).
lazymatch type of Mul with evaluate(_,?entry)=_=>eapply(YaU5 entry done_ a b c d(n2w 12812017116984455391) (n2w 7129779742913871286) (n2w 17257524443456604923) (n2w 2377177743836652868))end;[exact Cm| | |exact(proj1 Rep)|vm_compute;reflexivity|exact Mul].
all:unfold Yjg;cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary YaU9 n ret top:YaU7 n ret ->top<Yik ->n<Yik ->exists inverse,number ret inverse/\ inverse<Yik/\ bn_mul(bn_mul top inverse)n=top.
Proof.
intros(x& (Bound&Eq) &Value)T Nn;exists(bn_mul x Y5A);split;[exact Value|split].
- exact(proj1(YaRz x Y5A Bound ltac:(vm_compute;reflexivity))).
- exact(YaS2 top n x T Nn Bound ltac:(rewrite N.mul_comm;exact Eq)).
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
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 Qa1a QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa20 Qa2J Qa2O QvM QfV QaC Qa2T QhC Qa2U Qa2X.
Definition Yxc {F} (s:state 64 F)base slot n:=exists a b c d,limbs_value[a;b;c;d]=n/\ Yvj s base slot 0=panSem.Word a/\ Yvj s base slot 1=panSem.Word b/\ Yvj s base slot 2=panSem.Word c/\ Yvj s base slot 3=panSem.Word d.
Lemma YaUA {F} (s:state 64 F)addr base slot n v:eval s addr=Some(ValWord(base+n2w(32*slot))%w) ->Yxc s base slot n ->eval s(panLang.Load YhN addr)=Some v ->number v n.
Proof.
intros A(a&b&c&d&Num&M0&M1&M2&M3)E;cbn[eval]in E;rewrite A in E;destruct(is_wf_shape _ _)in E;[|discriminate E].
cbn[ValWord YhN mem_load mem_load_f]in E.
repeat match type of E with context[classical_dec ?P]=>destruct(classical_dec P)in E;[|discriminate E]end.
unfold Yvj in*.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in E.
repeat rewrite<-WORD_ADD_ASSOC in E;repeat rewrite word_add_n2w in E.
rewrite N.add_0_r in M0;rewrite M0 in E.
change(8*1)with 8 in M1;change(8*2)with 16 in M2;change(8*3)with 24 in M3.
change(8+8)with 16 in E;change(8+16)with 24 in E;rewrite M1,M2,M3 in E;injection E as<-;exists a,b,c,d;auto.
Qed.
Lemma YaUB {F} (s t:state 64 F)q b p l shape v av bv:number av q ->number bv b ->q<Yik ->b<Yik ->code s=Yi ->lookup_code(code s) (strlit "fq_mul") [av;bv]=Some(p,(l,shape)) ->evaluate(p,set_locals l(dec_clock s))=(Some(panSem.Return v),t) ->number v(bn_mul q b).
Proof.
intros(a&b0&c&d& -> & <-) (e&f&g&h& -> & <-)Q B C L E.
assert(D:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_mul,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply(YaU5(set_locals _(dec_clock s))t a b0 c d e f g h v C);[| |exact Q|exact B|exact E];reflexivity.
Qed.
Lemma Y4t {F} (s t:state 64 F)base i n:memory t=memory s ->Yxc s base i n ->Yxc t base i n.
Proof. unfold Yxc,Yvj;intros ->;auto. Qed.
Theorem YaUC {F} (s t:state 64 F)dst src shift i quotient lead top:code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->Yqb s(strlit "q")quotient ->Yxc s src i lead ->Yxc s dst(shift+i)top ->quotient<Yik ->lead<Yik ->bn_mul quotient lead=top ->shift+i<13 ->evaluate(snd YMG,s)=(None,t) ->forall j k,j<13 ->k<4 ->Yvj t dst j k=if j=?shift+i then panSem.Word(n2w 0)else Yvj s dst j k.
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Lb Product Bound Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUA s YaTI src i lead bi);[|exact Lead|exact Read].
unfold YaTI;rewrite(Yvy _ _ _ _ _ 32 B I);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YaUB sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr;rewrite Product in Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(Yd3 _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUA sp YaTQ dst(shift+i)top ai(YaTU sp dst shift i Da Ss Ii));[apply(Y4t s);assumption|exact Ai]. }
assert(Post:forall j k,j<13 ->k<4 ->Yvj fin dst j k=if j=?shift+i then panSem.Word(n2w 0)else Yvj sa dst j k).
{ apply(YaTV sa fin top dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | | | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii. }
intros j k J K;specialize(Post j k J K);unfold Yvj in*;cbn[YcX set_locals memory sa sp set_var]in*;rewrite Memory in Post;exact Post.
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
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qir Qa2O QaZ QvM QfV Qaj QaC Qa2T Qdb Qa2U Qa2X Qa7.
Lemma YaUD {F} (s t:state 64 F)key f es params body sh:FLOOKUP(code s)f=Some(params,(body,sh)) ->evaluate(panLang.Call(Some(Some(Local,key),None))f es,s)=(None,t) ->exists v,FLOOKUP(locals t)key=Some v/\ shape_of v=sh.
Proof.
intros D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];unfold lookup_code in E;rewrite D in E;destruct(_&&_)%bool;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u];try destruct r;try discriminate E.
destruct(bool_decide _)eqn:Sh;cbn[negb]in E;[|discriminate];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
exists v;split;[cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|apply bool_decide_spec in Sh;exact Sh].
Qed.
Definition YaUE(base addr:word 64)j:=forall k,k<4 ->addr<>(base+n2w(32*j+8*k))%w.
Lemma YaUF {F} (s t:state 64 F)base shift i:code s=Yi ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->evaluate(YaTT,s)=(None,t) ->forall addr,YaUE base addr(shift+i) ->memory t addr=memory s addr.
Proof.
intros C A S I E addr Out.
destruct(Ya5 _ _ _ _ E)as(mid&Sub&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Store&Inc).
assert(D:FLOOKUP(code s) (strlit "fq_sub")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_sub,YhN)))by(rewrite C;vm_compute;reflexivity).
destruct(YaUD _ _ _ _ _ _ _ _ D Sub)as(v&Val&Shape).
destruct(YGR v Shape)as(a&b&c&d& ->).
destruct(YaMP _ _ _ _ _ Sub)as(args&p&ls&sh&ret&done_&Args&Look&R&Loc).
assert(At:eval mid YaTQ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTU;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YVf F(arithmetic_function 2) (Yt3 2)YaTR ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@YgH F _ Yh3 YaTS eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
rewrite End,(YaSm mid z YaTQ(Var Local(strlit "ai"))base _ a b c d At Val Store addr),Frame.
cbn[limb_writes written_value].
set(j:=shift+i)in*.
assert(O0:addr<>(base+n2w(32*j))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite<-N.add_assoc;repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.
Theorem YaUG {F} (s t:state 64 F)base shift i:code s=Yi ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->evaluate(snd YMG,s)=(None,t) ->forall addr,YaUE base addr(shift+i) ->memory t addr=memory s addr.
Proof.
intros C A Sh I E addr Out;destruct(Yd3 _ _ _ _ _ _ E)as(bi&u&Read&Bind& ->).
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&shape&prod&z&last&Vs&Look&Mul&Decl& ->).
destruct(Yd3 _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
assert(Memory:memory z=memory s).
{ change(code s)with(code(set_var(strlit "bi")bi s))in C;rewrite C in Look.
exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock(set_var(strlit "bi")bi s)))z _ C Mul)). }
lazymatch type of Write with evaluate(_,?st)=_=>set(sa:=st)in*end.
assert(Fmem:=YaUF sa fin base shift i(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Args:Ya sa(strlit "a")base/\ Ya sa(strlit "s") (n2w shift) /\ Ya sa(strlit "i") (n2w i)).
{ unfold sa,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Da&Ds&Di);specialize(Fmem Da Ds Di Write addr Out).
change(memory fin addr=memory s addr);change(memory fin addr=memory z addr)in Fmem;rewrite Memory in Fmem;exact Fmem.
Qed.
End Qa2a.
Module QcL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa1 QbC Q7F Qa0X Qf0 Qa1I Qa1C Q5o Qa0z Qa18 Qar QgX.
Definition YaUH {F} (s:state 64 F)fp:=exists hp sp,YaH s hp fp sp/\ YbD hp fp sp.
Lemma YaUI {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->YaUH t fp.
Proof.
intros(M&P&O&Top&Md&Ch&Own&Kind)Run.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Room:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Size)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)as(next&m&_&Pt&Ot&_);exists next,sp;auto.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->);exists hp,sp;auto.
+destruct f as[|slot].
*destruct(YaFy s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md ltac:(lia)Cap Ch Run)as(prev&_&_&_&Pt&Ot&_);exists(Yac hp(n2w 56)),sp;exact(conj Pt Ot).
*destruct(proj1 Own)as(br&Br&Safe).
destruct(YaFq s t hp fp sp scratchEnd br root child slot fs(w2n sp-w2n fp)M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(top&frames&mode&_&_&Pt&_);exists hp,sp;auto.
- destruct(YaHb s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &m&_&Pt&Ot&_).
exists next,sp';auto.
Qed.
Fixpoint falls_through(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>falls_through q|Seq x y|If _ x y=>falls_through x&&falls_through y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|_=>ordinary_code p end.
Lemma YiM {F} p:falls_through p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBY r.
Proof.
induction p;cbn[falls_through];intros H st t r E;try solve[exact(YaBZ _ H _ _ _ E)|discriminate H].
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
Lemma YaUJ {F} (s t:state 64 F)r:evaluate(snd YhK,s)=(r,t) ->YaBY r.
Proof. apply YiM;vm_compute;reflexivity. Qed.
Import Qg2.
Lemma witness_scan_frame {F} rank(s:state 64 F)fp:Y4O s rank ->YaUH s fp ->forall r t,evaluate(witness_scan,s)=(r,t) ->successful r ->r=None/\ YaUH t fp.
Proof.
revert s;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s ranked frame r t E good.
destruct ranked as[(-> &stop)|(hp&fp' &sp&root&fs&mode&config& ->)].
- rewrite(YaA8 s stop)in E;injection E as<- <-;auto.
- assert(same:fp'=fp).
{ destruct frame as(h&sp0& (_&Fp&_) &_).
destruct config as(_& (_&Fp' &_) &_);rewrite Fp in Fp';injection Fp' as ->;reflexivity. }
subst fp'. unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst YhK))as[[[v]| | ]|];try solve[injection E as<- _;contradiction].
destruct(bool_decide _);[injection E as<- <-;auto|].
destruct(clock s=?0);[injection E as<- _;contradiction|].
destruct(evaluate(snd YhK,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUJ _ _ _ B)as exit;destruct res;try contradiction;injection E as<- _;contradiction.
+destruct(YaHt(dec_clock s)u hp fp sp root fs mode config B)as(n&lt&next).
exact(IH n lt u next(YaUI(dec_clock s)u hp fp sp root fs mode config B)r t E good).
Qed.
Definition YaUK {F} (s:state 64 F)p fp:=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->YaUH t fp.
Lemma YaUL {F} p(s:state 64 F)fp:after_declarations s p(fun u=>YaUK u(drop_declarations p)fp) ->YaUK s p fp.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg&u&V&run& ->).
exact(IH p _(H _ V)v u run).
Qed.
Theorem YaUM {F} (s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YaUK s(Yh guestFn__decode_witness_node_body)fp.
Proof.
intros M P O;apply YaUL.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YaUK.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4O entry(Yph(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(start:YaUH entry fp)by(exists hp,sp;split;assumption).
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as eq _;subst res;destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(bad&_);discriminate bad.
- destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(_&done).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact done.
Qed.
End QcL.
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
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2T Qa2X Qa7 Qdo Qa1 QaN QcL Qf0.
Definition YaUN:=While(fst YMG) (snd YMG).
Lemma YaUO {F} (s:state 64 F)n i:Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w i) ->n<13 ->i<=13 ->eval s(fst YMG)=Some(ValWord(if i<=?n then n2w 1 else n2w 0)).
Proof.
intros D I N B;change(fst YMG)with(@Cmp 64 NotLower(Var Local(strlit "db")) (Var Local(strlit "i"))).
cbn[eval];rewrite D,I;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.ltb_spec n i),(N.leb_spec i n);try lia;reflexivity.
Qed.
Lemma YaUP {F} n(P:N->state 64 F->Prop) :n<13 -> (forall i(s t:state 64 F),i<=n ->Ya s(strlit "i") (n2w i) ->P i s ->evaluate(snd YMG,dec_clock s)=(None,t) ->P(i+1)t) ->forall(s t:state 64 F)i r,Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w i) ->i<=n+1 ->P i s -> (r=None \/exists v,r=Some(panSem.Return v)) ->evaluate(YaUN,s)=(r,t) ->r=None/\ P(n+1)t.
Proof.
intros Cap Step s;remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K t i r D I B Inv Good E;unfold YaUN in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaUO _ _ _ D I Cap ltac:(lia))in E.
destruct(N.leb_spec i n)as[Active|Over];[|change((None,s)=(r,t))in E;injection E as<- <-;replace(n+1)with i by lia;auto].
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Zero;[destruct Good as[->|[rv ->]];discriminate E|apply N.eqb_neq in Zero].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YMG,dec_clock s))as[out u]eqn:Body.
pose proof(YiM(snd YMG)eq_refl(dec_clock s)u out Body)as Flow.
destruct out as[exit|];[destruct exit;try contradiction;destruct Good as[->|[rv ->]];discriminate E|].
assert(Next:Ya u(strlit "i") (n2w(i+1))).
{ pose proof(YhI(strlit "i") (snd YMG)1 eq_refl(dec_clock s) (n2w i)I)as Nxt;rewrite Body in Nxt;rewrite<-word_add_n2w;exact Nxt. }
assert(Db:Ya u(strlit "db") (n2w n)).
{ unfold Ya;rewrite(Ybg(strlit "db") (snd YMG)eq_refl _ _ _ Body Logic.I);exact D. }
pose proof(evaluate_clock _ _ _ _ Body)as Time;cbn[clock dec_clock set_clock]in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(i+1)r Db Next ltac:(lia) (Step _ _ _ Active I Inv Body)Good E).
Qed.
Lemma YaUQ {F} n(P:N->state 64 F->Prop) (s t:state 64 F)ret:n<13 ->Ya s(strlit "db") (n2w n) ->P 0(set_var(strlit "i")(ValWord(n2w 0))s) -> (forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YMG,dec_clock u)=(None,v) ->P(i+1)v) ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->exists last,P(n+1)last/\ memory t=memory last.
Proof.
intros Cap Db Start Step E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin&V&Body& ->);injection V as<-.
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
lazymatch type of Body with context[evaluate(?p,?u)]=>change(evaluate(p,u))with(evaluate(YaUN,entry))in Body end.
destruct(evaluate(YaUN,entry))as[r last]eqn:L.
assert(Good:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Body as ->_;eauto|auto]. }
assert(D:Ya entry(strlit "db") (n2w n) /\ Ya entry(strlit "i") (n2w 0)).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct D as[D I];destruct(YaUP n P Cap Step entry last 0 r D I ltac:(lia)Start Good L)as[->Post].
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;destruct(_<=?_)in Body;[injection Body as<- <-|discriminate Body].
exists last;auto.
Qed.
End Qa2b.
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
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2J Qa2O QvM Qa2T Qa2X Qa2Z Qa7 Qa2a QaN Qf0 Qa2b Qaa.
Lemma YaUR base j k slot:j<13 ->k<4 ->slot<13 ->j<>slot ->YaUE base(base+n2w(32*j+8*k))%w slot.
Proof.
intros J K B Diff l L Eq;apply YdI in Eq;try(change(dimword 64)with 18446744073709551616);lia.
Qed.
Definition YCy(dst src:word 64) :=forall i j k,i<13 ->j<13 ->k<4 ->YaUE dst(src+n2w(32*j+8*k))%w i.
Lemma YaUS dst src:w2n dst+416<=dimword 64 ->w2n src+416<=dimword 64 -> (w2n dst+416<=w2n src \/w2n src+416<=w2n dst) ->YCy dst src.
Proof.
intros D S Gap i j k I J K l L Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Lemma YaUT {F} (s t:state 64 F)base i n: (forall k,k<4 ->Yvj t base i k=Yvj s base i k) ->Yxc s base i n ->Yxc t base i n.
Proof.
intros T(a&b&c&d&V&A&B&C&D);exists a,b,c,d;rewrite !T by lia;auto.
Qed.
Definition division_args {F} (s:state 64 F)dst src shift q:=code s=Yi/\ Ya s(strlit "a")dst/\ Ya s(strlit "b")src/\ Ya s(strlit "s") (n2w shift) /\ Yqb s(strlit "q")q.
Lemma YaUU {F} (s t:state 64 F)dst src shift q:division_args s dst src shift q ->evaluate(snd YMG,dec_clock s)=(None,t) ->division_args t dst src shift q.
Proof.
intros(C&A&B&Sh&v&Q&V)E;unfold division_args.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
unfold Ya;split;[rewrite(Ybg(strlit "a") (snd YMG)eq_refl _ _ _ E Logic.I);exact A|].
split;[rewrite(Ybg(strlit "b") (snd YMG)eq_refl _ _ _ E Logic.I);exact B|].
split;[rewrite(Ybg(strlit "s") (snd YMG)eq_refl _ _ _ E Logic.I);exact Sh|].
exists v;split;[rewrite(Ybg(strlit "q") (snd YMG)eq_refl _ _ _ E Logic.I);exact Q|exact V].
Qed.
Definition YaUV {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=division_args s dst src shift q/\ Yxc s src n lead/\ (if i<=?n then Yxc s dst(shift+n)top else forall k,k<4 ->Yvj s dst(shift+n)k=panSem.Word(n2w 0)) /\ forall j k,shift+n<j<13 ->k<4 ->Yvj s dst j k=Yvj orig dst j k.
Lemma YaUW {F} (orig s t:state 64 F)dst src shift n q lead top i:shift+n<13 ->YCy dst src ->q<Yik ->lead<Yik ->bn_mul q lead=top ->i<=n ->Ya s(strlit "i") (n2w i) ->YaUV orig dst src shift n q lead top i s ->evaluate(snd YMG,dec_clock s)=(None,t) ->YaUV orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q L Product Active I(Args&Src&Top&High)Run.
pose proof(YaUU _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C&A&B&Sh&Qn).
pose proof(YaUG(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YaUT s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+destruct(N.leb_spec(i+1)n)as[Earlier|Last].
*apply(YaUT s);[intros k K;apply Frame,YaUR;lia|exact Top].
*assert(i=n)by lia;subst i;intros k K.
pose proof(YaUC(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q L Product Cap Run(shift+n)k Cap K)as Z.
rewrite N.eqb_refl in Z;exact Z.
+intros j k J K;rewrite<- (High j k J K);apply Frame,YaUR;lia.
Qed.
Theorem YaUX {F} (s t:state 64 F)dst src shift n q lead top ret:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->Yxc s src n lead ->Yxc s dst(shift+n)top ->shift+n<13 ->YCy dst src ->q<Yik ->lead<Yik ->bn_mul q lead=top ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> (forall k,k<4 ->Yvj t dst(shift+n)k=panSem.Word(n2w 0)) /\ (forall j k,shift+n<j<13 ->k<4 ->Yvj t dst j k=Yvj s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q L Product E.
set(P:=YaUV s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YaUV;destruct Args as(C&A&B&Sh&v&V&Val).
split;[unfold division_args,Ya,Yqb;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YaUQ n P s t ret ltac:(lia)D Start(fun i u v=>YaUW s u v dst src shift n q lead top i Cap Disjoint Q L Product)E)as(last&Post&Mem).
destruct Post as(_&_&Zero&High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
unfold Yvj in*;rewrite Mem;auto.
Qed.
End Qa2c.
Module Qa2d.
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
Import QT QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0c Qa0b Qa27 Qk9.
Local Opaque evaluate.
Definition zero_parts:=match zero_bytes with Dec _ _ _(Seq(While g b)_)=>(g,b)|_=>(Const(n2w 0),panLang.Skip)end.
Definition YaUY(bs:list(word 64)) :word 64:=if List.forallb(fun w=>bool_decide(w=n2w 0))bs then n2w 1 else n2w 0.
Lemma YaUZ {F} (s:state 64 F)p i byte:Ya s(strlit "p")p ->Ya s YEt i ->prefix_byte s(p+i)%w byte ->evaluate(snd zero_parts,s)=if decide(byte=n2w 0)then(None,set_var YEt(ValWord(YaB2 i))s)else(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros P I(raw&Read& ->).
set(byte:=w2w raw:word 64).
set(e:=LoadByte(Op Add[Var Local(strlit "p");Var Local YEt]):exp 64).
assert(A:eval s e=Some(ValWord byte)).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YEt])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord byte));rewrite(Ya7q _ _ _ _ _ P I);cbn[ValWord];rewrite Read;reflexivity. }
change(snd zero_parts)with(Seq(If(Cmp NotEqual e(Const(n2w 0))) (panLang.Return(Const(n2w 0)))panLang.Skip) (Assign Local YEt(QU.increment YEt(n2w 1)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord(if decide(byte=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold e;rewrite A;cbn[word_cmp ValWord];unfold bool_decide;repeat destruct(decide _);congruence||reflexivity. }
rewrite G;fold byte;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body];change(eval _(QU.increment YEt(n2w 1)))with(eval s(QU.increment YEt(n2w 1)));rewrite(QU.Ybj _ _ _ _ I),(YaQI s _ _ _ I);reflexivity.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YaUa {F} bs(s:state 64 F)p i n:Ya s(strlit "p")p ->Ya s YEt i ->Ya s(strlit "n")n ->w2n i+N.of_nat(List.length bs)=w2n n ->length_bytes s p i bs ->checks s(While(fst zero_parts) (snd zero_parts)) (fun _=>YaUY bs=n2w 1) (fun v=>v=ValWord(YaUY bs)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes r t E;change(fst zero_parts)with(Cmp Lower(Var Local YEt) (Var Local(strlit "n")):exp 64)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local YEt) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(D:(w2n i<? w2n n)=false)by(apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change((None,s)=(r,t))in E;injection E as<- <-;reflexivity.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUZ(dec_clock s)p i b P I Byte)in E.
unfold YaUY;cbn[List.forallb];unfold bool_decide;destruct(decide(b=n2w 0))as[Z|NZ];cbn[andb].
+set(u:=set_var YEt(ValWord(YaB2 i)) (dec_clock s))in*.
eapply(IH u(YaB2 i));[| | | | |exact E].
*unfold u,Ya,YEt;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YEt;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB2,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB3 s);[reflexivity|reflexivity|reflexivity|exact Rest].
+injection E as<- <-;reflexivity.
Qed.
Theorem YaUb {F} (s t:state 64 F)p n bs v:Ya s(strlit "p")p ->Ya s(strlit "n")n ->N.of_nat(List.length bs)=w2n n ->length_bytes s p(n2w 0)bs ->evaluate(zero_bytes,s)=(Some(panSem.Return v),t) ->v=ValWord(YaUY bs).
Proof.
intros P L Width Bytes E.
assert(H:checks s zero_bytes(fun _=>False) (fun x=>x=ValWord(YaUY bs))).
{ apply Ya84;intros i[= <-];apply Ya7z.
set(st:=set_var YEt(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YEt(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YEt;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(YaUa bs st p(n2w 0)n P' I L' Width(YaB3 s st _ _ _ eq_refl eq_refl eq_refl Bytes)r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];apply Ya83;intros x[= <-];rewrite Post;reflexivity. }
exact(H _ _ E).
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
Import QT QN QU.
Open Scope N_scope.
Import Qa0c Qa0b Qk9 Qa21 Qa2d QhC QkO Qaj Qdb.
Local Opaque evaluate Yi.
Definition YaUc {F} (s:state 64 F)base index bytes:=N.of_nat(List.length bytes)=32/\ length_bytes s(Yg1 base index 32) (n2w 0)bytes.
Lemma YaUd:FLOOKUP Yi(strlit "is_zero_bytes")=Some([(strlit "p",One);(strlit "n",One)],(zero_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YaUe {F}:@Y59 F YaP6.
Proof.
apply(@YgH F(grant(strlit "is_zero_bytes")no_reads)).
- apply Ya8i;[apply Yh3|];apply(Ya8h no_reads _ _ _ _ YaUd Yh3);reflexivity.
- reflexivity.
Qed.
Lemma YaUf {F} (s t:state 64 F)p i bs r:code s=Yi ->Ya s(strlit "a")p ->Ya s YaP4 i ->YaUc s p i bs ->r=None \/ (exists v,r=Some(panSem.Return v)) ->evaluate(YaP5,s)=(r,t) ->r=if decide(YaUY bs=n2w 0)then Some(panSem.Return(ValWord i))else None.
Proof.
intros C A I[Width Bytes]Good E.
unfold YaP5 in E;cbn[Yh guestFn_fq_poly_deg body]in E.
destruct(YTx _ _ _ _ _ _ _ _ Good E)as(args&pc&ls&sh&ret&u&last&Args&Lookup&Call&Tail&End).
change(extra.OPT_MMAP(eval s) [indexed_address(strlit "a")YaP4 32;Const(n2w 32)]=Some args)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Yvy _ _ _ _ _ 32 A I)in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,YaUd in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- <- <-.
match type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ptr:Ya entry(strlit "p") (Yg1 p i 32) /\ Ya entry(strlit "n") (n2w 32)).
{ unfold Ya,entry;change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord(Yg1 p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "p")=Some(ValWord(Yg1 p i 32)) /\ FLOOKUP(FEMPTY|+ (strlit "p",ValWord(Yg1 p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite !FLOOKUP_UPDATE;auto. }
destruct Ptr as[P Nn];pose proof(YaUb entry u _ _ bs _ P Nn Width(YaB3 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)Call)as ->.
set(st:=set_var(strlit "z") (ValWord(YaUY bs)) (set_locals(locals s)u))in*.
assert(Z:Ya st(strlit "z") (YaUY bs))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ii:Ya st YaP4 i)by(unfold st,Ya,YaP4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
assert(G:eval st(Cmp Equal(Var Local(strlit "z")) (Const(n2w 0)))=Some(ValWord(if decide(YaUY bs=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Z;cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);reflexivity. }
rewrite G in Tail;destruct(decide _)in*.
- change(evaluate(panLang.Return(Var Local YaP4),st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Ii in Tail;injection Tail as<- _;reflexivity.
- change(evaluate(panLang.Skip,st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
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
Import QT QN QU Qa0M.
Open Scope N_scope.
Import Qa0c Qa0b Qa27 Qa21 Qa2d QkO Qa2e Qdo QK3 QCq QaN.
Local Opaque evaluate Yi.
  Fixpoint coefficient_view {F} (s:state 64 F)p(count:word 64) (cs:list(list(word 64))) :=match cs with[]=>True|bs::rest=>let i:=(count-n2w 1)%w in YaUc s p i bs/\ coefficient_view s p i rest end.
Fixpoint first_nonzero(count:word 64) (cs:list(list(word 64))) :option(word 64) :=match cs with[]=>None|bs::rest=>let i:=(count-n2w 1)%w in if decide(YaUY bs=n2w 0)then Some i else first_nonzero i rest end.
Lemma YaUg {F} (s t:state 64 F)base cs:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->forall w,coefficient_view s base w cs ->coefficient_view t base w cs.
Proof.
intros M D B;induction cs as[|b cs IH];intros w H;[exact I|];destruct H as[[Width Bytes]Tail];split.
- split;[exact Width|eapply YaB3;eassumption].
- apply IH,Tail.
Qed.
Lemma YaUh {F} (s t:state 64 F)p w bs r:code s=Yi ->Ya s(strlit "a")p ->Ya s YaP4 w ->YaUc s p(w-n2w 1)%w bs ->r=None \/ (exists v,r=Some(panSem.Return v)) ->evaluate(YaP6,s)=(r,t) ->r=if decide(YaUY bs=n2w 0)then Some(panSem.Return(ValWord(w-n2w 1)%w))else None.
Proof.
intros C A W[Width Bytes]Good E;unfold YaP6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(YyE _))in E.
cbn[YyE evaluate_body]in E.
assert(V:eval s(Op Sub[Var Local YaP4;Const(n2w 1)])=Some(ValWord(w-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite W;reflexivity).
rewrite V,(YaQI _ _ _ _ W)in E.
set(mid:=set_var YaP4(ValWord(w-n2w 1)%w)s);change(evaluate(YaP5,mid)=(r,t))in E.
eapply(YaUf mid t p _ bs r C);[| | |exact Good|exact E].
- unfold mid,Ya,YaP4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Width|eapply(YaB3 s);[reflexivity|reflexivity|reflexivity|exact Bytes]].
Qed.
Lemma YaUi {F} cs(s:state 64 F)p w:code s=Yi ->Ya s(strlit "a")p ->Ya s YaP4 w ->N.of_nat(List.length cs)=w2n w ->coefficient_view s p w cs ->checks s YaP7(fun _=>first_nonzero w cs=None) (fun v=>exists d,first_nonzero w cs=Some d/\ v=ValWord d).
Proof.
revert s w;induction cs as[|b cs IH];intros s w C A W Len View r t E;unfold YaP7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(positive_guard YaP4)=Some(ValWord(if 0<? w2n w then n2w 1 else n2w 0)))by(cbn[positive_guard eval];rewrite W;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(B:(0<? w2n w)=false)by(apply N.ltb_ge;cbn in Len;lia).
rewrite B in E;change((None,s)=(r,t))in E;injection E as<- <-;reflexivity.
- change(N.of_nat(Datatypes.S(List.length cs))=w2n w)in Len;rewrite Nat2N.inj_succ in Len.
assert(B:(0<? w2n w)=true)by(apply N.ltb_lt;lia);rewrite B in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaP6,dec_clock s))as[out u]eqn:Step;destruct View as[[Width Bytes]Rest].
assert(Byte:YaUc(dec_clock s)p(w-n2w 1)%w b)by(split;[exact Width|exact(YaB3 s(dec_clock s)_ _ _ eq_refl eq_refl eq_refl Bytes)]).
destruct out as[exit|];[destruct exit|];try solve[injection E as<- <-;exact Logic.I].
+exfalso;exact(break_free_sound YaP6 eq_refl _ _ Step).
+exfalso;pose proof(YhI(strlit "a")YaP6 0 eq_refl(dec_clock s)p A)as K;rewrite Step in K;exact K.
+injection E as<- <-;pose proof(YaUh(dec_clock s)u p w b _ C A W Byte(or_intror(ex_intro _ _ eq_refl))Step)as H;cbn[first_nonzero];destruct(decide _)in*;[injection H as ->;eexists;auto|discriminate H].
+pose proof(YaUh(dec_clock s)u p w b _ C A W Byte(or_introl eq_refl)Step)as H;cbn[first_nonzero];destruct(decide _)in*;[discriminate H|].
pose proof(YaUe(dec_clock s)u _ C Step)as Mem;apply(f_equal fst)in Mem.
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Endian&_).
refine(IH u(w-n2w 1)%w _ _ _ _ _ r t _);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)| | | | |exact E].
*unfold Ya;rewrite(Ybg(strlit "a")YaP6 eq_refl _ _ _ Step I);exact A.
*exact(YaKG YaP4 YaP5(dec_clock s)u w _ W eq_refl Step I).
*rewrite word_sub_w2n;[change(N.of_nat(List.length cs)=w2n w-1);lia|rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n w);lia].
*exact(YaUg s u p cs Mem Dom Endian _ Rest).
Qed.
Definition YaUj(d:option(word 64)):=match d with Some w=>w|None=>(n2w 0-n2w 1)%w end.
Theorem YaUk {F} (s t:state 64 F)p w cs v:code s=Yi ->Ya s(strlit "a")p ->Ya s(strlit "n")w ->N.of_nat(List.length cs)=w2n w ->coefficient_view s p w cs ->evaluate(Yh guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->v=ValWord(YaUj(first_nonzero w cs)).
Proof.
intros C A W Len View E.
assert(H:checks s(Yh guestFn_fq_poly_deg) (fun _=>False) (fun v=>v=ValWord(YaUj(first_nonzero w cs)))).
{ apply Ya84;intros x Init;cbn[eval]in Init;rewrite W in Init;injection Init as<-.
apply Ya7z;set(st:=set_var YaP4(ValWord w)s).
assert(V:Ya st(strlit "a")p/\ Ya st YaP4 w)by(unfold st,Ya,YaP4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct V as[P I];intros r u R;pose proof(YaUi cs st p w C P I Len(YaUg s st p cs eq_refl eq_refl eq_refl _ View)r u R)as Post.
destruct r as[res|];[destruct res;try exact Logic.I;destruct Post as(d&D& ->);rewrite D;reflexivity|].
apply Ya83;intros z[= <-];rewrite Post;reflexivity. }
exact(H _ _ E).
Qed.
End Qa2f.
Module Qa2g.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa25 Qa2H Qa20 Qa2K Qa2O Qa2Q Qa2X Qa7 Qf0.
Definition YaUl:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Definition YaUm:exp 64:=panLang.RStruct[panLang.Const(n2w 4332616871279656263);panLang.Const(n2w 10917124144477883021);panLang.Const(n2w 13281191951274694749);panLang.Const(n2w 3486998266802970665)].
Lemma YaUn:number YaUl Yik.
Proof. do 4 eexists;split;reflexivity. Qed.
Definition YaUo:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");YaUm]:prog 64.
Lemma YaUp {F} (s t:state 64 F)d v:code s=Yi ->Yqb s(strlit "d")d ->evaluate(Seq YaUo(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->number v((d+Yik)mod YXD).
Proof.
intros C(dv&D&Num)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaUo,s))as[[res|]u]eqn:Step.
- injection E as ->_;exfalso;exact(YaMR _ _ _ _ _ _ Step).
- destruct(YaMP _ _ _ _ _ Step)as(args&p&ls&sh&w&z&A&L&Run&Slots).
cbn[extra.OPT_MMAP eval YaUm]in A;rewrite D in A;injection A as<-.
set(st:=set_var(strlit "m")YaUl s).
pose proof(@YaRt F st(strlit "d") (strlit "m")d Yik[dv;YaUl]p ls sh w z C)as H.
assert(Out:number w((d+Yik)mod YXD)).
{ apply H;[exists dv;split;[|exact Num]|exists YaUl;split;[|exact YaUn]| |exact L|].
1,2:unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
- unfold st;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,D;reflexivity.
- unfold st;exact Run. }
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Slots,FLOOKUP_UPDATE in E.
change((if size_of_sh_with_ctxt(structs u)(shape_of w)<=?32 then(Some(panSem.Return w),empty_locals u)else(Some Error,u))=(Some(panSem.Return v),t))in E.
destruct(size_of_sh_with_ctxt(structs u)(shape_of w)<=?32);[injection E as ->_;exact Out|discriminate E].
Qed.
Theorem YaUq {F} (s t:state 64 F)x y v:code s=Yi ->Yqb s(strlit "a")x ->Yqb s(strlit "b")y ->x<Yik ->y<Yik ->evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(Y6H x y Yik).
Proof.
intros C X Y Xb Yb E;unfold Y6H;destruct(N.ltb_spec x y)as[Lt|Ge];[|exact(YaSj s t x y v C X Y Ge E)].
cbn[Yh guestFn_fq_sub body]in E.
destruct(YTx _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP0 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
rewrite(proj2(N.ltb_lt _ _)Lt)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(YTR true)) (set_locals(locals s)u))in*.
assert(Xm:Yqb mid(strlit "a")x/\ Yqb mid(strlit "b")y).
{ unfold mid,Yqb;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm&Ym).
destruct(YTx _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaRr F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in*.
assert(Cst:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:Yqb st(strlit "d") (YaRq x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(n2w 1)))by(unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If guard YaUo panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
rewrite<-(YaS3 x y Yik Lt Yb Xb ltac:(vm_compute;reflexivity));apply(YaUp st fin _ v Cst Dst).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Rest.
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
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa20 Qa2K Qa2J Qa2O QaZ QvM QfV Qaj QaC Qa2T QhC Qdb Qa7 Qa2g Qa2U Qa2Z Qa2c Qa2a Qa2b.
Lemma YaUr {F} (s t:state 64 F)e exp base i n v:i<13 ->eval s e=Some(ValWord(base+n2w(32*i))%w) ->eval s exp=Some v ->number v n ->evaluate(panLang.Store e exp,s)=(None,t) ->Yxc t base i n.
Proof.
intros I A V(a&b&c&d& -> &Nn)E;exists a,b,c,d;split;[exact Nn|].
unfold Yvj;repeat split;rewrite(YaSn _ _ _ _ _ _ _ _ _ _ I A V E)by(change(dimword 64)with 18446744073709551616;lia).
all:cbn[limb_writes offset_value];repeat match goal with|- context[?x=? ?y]=>destruct(N.eqb_spec x y)end;reflexivity||lia.
Qed.
Theorem YaUs {F} (s t:state 64 F)x y base shift i:code s=Yi ->Yqb s(strlit "ai")x ->Yqb s(strlit "p")y ->x<Yik ->y<Yik ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->shift+i<13 ->evaluate(YaTT,s)=(None,t) ->Yxc t base(shift+i) (Y6H x y Yik).
Proof.
intros C(av&A&An) (pv&P&Pn)Xb Yb Base Sh Id Bound E.
destruct(Ya5 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya5 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMP _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_sub,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y6H x y Yik))by(apply(YaUq entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Xb|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTQ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTU;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YgH F _ Yh3 YaTS eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(Y4t z t);[exact(f_equal fst End)|exact(YaUr mid z YaTQ(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YaUt {F} (s t:state 64 F)dst src shift i quotient lead top:code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->Yqb s(strlit "q")quotient ->Yxc s src i lead ->Yxc s dst(shift+i)top ->quotient<Yik ->lead<Yik ->top<Yik ->shift+i<13 ->evaluate(snd YMG,s)=(None,t) ->Yxc t dst(shift+i) (Y6H top(bn_mul quotient lead)Yik).
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Lb Tb Bound Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUA s YaTI src i lead bi);[|exact Lead|exact Read].
unfold YaTI;rewrite(Yvy _ _ _ _ _ 32 B I);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YaUB sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(Yd3 _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUA sp YaTQ dst(shift+i)top ai(YaTU sp dst shift i Da Ss Ii));[apply(Y4t s);assumption|exact Ai]. }
change(Yxc fin dst(shift+i) (Y6H top(bn_mul quotient lead)Yik)).
apply(YaUs sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact Tb|exact(proj1(YaRz quotient lead Qb Lb))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
Definition YUO {F} (s:state 64 F)base:=forall j,j<13 ->exists x,Yxc s base j x/\ x<Yik.
Lemma YaUu {F} (s t:state 64 F)dst src shift i q:division_args s dst src shift q ->Ya s(strlit "i") (n2w i) ->YUO s dst ->YUO s src ->q<Yik ->shift+i<13 ->YCy dst src ->evaluate(snd YMG,dec_clock s)=(None,t) ->YUO t dst/\ YUO t src.
Proof.
intros(C&A&B&Sh&Qn)I D S Q Cap Apart E.
destruct(D(shift+i)Cap)as(x&X&Xb);destruct(S i ltac:(lia))as(y&Y&Yb).
pose proof(YaUt(dec_clock s)t dst src shift i q y x C A B Sh I Qn Y X Q Yb Xb Cap E)as Stored.
pose proof(YaUG(dec_clock s)t dst shift i C A Sh I E)as Frame.
split;intros j J.
- destruct(N.eq_dec j(shift+i))as[->|Diff].
+exists(Y6H x(bn_mul q y)Yik);split;[exact Stored|].
pose proof(proj1(YaRz q y Q Yb));unfold Y6H;destruct(N.ltb_spec x(bn_mul q y));lia.
+destruct(D j J)as(z&Z&Zb);exists z;split;[apply(YaUT s);[intros k K;apply Frame,YaUR;lia|exact Z]|exact Zb].
- destruct(S j J)as(z&Z&Zb);exists z;split;[apply(YaUT s);[intros k K;apply Frame,Apart;lia|exact Z]|exact Zb].
Qed.
Theorem YaUv {F} (s t:state 64 F)dst src shift n q ret:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->YUO s dst ->YUO s src ->q<Yik ->shift+n<13 ->YCy dst src ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->YUO t dst/\ YUO t src.
Proof.
intros Args Db D S Q Cap Apart E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q/\ YUO u dst/\ YUO u src).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C&A&B&Sh&v&V&Val);unfold P;split;[|auto].
unfold division_args,Yqb,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YMG,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I(Ar&Du&Su)Body;split;[exact(YaUU _ _ _ _ _ _ Ar Body)|exact(YaUu u v dst src shift i q Ar I Du Su Q ltac:(lia)Apart Body)]. }
destruct(YaUQ n P s t ret ltac:(lia)Db Start Step E)as(last& (_&Dt&St) &Mem).
split;intros j J;first[destruct(Dt j J)as(x&X&Xb);exists x;split;[exact(Y4t last t dst j x Mem X)|exact Xb]|destruct(St j J)as(x&X&Xb);exists x;split;[exact(Y4t last t src j x Mem X)|exact Xb]].
Qed.
End Qa2h.
Module QNe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O QvM Qa2X Qa7 Qf0 Qa0b.
Import byte alignment.
Definition YAD {F} (s:state 64 F)base:=forall j k,j<13 ->k<4 ->let p:=(base+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs s p.
Definition YZI {F} (s:state 64 F)base cutoff:=forall j k,cutoff<=j<13 ->k<4 ->Yvj s base j k=panSem.Word(n2w 0).
End QNe.
Module QNw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1f Qa1y Qa2O QaZ QvM QhC Qa2X Qa2Z Qa7 Qf0 Qa2e Qa0c Qa0b Qa2d.
Import byte alignment.
Import QNe.
Definition YaUw {F} (s:state 64 F)base j k:=match Yvj s base j k with panSem.Word w=>w end.
Definition YaUx {F} (s:state 64 F)base j b:word 64:=w2w(get_byte(n2w(b mod 8)) (YaUw s base j(b/8)) (be s)).
Fixpoint sample_bytes(count:nat) (offset:N) (f:N->word 64) :=match count with O=>[]|S k=>f offset::sample_bytes k(offset+1)f end.
Lemma YaUy count off f:List.length(sample_bytes count off f)=count.
Proof. revert off;induction count;intros;cbn;auto. Qed.
Lemma YaUz count off f:List.forallb(fun w=>bool_decide(w=n2w 0)) (sample_bytes count off f)=true<->forall b,off<=b<off+N.of_nat count ->f b=n2w 0.
Proof.
revert off;induction count as[|count IH];intros off;[cbn;split;intros;lia||reflexivity|].
cbn[sample_bytes List.forallb];rewrite Bool.andb_true_iff,bool_decide_spec,IH,Nat2N.inj_succ;split.
- intros[H R]b B;destruct(N.eq_dec off b)as[<-|D];[exact H|apply R;lia].
- intro R;split;[apply R;lia|intros;apply R;lia].
Qed.
Lemma YaV0 {F} (s:state 64 F)base j k:Yvj s base j k=panSem.Word(YaUw s base j k).
Proof. unfold YaUw;destruct(Yvj s base j k);reflexivity. Qed.
Lemma YaV1(x:word8): (w2w x:word 64)=n2w 0 ->x=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold w2w in E;rewrite w2n_n2w,N.mod_small in E by(pose proof(w2n_lt x);change(w2n x<18446744073709551616);change(w2n x<256)in H;lia).
change(w2n x=0)in E;rewrite<-(n2w_w2n x),E;reflexivity.
Qed.
Lemma YaV2 {F} (s:state 64 F)base j b:j<13 ->b<32 ->YAD s base ->prefix_byte s(base+n2w(32*j+b))%w(YaUx s base j b).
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
exists(get_byte(n2w lane) (YaUw s base j k) (be s));split;[|reflexivity].
rewrite Addr;unfold mem_load_byte;rewrite Aligned.
pose proof(YaV0 s base j k)as W;change(memory s p=panSem.Word(YaUw s base j k))in W;rewrite W.
destruct(classical_dec _);[|contradiction];f_equal;rewrite<-(get_byte_cycle(p+n2w lane)%w _ _ ltac:(change(8<=64);lia)).
change(dimindex 64/8)with 8;rewrite Low;reflexivity.
Qed.
Definition YaV3 {F} (s:state 64 F)base j:=sample_bytes 32 0(YaUx s base j).
Lemma YaV4 {F} (s:state 64 F)base j:j<13 ->YAD s base ->YaUc s base(n2w j) (YaV3 s base j).
Proof.
intros J Region;split;[unfold YaV3;rewrite YaUy;reflexivity|].
assert(Run:forall(count:nat)off,off+N.of_nat count<=32 ->length_bytes s(Yg1 base(n2w j)32) (n2w off) (sample_bytes count off(YaUx s base j))).
{ induction count as[|count IH];intros off Room;[exact Logic.I|];rewrite Nat2N.inj_succ in Room;split.
- unfold Yg1;rewrite word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,(N.mul_comm j 32);apply YaV2;try assumption;lia.
- unfold YaB2;rewrite word_add_n2w;apply IH;lia. }
apply Run;reflexivity.
Qed.
Definition Y26 {F} (s:state 64 F)base j:=forall k,k<4 ->Yvj s base j k=panSem.Word(n2w 0).
Lemma YaV5 {F} (s:state 64 F)base j: (forall b,b<32 ->YaUx s base j b=n2w 0) <->Y26 s base j.
Proof.
split.
- intros Z k K;rewrite YaV0;f_equal;apply(word_eq_of_get_byte _ _(be s)).
{ split;[change(8<=64);lia|exists 8;reflexivity]. }
intros lane L;change(lane<8)in L;specialize(Z(lane+k*8)ltac:(lia)).
unfold YaUx in Z;rewrite N.Div0.mod_add,N.div_add in Z by discriminate.
rewrite(N.mod_small _ _ L),(N.div_small _ _ L),N.add_0_l in Z.
rewrite get_byte_n2w_0;apply YaV1,Z.
- intros Zero b B;assert(K:b/8<4)by(apply N.div_lt_upper_bound;lia).
specialize(Zero _ K);rewrite YaV0 in Zero;injection Zero as Z;unfold YaUx;rewrite Z,get_byte_n2w_0;reflexivity.
Qed.
Lemma YaV6 {F} (s:state 64 F)base j:YaUY(YaV3 s base j)=if decide(Y26 s base j)then n2w 1 else n2w 0.
Proof.
unfold YaUY,YaV3;destruct(List.forallb _ _)eqn:All;destruct(decide _)as[Z|NZ];try reflexivity.
- exfalso;apply NZ,YaV5;intros b B;apply(proj1(YaUz 32 0(YaUx s base j))All);change(0<=b<32);lia.
- assert(Good:List.forallb(fun w:word 64=>bool_decide(w=n2w 0)) (sample_bytes 32 0(YaUx s base j))=true).
{ apply YaUz;intros b B;apply(proj2(YaV5 s base j)Z);exact(proj2 B). }
congruence.
Qed.
Lemma YaV7 {F} (s:state 64 F)base j x:Yxc s base j x -> (Y26 s base j<->x=0).
Proof.
intros(a&b&c&d&Nn&A&B&C&D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;subst x;reflexivity.
- intros ->;pose proof(YaMF a b c d Nn)as Dig;injection Dig as -> -> -> ->.
intros k K;assert(k=0 \/k=1 \/k=2 \/k=3)by lia;destruct H as[->|[->|[->| ->]]];assumption.
Qed.
End QNw.
Module QM8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2X Qa7 Qf0 Qa2f Qa0b.
Import byte alignment.
Import QNe QNw.
Fixpoint descending_samples {F} (s:state 64 F)base(n:nat) :=match n with O=>[]|S k=>YaV3 s base(N.of_nat k)::descending_samples s base k end.
Fixpoint highest_slot {F} (s:state 64 F)base(n:nat) :option N:=match n with O=>None|S k=>if decide(Y26 s base(N.of_nat k))then highest_slot s base k else Some(N.of_nat k)end.
Lemma YaV8 k: (n2w(N.of_nat(S k))-n2w 1:word 64)%w=n2w(N.of_nat k).
Proof. rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat k))with(N.of_nat k+1)by lia;rewrite<-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YaV9 {F} (s:state 64 F)base n:YAD s base ->N.of_nat n<=13 ->coefficient_view s base(n2w(N.of_nat n)) (descending_samples s base n).
Proof.
intros A;induction n as[|k IH];intro B;[exact Logic.I|];cbn[descending_samples coefficient_view];rewrite YaV8;rewrite Nat2N.inj_succ in B.
split;[apply YaV4;assumption||lia|apply IH;lia].
Qed.
Lemma YaVA {F} (s:state 64 F)base n:first_nonzero(n2w(N.of_nat n)) (descending_samples s base n)=option_map n2w(highest_slot s base n).
Proof.
induction n as[|k IH];[reflexivity|];cbn[descending_samples highest_slot first_nonzero];rewrite YaV8,YaV6.
destruct(decide(Y26 s base(N.of_nat k)));[exact IH|reflexivity].
Qed.
Lemma YaVB {F} (s:state 64 F)base n:match highest_slot s base n with|Some d=>d<N.of_nat n/\ ~Y26 s base d/\ forall j,d<j<N.of_nat n ->Y26 s base j|None=>forall j,j<N.of_nat n ->Y26 s base j end.
Proof.
induction n as[|k IH];[cbn;intros;lia|];cbn[highest_slot];rewrite Nat2N.inj_succ.
destruct(decide(Y26 s base(N.of_nat k)))as[Z|NZ].
- destruct(highest_slot s base k)as[d|];[destruct IH as(B&H&High);split;[lia|split;[exact H|]]|];intros j J;destruct(N.eq_dec j(N.of_nat k))as[->|D];try exact Z;first[apply High;lia|apply IH;lia].
- split;[lia|split;[exact NZ|intros;lia]].
Qed.
Theorem YaVC {F} (s t:state 64 F)base v:code s=Yi ->Ya s(strlit "a")base ->Ya s(strlit "n") (n2w 13) ->YAD s base ->evaluate(Yh guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) -> (v=ValWord(n2w 0-n2w 1)%w/\ YZI s base 0) \/exists d,d<13/\ v=ValWord(n2w d) /\ ~Y26 s base d/\ YZI s base(d+1).
Proof.
intros C A Nn Access E;pose proof(YaUk s t base(n2w 13) (descending_samples s base 13)v C A Nn ltac:(reflexivity) (YaV9 s base 13 Access ltac:(reflexivity))E)as Eq.
change(n2w 13:word 64)with(n2w(N.of_nat 13):word 64)in Eq;rewrite YaVA in Eq.
pose proof(YaVB s base 13)as Spec;destruct(highest_slot s base 13)as[d|];cbn[option_map YaUj]in Eq.
- destruct Spec as(B&H&High);right;exists d;split;[exact B|split;[exact Eq|split;[exact H|]]].
intros j k J K;apply High;lia.
- left;split;[exact Eq|intros j k J K;apply Spec;lia].
Qed.
End QM8.
Module QNf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa20 Qa2J Qa2O QaZ QvM QfV Qa2T Qa2X Qa2Z Qa7 Qa2a Qf0 Qa2b Qa2c Qa0b.
Import byte alignment.
Import Qa2h QNe QNw.
Import QM8 QaA.
Lemma YaVD {F} (s t:state 64 F)dst src shift n q ret addr:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->shift+n<13 -> (forall j,j<13 ->YaUE dst addr j) ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Args Db Cap Out E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q/\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C&A&B&Sh&v&V&Val);split;[|reflexivity].
unfold division_args,Yqb,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YMG,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I(Ar&Mem)Body;split;[exact(YaUU _ _ _ _ _ _ Ar Body)|].
destruct Ar as(C&A&B&S&Q);rewrite<-Mem;exact(YaUG(dec_clock u)v dst shift i C A S I Body addr(Out(shift+i)ltac:(lia))). }
destruct(YaUQ n P s t ret ltac:(lia)Db Start Step E)as(last& (_&Cell) &Mem);rewrite Mem;exact Cell.
Qed.
Definition YaVE(key:mlstring):=panLang.Call(Some(Some(Local,strlit "d0"),None)) (strlit "fq_poly_deg") [Var Local key;panLang.Const(n2w 13)]:prog 64.
Definition YaVF {F} (s:state 64 F)base(v:panSem.v 64) := (v=ValWord(n2w 0-n2w 1)%w/\ YZI s base 0) \/exists d,d<13/\ v=ValWord(n2w d) /\ ~Y26 s base d/\ YZI s base(d+1).
Lemma YaVG {F} (s t:state 64 F)key base:code s=Yi ->Ya s key base ->YAD s base ->evaluate(YaVE key,s)=(None,t) ->exists v,locals t=locals s|+ (strlit "d0",v) /\ memory t=memory s/\ YaVF s base v.
Proof.
intros C Ptr Access E.
destruct(YaMP _ _ _ _ _ E)as(vs&p&ls&sh&v&z&Args&Look&Callee&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exists v;split;[exact Loc|split].
- exact(f_equal fst(@YVf F(arithmetic_function 2) (Yt3 2) (YaVE key)ltac:(vm_compute;reflexivity)s t _ C E)).
- lazymatch type of Callee with evaluate(_,?entry)=_=>exact(YaVC entry z base v C eq_refl eq_refl Access Callee)end.
Qed.
Definition YaVH:=panLang.Call(Some(None,None)) (strlit "fq_poly_submul") [Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]:prog 64.
Lemma YaVI {F} (s t:state 64 F)dst src d n q:code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d ->Yqb s(strlit "cf")q ->evaluate(YaVH,s)=(None,t) ->exists(entry final:state 64 F)ret,division_args entry dst src(d-n)q/\ Ya entry(strlit "db") (n2w n) /\ memory entry=memory s/\ evaluate(Yh guestFn_fq_poly_submul,entry)=(Some(panSem.Return ret),final) /\ memory t=memory final/\ locals t=locals s.
Proof.
intros C D S D0 D1 Le(v&V&Num)Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&E&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D,S,V,D0,D1 in Args;injection Args as<-.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(Decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",YhN);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?entry)=_=>exists entry,z,ret end;split;[|split;[reflexivity|auto]].
unfold division_args;split;[exact C|split;[reflexivity|split;[reflexivity|split;[|exists v;split;[reflexivity|exact Num]]]]].
change(Some(@ValWord 64(n2w d-n2w n)%w)=Some(ValWord(n2w(d-n))));rewrite Sub;reflexivity.
Qed.
Definition division_tail:=Seq YaVH(YaVE(strlit "r0")).
Definition Y2Y {F} (s:state 64 F)base limit(v:panSem.v 64) := (v=ValWord(n2w 0-n2w 1)%w/\ YZI s base 0) \/exists j,j<limit/\ v=ValWord(n2w j) /\ ~Y26 s base j/\ YZI s base(j+1).
Lemma YaVJ {F} (s t:state 64 F)base d v:memory t=memory s ->YZI s base d ->YaVF s base v ->Y2Y t base d v.
Proof.
intros Mem Z H;unfold YaVF,Y2Y,Y26,YZI,Yvj in*;rewrite Mem.
destruct H as[Neg|(j&J&Eq&NZ&High)];[left;exact Neg|right;exists j;repeat split;try assumption].
destruct(N.lt_ge_cases j d);[assumption|exfalso;apply NZ;intros;apply Z;lia].
Qed.
Lemma YaVK {F} (s t:state 64 F)dst src d n q lead top:code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->Yqb s(strlit "cf")q ->Yxc s src n lead ->Yxc s dst d top ->YUO s dst ->YUO s src ->YCy dst src ->YAD s dst ->q<Yik ->lead<Yik ->bn_mul q lead=top ->YZI s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->exists v,locals t=locals s|+ (strlit "d0",v) /\ Y2Y t dst d v/\ YUO t dst/\ YUO t src/\ Yxc t src n lead.
Proof.
intros C D S D0 D1 Bound Qn Lead Top Rd Rs Apart Access Q L Product High E.
destruct(Ya5 _ _ _ _ E)as(u&Sub&Deg).
destruct(YaVI s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent&fin&ret&Args&Db&Me&R&Mu&Loc).
assert(Sum:d-n+n=d)by lia.
assert(Re:forall base,YUO s base ->YUO ent base).
{ intros base Arr j J;destruct(Arr j J)as(x&X&Xb);exists x;split;[apply(Y4t s);assumption|exact Xb]. }
destruct(YaUv ent fin dst src(d-n)n q ret Args Db(Re _ Rd) (Re _ Rs)Q ltac:(lia)Apart R)as(Td&Ts).
assert(TL:Yxc fin src n lead).
{ apply(YaUT ent);[|apply(Y4t s);assumption].
intros k K;apply(YaVD ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros j J;apply Apart;lia|exact R]. }
assert(Lead':Yxc ent src n lead)by(apply(Y4t s);assumption).
assert(Top':Yxc ent dst(d-n+n)top)by(rewrite Sum;apply(Y4t s);assumption).
destruct(YaUX ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q L Product R)as[Zero Rest];rewrite Sum in Zero,Rest.
assert(Zu:YZI u dst d).
{ intros j k J K;unfold Yvj;rewrite Mu;change(Yvj fin dst j k=panSem.Word(n2w 0)).
destruct(N.eq_dec j d)as[->|Diff];[apply Zero,K|rewrite Rest by lia;unfold Yvj;rewrite Me;apply High;lia]. }
assert(Au:YAD u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YAD in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVG u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[exact(YaVJ u t dst d v Mt Zu Know)|]].
assert(Mem:memory t=memory fin)by(rewrite Mt,Mu;reflexivity).
split;[|split];try exact(Y4t fin t src n lead Mem TL).
all:intros j J;first[destruct(Td j J)as(x&X&Xb);exists x;split;[exact(Y4t fin t dst j x Mem X)|exact Xb]|destruct(Ts j J)as(x&X&Xb);exists x;split;[exact(Y4t fin t src j x Mem X)|exact Xb]].
Qed.
End QNf.
Module QNg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa20 Qa2J Qa2O QaZ QvM QfV QaC QhC Qa2Y Qa2X Qa2Z Qa7 Qa2a Qf0 Qa2c Qa0b.
Import byte alignment.
Import Qa2h QNe.
Import QNf QaO.
Definition YaVL:=panLang.Load YhN(indexed_address(strlit "r0")(strlit "d0")32).
Definition YaVM:exp 64:=Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")].
Definition YaVN:exp 64:=Op Add[Var Local(strlit "q");Panop Mul[YaVM;panLang.Const(n2w 32)]].
Definition division_iteration:=Dec(strlit "top")YhN YaVL(DecCall(strlit "cf")YhN(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")] (Seq(panLang.Store YaVN(Var Local(strlit "cf")))division_tail)).
Fixpoint first_while(p:prog 64):option(prog 64):=match p with While _ _=>Some p|Dec _ _ _ b|DecCall _ _ _ _ b=>first_while b|Seq a b|If _ a b=>match first_while a with Some x=>Some x|None=>first_while b end|_=>None end.
Definition YT4:exp 64:=Cmp NotLess(Var Local(strlit "d0")) (Var Local(strlit "d1")).
Definition YaVO {F} (s t:state 64 F)base:=forall j k,j<13 ->k<4 ->Yvj t base j k=Yvj s base j k.
Lemma YaVP {F} (s t:state 64 F)base:YaVO s t base ->YUO s base ->YUO t base.
Proof. intros Same Arr j J;destruct(Arr j J)as(x&X&Xb);exists x;split;[apply(YaUT s);[intros;apply Same;assumption|exact X]|exact Xb]. Qed.
Lemma YaVQ {F} (s t:state 64 F)base d:YaVO s t base ->YZI s base d ->YZI t base d.
Proof. intros Same Z j k J K;rewrite Same by lia;apply Z;assumption. Qed.
Lemma YaVR {F} (s t:state 64 F)qbase d n cf x:Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->evaluate(panLang.Store YaVN(Var Local(strlit "cf")),s)=(None,t) ->forall base,YCy qbase base ->YaVO s t base.
Proof.
intros Q D Nn Bound V(a&b&c&e& -> &Num)Store base Apart j k J K.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVN=Some(ValWord(qbase+n2w(32*(d-n)))%w)).
{ cbn[YaVN YaVM eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qbase+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qbase+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
unfold Yvj;set(addr:=(base+n2w(32*j+8*k))%w).
rewrite(YaSm s t YaVN(Var Local(strlit "cf"))qbase _ a b c e At V Store addr).
assert(Out:YaUE qbase addr(d-n))by(apply Apart;lia).
cbn[limb_writes written_value];assert(O0:addr<>(qbase+n2w(32*(d-n)))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite<-N.add_assoc;repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.
Theorem YaVS {F} (s t:state 64 F)dst src qbase d n lead inverse:code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->FLOOKUP(locals s)(strlit "linv")=Some inverse ->YaU7 lead inverse ->n<=d<13 ->Yxc s src n lead ->lead<Yik ->YUO s dst ->YUO s src ->YCy dst src ->YCy qbase dst ->YCy qbase src ->YAD s dst ->YZI s dst(d+1) ->evaluate(division_iteration,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ Y2Y t dst d v/\ YUO t dst/\ YUO t src/\ Yxc t src n lead.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Lb Rd Rs Apart Qd Qs Access High E.
destruct(Rd d(proj2 Bound))as(top&Top&Tb).
destruct(YaU9 lead inverse top Inv Tb Lb)as(x&X&Xb&Cancel).
destruct(Yd3 _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUA s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yvy _ _ _ _ _ 32 D D0);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as<-.
pose proof(YaUB st z top x p ls sh cf tv inverse Tn X Tb Xb C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qbase/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Same:forall base,YCy qbase base ->YaVO s mid base).
{ intros base Ab j k J K;rewrite(YaVR sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold Yvj;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaO.Ybr _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YAD mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold YAD in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ Yqb mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,Yqb;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
destruct(YaVK mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn(YaUT s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead) (YaUT s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top) (YaVP s mid dst(Same dst Qd)Rd) (YaVP s mid src(Same src Qs)Rs)Apart Ac(proj1(YaRz top x Tb Xb))Lb Cancel(YaVQ s mid dst(d+1) (Same dst Qd)High)End)as(v&Loc&Cert&DA&SA&Lead').
exists v;split;[|exact(conj Cert(conj DA(conj SA Lead')))].
cbn[YcX set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End QNg.
Module Qa2i.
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
Import QT QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qbq.
Import QoT Qk7 Qbx Qao Qa8 Qa7.
Local Opaque evaluate.
Import Qa2O QSF QbM QbA Qa2T QfQ.
Definition pre_guard i:exp 64:=Cmp Equal(Var Local(strlit "idx")) (panLang.Const i).
Definition YaVT i name tail:=Seq(If(pre_guard i) (Ykv name)panLang.Skip)tail.
Inductive pre_plan:prog 64 ->Type:= |Last p:pre_plan p|Arm i name tail:pre_plan tail ->pre_plan(YaVT i name tail).
Definition YzE:=Yh guestFn_run_precompile.
Definition YaVU:pre_plan YzE.
Proof.
unfold YzE;cbn[Yh guestFn_run_precompile body];repeat first[refine(Arm _ _ _ _)|exact(Last _)].
Defined.
Definition YaVV(d:option bool) (left right:option N) :=match d with|Some true=>left|Some false=>right|None=>YyZ N.max left right end.
Fixpoint pre_price decide c p(plan:pre_plan p) :=match plan with|Last q=>Yda c q|Arm i name tail rest=>Yix 5(YaVV(decide i) (Yda c(Ykv name)) (Yix 1(pre_price decide c tail rest)))end.
Definition YaVW:= [strlit "blake2_g";strlit "blake2b_f";strlit "st_le64";strlit "pre_blake2f";strlit "pre_identity"].
Definition YaVX:=List.fold_left YvT YaVW YaTO.
Theorem YaVY {F} : @Ydq F(YaI YaVX).
Proof. exact(Qbq.Yp4 YvT(fun m=>@Ydq F(YaI m)) (@YLU F)YaVW YaTO YaTP). Qed.
End Qa2i.
Module Qa2j.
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
Import QT Qa1b.
Open Scope N_scope.
Import asm.
Import Qa1c QN QkO Qa1x Qa1Z Qa1y Qa1b.
Local Opaque evaluate Yi.
Import Qir Qa2i Qk7 Qbx Qbq QK3 Qa8.
Definition YaVZ:=List.fold_left YvT[strlit "fn_inv";strlit "fp_inv";strlit "ec_to_affine"] (YaPb YaVX).
Definition YaVa:=YaKS YaVZ(strlit "ec_mul2").
Definition YaVb:= [strlit "secp256k1_recover";strlit "secp256k1_ecrecover";strlit "pre_ecrecover"].
Definition YaVc:=List.fold_left YvT YaVb YaVa.
Lemma YaVd {F} : @Ydq F(YaI YaVc).
Proof.
apply(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)).
apply YaKT,(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)).
apply YaPc,YaVY.
Qed.
End Qa2j.
