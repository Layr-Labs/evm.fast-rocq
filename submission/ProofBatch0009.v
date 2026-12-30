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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K.
Fixpoint local_control(allow_return:bool) (p:prog 64):bool:=match p with panLang.Skip|Assign Local _ _|panLang.Call(Some(Some(Local,_),None))_ _=>true|Seq l r|If _ l r=>local_control allow_return l&&local_control allow_return r|DecCall _ _ _ _ q|While _ q=>local_control allow_return q|panLang.Return _=>allow_return|_=>false end.
Definition excluded(allow_return:bool) (r:result 64):Prop:=match r with panSem.Break=>True|panSem.Return _=>allow_return=false|_=>False end.
Lemma YaSi {F} allow g b out:excluded allow out ->
(forall s t:state 64 F,evaluate(b,s)<>(Some out,t)) ->forall s t:state 64 F,evaluate(While g b,s)<>(Some out,t).
Proof.
intros X No s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Eq t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
1:destruct r;try solve[discriminate E|injection E as<- <-;exact(No _ _ B)].
all:exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma YaSj {F} allow p out:local_control allow p=true ->excluded allow out ->forall s t:state 64 F,evaluate(p,s)<>(Some out,t).
Proof.
induction p;intro Safe;try discriminate Safe;intro X;try solve[apply YaSi with(allow:=allow);[exact X|apply IHp;assumption]].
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
Definition YaSk a ret:=exists x,number ret x/\ represents a 1 x.
Definition YaSl key aux:=If(Cmp Equal(Op Or[YQF key 1;YQF key 2;YQF key 3]) (panLang.Const(n2w 0)))
(If(Cmp Equal(YQF key 0) (panLang.Const(n2w 1))) (panLang.Return(Var Local aux))panLang.Skip)panLang.Skip.
Lemma YaSm {F} (s:state 64 F)a key aux:YaSL s a key aux ->checks s(YaSl key aux) (fun u=>u=s) (YaSk a).
Proof.
intros(n&x& (v&V&i&j&k&l& -> & <-) & (q&Q&X) &Rep).
apply Ya7z;[|intros _;apply Ya80;reflexivity].
intros w G NZ;cbn[eval YQF extra.OPT_MMAP]in G;rewrite V in G.
change(Some(ValWord(if bool_decide(word_or j(word_or k(word_or l(n2w 0)))=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide _)eqn:Z;[|injection G as<-;contradiction].
apply bool_decide_spec in Z;apply YaSg in Z as[->Z];apply YaSg in Z as[->Z];apply YaSg in Z as[->_].
apply Ya7z;[|intros _;apply Ya80;reflexivity].
intros d D Nnz;cbn[eval YQF]in D;rewrite V in D.
change(Some(ValWord(if bool_decide(i=n2w 1)then n2w 1 else n2w 0))=Some(ValWord d))in D.
destruct(bool_decide _)eqn:I;[|injection D as<-;contradiction];apply bool_decide_spec in I;subst i.
apply Ya82;intros ret R;cbn[eval]in R;rewrite Q in R;injection R as<-;exists x;split;assumption.
Qed.
Lemma YeN {F} (s:state 64 F)p a:local_control false p=true ->
(forall t,evaluate(p,s)=(None,t) ->YaSR t a) ->checks s p(fun t=>YaSR t a) (YaSk a).
Proof.
intros Safe Next r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSj false p(panSem.Return _)Safe eq_refl _ _ E)|apply Next,E].
Qed.
Lemma YaSn {F} (s:state 64 F)p q pre fall ret:checks s p pre ret -> (forall u,pre u ->checks u q fall ret) ->checks s(Seq p q)fall ret.
Proof. intros P Q;apply Ya7y;intros r t E;specialize(P _ _ E);destruct r as[res|];[exact P|apply Q,P]. Qed.
Theorem YaSo {F} (s:state 64 F)a:code s=Yh ->YaSR s a ->checks s YaOr(fun t=>YaSR t a) (YaSk a).
Proof.
intros C I;rewrite YaOv;destruct I as(U&V&M).
eapply YaSn;[exact(YaSm s a u_key x1_key U)|];intros z ->.
eapply YaSn;[exact(YaSm s a v_key x2_key V)|];intros z ->.
eapply YaSn with(pre:=fun t=>code t=Yh/\ YaSR t a).
- intros r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSj false(YaLw u_key x1_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(YaSP s t a u_key x1_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)C M U E)as(Nu&Mt&Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|split;[exact Nu|split;[eapply(YaSM s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|exact Mt]]].
- intros t(Ct&Ut&Vt&Mt);eapply YaSn with(pre:=fun z=>code z=Yh/\ YaSR z a).
+intros r z E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YaSj false(YaLw v_key x2_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(YaSP t z a v_key x2_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ct Mt Vt E)as(Nv&Mz&Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)Ct)|split;[eapply(YaSM t);[apply Keep;discriminate|apply Keep;discriminate|exact Ut]|exact(conj Nv Mz)]].
+intros z[Cz Iz];apply YeN;[reflexivity|intros last B;exact(YaSU z last a Cz Iz B)].
Qed.
Theorem YaSp {F} (s:state 64 F)a:code s=Yh ->YaSR s a ->checks s YaPM(fun _=>False) (YaSk a).
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K C I r t E;change(YaPM)with(While(panLang.Const(n2w 1))YaOr)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact Logic.I|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaOr,dec_clock s))as[out u]eqn:B.
pose proof(YaSo(dec_clock s)a C I out u B)as Post.
destruct out as[res|];[destruct res|];try solve[injection E as<- <-;exact Post].
- exfalso;exact(YaSj true YaOr panSem.Break eq_refl Logic.I _ _ B).
- exfalso;exact(YaPS _ _ B).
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
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21.
Local Opaque evaluate Yh.
Lemma YaSq {F} (s t:state 64 F)a b v:code s=Yh ->YoG s(strlit "a")a ->YoG s(strlit "b")b ->b<=a ->evaluate(Yi guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(a-b).
Proof.
intros C A B Le E;cbn[Yi guestFn_fq_sub body]in E.
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP6 F s _ _ a b args p ls sh cmp u C A B Args L Run)as ->.
rewrite(proj2(N.ltb_ge _ _)Le)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(n2w 0)) (set_locals(locals s)u)).
change(set_var(strlit "lt") (ValWord(YQA false)) (set_locals(locals s)u))with mid in Tail.
assert(Am:YoG mid(strlit "a")a/\ YoG mid(strlit "b")b).
{ unfold mid,YoG;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj A B). }
destruct Am as[Am Bm].
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cmid:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaP7 F mid _ _ a b vs sub l shape d z Cmid Am Bm V Look R Le)as Diff.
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
Theorem YaSr {F} (s t:state 64 F)n v:code s=Yh ->YoG s(strlit "a")n ->YoG s(strlit "b")n ->evaluate(Yi guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->v=packed YaME.
Proof.
intros C A B E;destruct(YaSq s t n n v C A B(N.le_refl n)E)as(a&b&c&d& -> &Eq).
rewrite N.sub_diag in Eq;change(packed[a;b;c;d]=packed YaME);rewrite(YaMM _ _ _ _ Eq);reflexivity.
Qed.
End Qa2R.
Module Qvy.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import Qe3 Qa1b Qa21 Qa5 Qg5.
Open Scope N_scope.
Fixpoint limb_writes(offset:N) (ws:list(word 64)) :YaAS:=match ws with[]=>[] |w::tl=>(offset,w)::limb_writes(offset+8)tl end.
Lemma YaSs ws(base:word 64)offset dom mem next:mem_stores(base+n2w offset)%w(List.map panSem.Word ws)dom mem=Some next ->forall addr,next addr=written_value base(limb_writes offset ws)addr(mem addr).
Proof.
revert offset mem;induction ws as[|w ws IH];intros offset mem E addr.
- injection E as<-;reflexivity.
- cbn[List.map mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate].
replace((base+n2w offset)+byte.bytes_in_word)%w with(base+n2w(offset+8))%w in E
by(change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite(IH _ _ E),combin.APPLY_UPDATE_THM;cbn[limb_writes written_value];destruct(decide _),(decide _);congruence.
Qed.
Theorem YaSt {F} (s t:state 64 F)e v base offset a b c d:eval s e=Some(ValWord(base+n2w offset)%w) ->eval s v=Some(quad a b c d) ->evaluate(Store e v,s)=(None,t) ->forall addr,memory t addr=written_value base(limb_writes offset[a;b;c;d])addr(memory s addr).
Proof.
intros A V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,V in Run.
change(flatten(quad a b c d))with(List.map panSem.Word[a;b;c;d])in Run.
cbn[ValWord]in Run;destruct(mem_stores _ _ _ _)as[m|]eqn:E;[injection Run as<-|discriminate].
exact(YaSs _ _ _ _ _ _ E).
Qed.
Lemma YaSu {F} (s t:state 64 F)e v base index a b c d:index<13 ->eval s e=Some(ValWord(base+n2w(32*index))%w) ->eval s v=Some(quad a b c d) ->evaluate(Store e v,s)=(None,t) ->forall i,i<dimword 64 ->memory t(base+n2w i)%w=offset_value(limb_writes(32*index) [a;b;c;d])i(memory s(base+n2w i)%w).
Proof.
intros I A V E i Bound;rewrite(YaSt _ _ _ _ _ _ _ _ _ _ A V E),YUa;[reflexivity|exact Bound|].
cbn[limb_writes];repeat constructor;cbn[fst];change(dimword 64)with 18446744073709551616;lia.
Qed.
Definition YtG {F} (s:state 64 F)base slot limb:=memory s(base+n2w(32*slot+8*limb))%w.
Corollary YaSv {F} (s t:state 64 F)e v base slot:slot<13 ->eval s e=Some(ValWord(base+n2w(32*slot))%w) ->eval s v=Some(quad(n2w 0) (n2w 0) (n2w 0) (n2w 0)) ->evaluate(Store e v,s)=(None,t) ->forall j k,j<13 ->k<4 ->YtG t base j k=if j=?slot then panSem.Word(n2w 0)else YtG s base j k.
Proof.
intros B A V E j k J K;unfold YtG;rewrite(YaSu _ _ _ _ _ _ _ _ _ _ B A V E)by(change(dimword 64)with 18446744073709551616;lia).
cbn[limb_writes offset_value];destruct(N.eqb_spec j slot);repeat match goal with|- context[?a=? ?b]=>destruct(N.eqb_spec a b)end;reflexivity||lia.
Qed.
End Qvy.
Module QfI.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qah QcD.
Open Scope N_scope.
Local Opaque evaluate Yh.
Fixpoint arithmetic_body(allow:mlstring->bool) (p:prog 64) :=match p with|panLang.Primitive _ _ _=>true|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f|Seq p q|If _ p q=>arithmetic_body allow p&&arithmetic_body allow q|Dec _ _ _ p|While _ p=>arithmetic_body allow p|DecCall _ _ f _ p=>allow f&&arithmetic_body allow p|_=>YlJ no_reads p end.
Lemma YTh {F} allow(env:@read_env F allow)p:arithmetic_body allow p=true -> @Y3U F p.
Proof.
induction p;try solve[apply(Yf7 _ Yhb)].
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
- exact(Ya8h _ _(IHp A)_ _ _ C E).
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
Fixpoint arithmetic_function(depth:nat)name:=match depth with O=>false|S k=>match FLOOKUP Yh name with|Some(_,(p,_))=>arithmetic_body(arithmetic_function k)p|None=>false end end.
Theorem Ytn {F} k: @read_env F(arithmetic_function k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[arithmetic_function]in Safe.
destruct(FLOOKUP Yh f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exact(YTh _ IH _ Safe).
Qed.
Lemma YaSw {F} : @Y11 F(strlit "fq_mul") /\ @Y11 F(strlit "fq_sub").
Proof. split;apply(Ytn 2);vm_compute;reflexivity. Qed.
End QfI.
Module Qx3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qa0X Q78 Qa0Z QZ QaG QaL QfT QbJ Qa0K Qa5.
Import option.
Import QwB Qah QcD Qa0M Q4d QVZ Qa0e Qa0g QfN Qa0J Qpb Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaL QaG QaY Qau Qiy QeY Qaw.
Import GasLimit.
Import Qak QCW Qat QaE Qi6.
Import Classical.
Local Opaque Yh.
Lemma YaSx {F} f arg pc ls sh rest(s t:state 64 F)value:code s=Yh ->lookup_code Yh f[ValWord arg]=Some(pc,(ls,sh)) ->evaluate(Seq(panLang.Call(Some(None,None))f[Const arg])rest,s)=(Some(panSem.Return value),t) ->exists rv u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return value),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite C in E. cbn[OPTION_BIND option.OPTION_BIND]in E. rewrite L in E.
destruct(clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Definition YaSy key:=FEMPTY|+ (strlit key,ValWord(n2w 1:word 64)).
Lemma YaSz:lookup_code Yh(strlit "charge_gas") [ValWord(n2w 1)]=Some(Yi guestFn_charge_gas,(YaSy "amount",One)) /\
lookup_code Yh(strlit "pc_add") [ValWord(n2w 1)]=Some(Yi guestFn_pc_add,(YaSy "n",One)).
Proof.
split;unfold lookup_code.
- assert(H:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite H. match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
- assert(H:FLOOKUP Yh(strlit "pc_add")=Some([(strlit "n",One)],(Yi guestFn_pc_add,One)))by(vm_compute;reflexivity).
rewrite H. match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
Qed.
Lemma YaT0 {F} (s t:state 64 F)ev value(offset:N) :offset<dimword 64 ->offset<>0 ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->evaluate(Yi guestFn_pc_add,s)=(Some(panSem.Return value),t) ->memory t(ev+n2w offset)%w=memory s(ev+n2w offset)%w/\ globals t=globals s.
Proof.
intros small nonzero Ev E;unfold Yi in E;cbn[guestFn_pc_add body]in E.
destruct(YcO _ _ _ _ _ _ E)as(u&write&ret).
destruct(YtR _ _ _ _ write)as[v V].
destruct(YA8 _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbK _ _ _ _ _ _(YdC s _ ev 0 Ev)V write)as(_&_&other).
destruct(Ybl _ _ _ _ write)as[_ G].
rewrite evaluate_eqn in ret;cbn[evaluate_body eval]in ret;destruct(_<=?_)in ret;[injection ret as _<-|discriminate ret].
split;[|exact G]. apply other;intro Eq.
pose proof(proj1(Qa5.Yds ev offset 0 small ltac:(vm_compute;reflexivity))Eq)as bad;exact(nonzero bad).
Qed.
Lemma YaT1 {F} (s t:state 64 F)ev value:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->evaluate(Yi guestFn_pc_add,s)=(Some(panSem.Return value),t) ->memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w/\ globals t=globals s.
Proof.
apply(YaT0 s t ev value 64);vm_compute;discriminate||reflexivity.
Qed.
Theorem YaT2 {F} (s t:state 64 F)ev before value k:code s=Yh ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ya9(strlit "ev")64)=Some(ValWord before) ->evaluate(Yi guestFn_op_jumpdest,s)=(Some(panSem.Return value),t) ->source_work YI(Yi guestFn_op_jumpdest)s=Some k ->exists after,memory t(ev+n2w 64)%w=panSem.Word after/\
w2n after+1=w2n before/\ k<=54*(w2n before-w2n after).
Proof.
intros C Ev bal E W. pose proof(YQT YI 1 _ _ YaEL s k C W)as work.
unfold Yi in E;cbn[guestFn_op_jumpdest body]in E.
destruct(YaSx _ _ _ _ _ _ _ _ _ C(proj1 YaSz)E)as(rv&u&debit&tail).
set(entry:=set_locals(YaSy "amount") (dec_clock s))in*.
assert(arg:Ya entry(strlit "amount") (n2w 1))by(unfold Ya,entry,YaSy;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(balance:eval entry(Ya9(strlit "ev")64)=Some(ValWord before))by exact bal.
destruct(Y05 entry u ev before(n2w 1)rv Ev arg balance debit)as(after&stored&used).
assert(G:globals u=globals entry).
{ eapply(globals_check_sound(fun _=>false));[intros f H;discriminate H| |exact C|exact debit].
reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ debit)C)as Cu.
destruct(YaSx _ _ _ _ _ _(set_locals(locals s)u)_ _ Cu(proj2 YaSz)tail)as(rv2&z&advance&done).
assert(EvU:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_=>destruct(YaT1 start z ev rv2 EvU advance)as[keep _]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _<-|discriminate done].
exists after;split;[etransitivity;[exact keep|exact stored]|].
change(w2n after+1=w2n before)in used;lia.
Qed.
End Qx3.
Module Qsk.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qa0X Q78 Qa0Z QZ QaG QaL QfT QbJ Qa0K Qa5.
Import option.
Import QwB Qah QcD Qa0M Q4d QVZ Qa0e Qa0g QfN Qa0J Qpb Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaL QaG QaY Qau Qiy QeY Qaw.
Import GasLimit.
Import Qak QCW Qat QaE Qi6.
Import Classical.
Local Opaque Yh.
Import Qbk Qx3.
Definition YaT3:prog 64:=Seq(panLang.Call(Some(None,None)) (strlit "op_jumpdest") [])
(panLang.Return(Const(n2w 0))).
Lemma YaT4:YfU(n2w 91)dispatcher=Some(159,Some YaT3).
Proof. vm_compute;reflexivity. Qed.
Lemma YaT5:lookup_code Yh(strlit "op_jumpdest") (@nil(panSem.v 64))=Some(Yi guestFn_op_jumpdest,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yh(strlit "op_jumpdest")=Some([],(Yi guestFn_op_jumpdest,One)))by(vm_compute;reflexivity). rewrite H.
match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Lemma YaT6 {F} f p(s t:state 64 F)rv:code s=Yh ->lookup_code Yh f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->evaluate(Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return rv),t) ->exists inner u,evaluate(p,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return inner),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros C L run. rewrite(evaluate_eqn(Seq _ _))in run;cbn[evaluate_body]in run;rewrite fix_clock_evaluate in run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in run;cbn[evaluate_body extra.OPT_MMAP]in run.
rewrite C,L in run;destruct(clock s=?0);[discriminate run|];rewrite fix_clock_evaluate in run.
destruct(evaluate(p,_))as[[r|]u]eqn:body;try discriminate run.
destruct r;try discriminate run. destruct(negb _)in run;[discriminate run|].
rewrite evaluate_eqn in run;cbn[evaluate_body eval]in run;destruct(_<=?_)in run;[injection run as _<-|discriminate run].
repeat eexists.
Qed.
Theorem YaT7 {F} (s t:state 64 F)ev before rv k:code s=Yh ->Ya s(strlit "op") (n2w 91) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ya9(strlit "ev")64)=Some(ValWord before) ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YI dispatcher s=Some k ->exists after,memory t(ev+n2w 64)%w=panSem.Word after/\
w2n after+1=w2n before/\ k<=217*(w2n before-w2n after).
Proof.
intros C op Ev gas run W.
pose proof(YaEW _ _ _ s k jumpdest_dispatch_price C op W)as cap.
destruct(YkY _ _ _ YaT4 s op)as[_[path _]].
rewrite path in run. unfold YaT3 in run.
destruct(YaT6 _ _ _ _ _ C YaT5 run)as(ret&u&body&memory_eq&_).
set(entry:=set_locals FEMPTY(dec_clock s))in*.
destruct(YaL YI(Yi guestFn_op_jumpdest)entry)as[j J].
destruct(YaT2 entry u ev before _ j C Ev gas body J)as[after[balance[spent _]]].
exists after;rewrite memory_eq;split;[exact balance|lia].
Qed.
Definition YaT8:prog 64:=Seq(panLang.Call(Some(None,None)) (strlit "op_stop") [])
(panLang.Return(Const(n2w 0))).
Example stop_route:YfU(n2w 0)dispatcher=Some(15,Some YaT8).
Proof. vm_compute;reflexivity. Qed.
Lemma YaT9:lookup_code Yh(strlit "op_stop") (@nil(panSem.v 64))=Some(Yi guestFn_op_stop,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yh(strlit "op_stop")=Some([],(Yi guestFn_op_stop,One)))by(vm_compute;reflexivity). rewrite H.
match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Theorem YaTA {F} (s t:state 64 F)ev rv k:code s=Yh ->Ya s(strlit "op") (n2w 0) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YI dispatcher s=Some k ->globals t=globals s/\ memory t(ev+n2w 104)%w=panSem.Word(n2w 0) /\ k<=43.
Proof.
intros C op Ev run W.
pose proof(YaEW _ _ _ s k stop_dispatch_price C op W)as cap.
destruct(YkY _ _ _ stop_route s op)as[_[path _]].
rewrite path in run. destruct(YaT6 _ _ _ _ _ C YaT9 run)as(ret&u&body&mem&globals_eq).
set(entry:=set_locals FEMPTY(dec_clock s))in*.
unfold Yi in body;cbn[guestFn_op_stop panLang.body]in body.
destruct(YcO _ _ _ _ _ _ body)as(mid&flag&tail).
destruct(YbK entry mid _(Const(n2w 0))_(n2w 0) (YdC entry _ ev 104 Ev)
(eq_refl(Some(ValWord(n2w 0:word 64))))flag)as(_&zero&_).
destruct(Ybl _ _ _ _ flag)as[_ G].
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ flag)C)as Cmid.
destruct(YaSx _ _ _ _ _ _ mid _ _ Cmid(proj2 YaSz)tail)as(rv2&z&advance&done).
assert(EvU:FLOOKUP(globals mid) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_=>destruct(YaT0 start z ev rv2 104 ltac:(vm_compute;reflexivity)ltac:(discriminate)EvU advance)as[keep same]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _<-|discriminate done].
rewrite globals_eq,mem. split;[etransitivity;[exact same|exact G]|].
split;[etransitivity;[exact keep|exact zero]|exact cap].
Qed.
End Qsk.
Module Qgd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbk QyL QCW Qat QaE QcL QN QQ QU.
Open Scope N_scope.
Import QYL QT QbM QmB Q4I Q26 Qfi QbR Qa0u.
Import Qak Qx3 Qsk QcB.
Definition Ykj f:prog 64:=Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))).
Definition YaTB(p:prog 64) :option { f|p=Ykj f } :=match p as q return option {f|q=Ykj f} with|Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const w)) =>match decide(w=n2w 0)with left H=>Some(exist _ f(f_equal(fun v=>Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const v)))H))
|right _=>None end|_=>None end.
Definition YaTC f(w:word 64)tail:=Seq(panLang.Call(Some(None,None))f[Const w])tail.
Definition YaTD(p:prog 64) :option { wt:word 64*prog 64|p=YaTC(strlit "charge_gas") (fst wt) (snd wt) } :=match p as q return option {wt|q=YaTC(strlit "charge_gas") (fst wt) (snd wt)} with|Seq(panLang.Call(Some(None,None))f[Const w])tail=>match decide(f=strlit "charge_gas")with left H=>Some(exist _(w,tail) (f_equal(fun name=>YaTC name w tail)H))
|right _=>None end|_=>None end.
Lemma YaTE(w:word 64) :lookup_code Yh(strlit "charge_gas") [ValWord w]=Some(Yi guestFn_charge_gas,(FEMPTY|+ (strlit "amount",ValWord w),One)).
Proof.
unfold lookup_code. assert(L:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P] =>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End Qgd.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import Qah QnY Qa2P QGz Qdr Qgd.
Definition YH8 name:exp 64:=Var Local(strlit name).
Definition YaTF(rest:prog 64) :=DecCall(strlit "need")One(strlit "add_sat")
[Op Add[YH8 "access_cost";YH8 "transfer_cost"];RField 0(YH8 "x")]
(Seq(Call(Some(None,None)) (strlit "charge_gas") [YH8 "need"])rest).
Definition YaTG rest:=Dec(strlit "transfer_cost")One(panLang.Const(n2w 0))
(Seq(If(Cmp Equal(YH8 "vz") (panLang.Const(n2w 0)))
(Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip) (YaTF rest)).
Fixpoint find_fee_region(p:prog 64) :prog 64:=match p with Dec key _ _ q=>if bool_decide(key=strlit "transfer_cost")then p else find_fee_region q|DecCall _ _ _ _ q|Seq _ q=>find_fee_region q|_=>panLang.Skip end.
Definition YaTH(vz:word 64) :N:=if bool_decide(vz=n2w 0)then 11300 else 0.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import Qah QnY Qa2P QGz Qdr Qgd Qa2S Qa0L QP6 Qv8 QoP QGJ Qa1Z.
Definition YaTI:=match Yi guestFn_fq12_reduce with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition YaTJ:=17044791524107625692989.
Definition YaTK:=6125082604576892342248509213403280048126.
Definition YaTL:=2+(1+((4+(4+YaTJ)*11)+2)).
Example checked_fq_loops:
(YdL(YaW YZB)YaTI,YaKT(YaW YZB) (Yi guestFn_fq_poly_deg))=
(Some YaTJ,Some YaTK).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdL YZB.
Theorem YaTM {F} : @Yci F YI(Yi guestFn_fq12_reduce)YaTL.
Proof.
unfold YaTL.
lazymatch goal with|- @Yci _ _ ?p _=>let full:=eval cbv[Yi guestFn_fq12_reduce body]in p in
lazymatch full with Dec ?key ?sh(panLang.Const ?w) (Seq(While _(Seq _ ?rest)) ?tail)=>exact(@YaKu F key sh w rest tail YaTJ 2 eq_refl(@Ye8 F _ YaOW YaTI YaTJ(f_equal fst checked_fq_loops))
(@Ye8 F _ YaOW tail 2 eq_refl))end end.
Qed.
Definition YaTN:=YZB|+ (strlit "fq12_reduce",YaTL) |+ (strlit "fq_poly_deg",YaTK).
Lemma YaTO {F} : @Ydt F(YaW YaTN).
Proof.
assert(R:FLOOKUP Yh(strlit "fq12_reduce")=Some([(strlit "t",One)],(Yi guestFn_fq12_reduce,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yh(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yi guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
pose proof(@Ymx F _ _ _ _ _ _ YaOW R YaTM)as seed.
exact(@Ymx F _ _ _ _ _ _ seed D(@YaKU F _ YaOW _ _(f_equal snd checked_fq_loops))).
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import QbJ QaC Qg5 Qa5 Qa2P QRN QdP Qh0 Qa2T QP6 Qqd Qjb.
Lemma YaTP {F} g b base key scale price:
(forall(s t:state 64 F),mapped s ->evaluate(b,s)=(None,t) ->exists w,eval s(indexed_address base key scale)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd) ->no_continue_check b=true ->nested_stride base b=Some 0 ->nested_stride key b=Some 1 ->0<scale<=32 -> @Yci F YI b price ->let d:=YI(While g b)in
@Yci F YI(While g b) (d+(d+price)*Yjt scale).
Proof.
intros inside control keep inc small paid d s r t k M E ok W.
set(rank:=fun st:state 64 F=>1+Y1x base key scale 1 st).
eapply N.le_trans with(m:=d+(d+price)*rank s).
- eapply(Ynt YI g b(fun st n=>mapped st/\ n=rank st)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[Map ->]_ _ _ Run nt;split;[intros h;exact(paid(dec_clock st)res u h Map Run nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
+exfalso;exact(YEu b control _ _ Run).
+destruct(inside(dec_clock st)u Map Run)as(w&A&Loc).
destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
pose proof(YhO _ _ _ keep(dec_clock st)p P)as Base.
pose proof(YhO _ _ _ inc(dec_clock st)i I)as Next.
rewrite Run,(proj1 WORD_ADD_0)in Base;rewrite Run in Next.
exists(rank u);split;[|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
unfold rank,Y1x;rewrite(YuA _ _ _ _ _ scale Base Next),Ya9g.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;rewrite N.mul_1_l;apply N.add_lt_mono_l,Ya24;assumption.
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Y1x,Yjt;apply N.add_le_mono_l.
destruct(eval s _)as[[[w]| | ]|];try apply N.le_0_l.
unfold Ywv;rewrite N.mul_1_l;apply N.Div0.div_le_mono;lia.
Qed.
Definition YJW:=match Yi guestFn_fq_poly_submul with Dec _ _ _(Seq(While g p)_)=>(g,p)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YaTQ:=indexed_address(strlit "b") (strlit "i")32.
Lemma YaTR {F} (s t:state 64 F) :mapped s ->evaluate(snd YJW,s)=(None,t) ->exists w,eval s YaTQ=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdV _ _ _ _ _ _ E)as(v&u&Read&_).
change(eval s(panLang.Load(Comb[One;One;One;One])YaTQ)=Some v)in Read.
cbn[eval]in Read;destruct(eval s YaTQ)as[[[w]| | ]|]eqn:A;try discriminate Read.
exists w;split;[reflexivity|].
unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec(pred_set.IN w(memaddrs s)))as[Loc|]in Read;[|destruct(is_wf_shape _ _)in Read;discriminate Read].
rewrite(proj2 M)in Loc;destruct(YCp _ Loc);lia.
Qed.
Definition YaTS c(g:exp 64)p:=option_map(fun cost=>(YI(While g p)+cost)*Yjt 32) (YdL c p).
Definition YaTT c:=normal_quote_using(YaTS c)c(Yi guestFn_fq_poly_submul).
Lemma YaTU {F} c n: @Ydt F c ->YaTT c=Some n -> @Yci F YI(Yi guestFn_fq_poly_submul)n.
Proof.
intro env;apply YBq;[exact env|];cbn[Yi guestFn_fq_poly_submul body loop_obligations];repeat split.
intros j Q;change(YaTS c(fst YJW) (snd YJW)=Some j)in Q;unfold YaTS in Q.
destruct(YdL c(snd YJW))as[b|]eqn:B;[|discriminate Q];injection Q as<-.
exact(YaTP(fst YJW) (snd YJW) (strlit "b") (strlit "i")32 b YaTR eq_refl eq_refl eq_refl ltac:(lia) (@Ye8 F _ env _ _ B)).
Qed.
Definition YaTV:=3291293366691.
Example checked_submul:YaTT(YaW YaTN)=Some YaTV.
Proof. vm_compute;reflexivity. Qed.
Definition YaTW:=YaTN|+ (strlit "fq_poly_submul",YaTV).
Theorem YaTX {F} : @Ydt F(YaW YaTW).
Proof.
assert(D:FLOOKUP Yh(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yi guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
exact(@Ymx F _ _ _ _ _ _ YaTO D(@YaTU F _ _ YaTO checked_submul)).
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD.
Definition YaTY:exp 64:=Op Add[Var Local(strlit "a");Panop Mul[Op Add[Var Local(strlit "s");Var Local(strlit "i")];panLang.Const(n2w 32)]].
Definition YaTZ:prog 64:=panLang.Call(Some(Some(Local,strlit "ai"),None)) (strlit "fq_sub") [Var Local(strlit "ai");Var Local(strlit "p")].
Definition YaTa:prog 64:=Assign Local(strlit "i") (Op Add[Var Local(strlit "i");panLang.Const(n2w 1)]).
Definition YaTb:=Seq YaTZ(Seq(panLang.Store YaTY(Var Local(strlit "ai")))YaTa).
Lemma YaTc {F} (s:state 64 F)base shift i:Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->eval s YaTY=Some(ValWord(base+n2w(32*(shift+i)))%w).
Proof.
intros A S I;cbn[YaTY eval extra.OPT_MMAP];rewrite A,S,I.
change(Some(ValWord(base+(((n2w shift+(n2w i+n2w 0))*n2w 32)+n2w 0))%w)=Some(ValWord(base+n2w(32*(shift+i)))%w)).
rewrite !(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem YaTd {F} (s t:state 64 F)n base shift i:code s=Yh ->YoG s(strlit "ai")n ->YoG s(strlit "p")n ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->shift+i<13 ->evaluate(YaTb,s)=(None,t) ->forall j k,j<13 ->k<4 ->YtG t base j k=if j=?shift+i then panSem.Word(n2w 0)else YtG s base j k.
Proof.
intros C(av&A&An) (pv&P&Pn)Base Sh Id Bound E.
destruct(Ya3 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya3 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMW _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "fq_sub")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_sub,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:ret=packed YaME)by(apply(YaSr entry done_ n ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact R])end.
subst ret.
assert(V:eval mid(Var Local(strlit "ai"))=Some(packed YaME))by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTY=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTc;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YTh F(arithmetic_function 2) (Ytn 2)YaTZ ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@Yf7 F _ Yhb YaTa eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
intros j k J K;pose proof(YaSv mid z _ _ base(shift+i)Bound At V Store j k J K)as H.
unfold YtG in*;rewrite End,<-Frame;exact H.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz.
Lemma YaTe {F} (s:state 64 F)n:code s=Yh ->YoG s(strlit "a")n ->YoG s(strlit "m")Yhs ->checks s YaPY(fun _=>False) (YaSk n).
Proof.
intros C(av&A&An) (mv&M&Mn).
do 4(apply Ya83;intros ? ?).
match goal with H:eval s _=Some ?v|- _=>change(FLOOKUP(locals s)(strlit "a")=Some v)in H;rewrite A in H;injection H as<- end.
match goal with H:eval(set_var _ _ s)_=Some ?v|- _=>cbn[eval set_var locals set_locals]in H;rewrite FLOOKUP_UPDATE in H;change(FLOOKUP(locals s)(strlit "m")=Some v)in H;rewrite M in H;injection H as<- end.
repeat match goal with H:eval _ _=Some _|- _=>injection H as<- end.
eapply YaSn;[apply YaSp;[exact C|]|intros u Bad;contradiction].
destruct(YaSK n)as[I J].
unfold YaSR,YaSL;split;[exists n,1|split;[exists Yhs,0|]].
all:try split;try exact I;try exact J;try match goal with|- YoG _ x1_key 1/\ _=>split end;try match goal with|- YoG _ x2_key 0/\ _=>split end.
all:try exact I;try exact J.
all:unfold YoG;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;exact M|].
all:try exact An;try exact Mn.
all:do 4 eexists;split;reflexivity.
Qed.
Theorem YaTf {F} (s t:state 64 F)n ret:code s=Yh ->YoG s(strlit "a")n ->YoG s(strlit "m")Yhs ->0<n ->evaluate(inverse_body,s)=(Some(panSem.Return ret),t) ->YaSk n ret.
Proof.
intros C(av&A&An)M Pos Run.
destruct An as(i&j&k&l& -> &V).
destruct(YQb s t(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YaPX _(or_intror(ex_intro _ ret eq_refl))Run)as(args&p&ls&sh&flag&u&last&Args&Look&Test&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Yg7)],(YaPa,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
assert(NZ:Yi2 i j k l<>YJi).
{ intro E;injection E as I J K L;subst;change(0<0)in Pos;lia. }
assert(Flag:flag=ValWord(n2w 0)).
{ eapply YaSh;[|exact NZ|exact Test];cbn[set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
subst flag.
set(st:=set_var(strlit "az") (ValWord(n2w 0)) (set_locals(locals s)u))in*.
assert(Ct:code st=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)C).
assert(Ready:checks st YaPY(fun _=>False) (YaSk n)).
{ apply YaTe;[exact Ct|exists(quad i j k l);split;[|exists i,j,k,l;auto]|destruct M as(v&L&Nm);exists v;split;[|exact Nm]].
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Definition YaTg:=panLang.RStruct(List.map literal[4332616871279656263;10917124144477883021;13281191951274694749;3486998266802970665]).
Definition YaTh:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Lemma YaTi:number YaTh Yhs.
Proof. do 4 eexists;split;reflexivity. Qed.
Lemma YaTj {F} fn pred: @pair_contract F fn pred ->forall(s t:state 64 F)x y a b p ls sh v,code s=Yh ->number x a ->number y b ->lookup_code(code s)fn[x;y]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->pred a b v.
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
Definition YaTk:=[reg "r";YaTg].
Definition YaTl:=panLang.Call None(strlit "u256_sub")YaTk:prog 64.
Definition YaTm:=Cmp Equal(reg "lt") (literal 0).
Definition reduction_tail:=Seq(If YaTm YaTl panLang.Skip) (panLang.Return(reg "r")).
Definition YaTn:=DecCall(strlit "lt")One(strlit "u256_lt")YaTk reduction_tail.
Lemma YaTo:YaPx=Dec(strlit "r")Yg7 YaRu YaTn.
Proof. reflexivity. Qed.
Lemma reduce_args {F} (s:state 64 F)x:eval s(reg "r")=Some x ->extra.OPT_MMAP(eval s)YaTk=Some[x;YaTh].
Proof. intros V;cbn[YaTk extra.OPT_MMAP];rewrite V;reflexivity. Qed.
Lemma YaTp {F} (s t:state 64 F)x n r:code s=Yh ->eval s(reg "r")=Some x ->number x n ->Yhs<=n ->evaluate(YaTl,s)=(r,t) ->r<>None/\ forall v,r=Some(panSem.Return v) ->number v(n-Yhs).
Proof.
intros C V X Le E;unfold YaTl in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(reduce_args _ _ V)in E.
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection E as<- _;split;discriminate].
destruct(clock s=?0);[injection E as<- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[res|]u]eqn:Run;try destruct res;try solve[injection E as<- _;split;discriminate].
destruct(negb _)in E;[injection E as<- _;split;discriminate|];injection E as<- _;split;[discriminate|intros v' [= <-]].
exact(YaTj _ _ YaP7 s u _ _ n Yhs _ _ _ _ C X YaTi L Run Le).
Qed.
Lemma YaTq {F} (s:state 64 F)raw n:code s=Yh ->eval s(reg "r")=Some raw ->number raw n ->eval s YaTm=Some(ValWord(if n<?Yhs then n2w 0 else n2w 1)) ->checks s reduction_tail(fun _=>False) (fun v=>number v(YaQv n)).
Proof.
intros C R X G;apply Ya7y,Ya7z;unfold YaQv;destruct(N.ltb_spec n Yhs)as[Small|Large].
- intros w Z NZ;rewrite G in Z;injection Z as<-;contradiction.
- intros w Z NZ r t E;destruct(YaTp s t raw n r C R X Large E)as[No Post];destruct r as[res|];[destruct res;try exact Logic.I;apply Post;reflexivity|contradiction].
- intros _;apply Ya80,Ya82;intros v E;rewrite R in E;injection E as<-;exact X.
- intros Z;rewrite G in Z;discriminate.
Qed.
Theorem YaTr {F} (s t:state 64 F)raw n v:code s=Yh ->eval s YaRu=Some raw ->number raw n ->evaluate(YaPx,s)=(Some(panSem.Return v),t) ->number v(YaQv n).
Proof.
intros C Packed Raw E;rewrite YaTo in E.
assert(H:checks s(Dec(strlit "r")Yg7 YaRu YaTn) (fun _=>False) (fun v=>number v(YaQv n))).
{ apply Ya83;intros x V;rewrite Packed in V;injection V as<-.
set(entry:=set_var(strlit "r")raw s).
assert(R:eval entry(reg "r")=Some raw)by(cbn[reg eval];unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|].
all:unfold YaTn in Run;match type of Run with evaluate(_,_)=(?rr,_)=>destruct(YQb _ _ _ _ _ _ _ rr ltac:(first[left;reflexivity|right;eexists;reflexivity])Run)as(vs&p&ls&sh&ret&z&last&Args&Lookup&Body&Tail&End)end;rewrite(reduce_args _ _ R)in Args;injection Args as<-;pose proof(YaTj _ _ YaP6 entry z _ _ n Yhs _ _ _ _ C Raw YaTi Lookup Body)as ->;set(mid:=set_var(strlit "lt") (ValWord(YQA(n<?Yhs))) (set_locals(locals entry)z))in*;assert(CM:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C);assert(Rm:eval mid(reg "r")=Some raw)by(unfold mid,entry;cbn[reg eval locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity);assert(LT:eval mid YaTm=Some(ValWord(if n<?Yhs then n2w 0 else n2w 1)))by(unfold mid;cbn[YaTm reg literal eval locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(n<?Yhs);reflexivity);exact(YaTq mid raw n CM Rm Raw LT _ _ Tail). }
exact(H _ _ E).
Qed.
Import Qa2E.
Lemma YaTs {F} ops(s t:state 64 F) :YaRO s t ops ->code t=code s.
Proof.
intros Run;pose proof(Run panLang.Skip)as E;rewrite(evaluate_eqn panLang.Skip)in E;exact(evaluate_code_invariant _ _ _ _ E).
Qed.
Theorem YaTt {F} (s t:state 64 F)a b v:code s=Yh ->YaRf s a b 0 ->List.length a=8%nat ->List.length b=8%nat ->Yve a<Yhs ->Yve b<Yhs ->evaluate(accumulator,s)=(Some(panSem.Return v),t) ->number v(YaRY a b).
Proof.
intros C Entry A B Ra Rb E;pose proof(YaRm 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaRY;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u&Eu&Fu&Rl).
pose proof(YaRo 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z& (_&_&_&Carry&_) &Out&Rh).
assert(Code:code z=Yh)by(rewrite(YaTs _ u z Rh),(YaTs _ s u Rl);exact C).
assert(Calc:YaRp a b=(ds,last))by(unfold YaRp;rewrite L;exact U).
destruct(YaRq a b ds last A B Ra Rb Calc)as(Len&Small&_).
destruct(YaRw z ds last Len Small Out Carry)as(raw&V&Num).
rewrite YaPy in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(YaTr z t raw _ v Code V Num E).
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qa2X Qa2E Qa2K Qa1e.
Definition YaTu(ws:list(word 64)):=List.flat_map(fun w=>[YDx(w2n w);YZD(w2n w)])ws.
Lemma YaTv ws:List.Forall(fun n=>n<base32) (YaTu ws).
Proof.
induction ws as[|w ws IH];[constructor|];cbn[YaTu List.flat_map List.app];constructor;[apply YaQ2|constructor;[apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt w)]|exact IH]].
Qed.
Lemma YaTw ws:Yve(YaTu ws)=limbs_value ws.
Proof.
induction ws as[|w ws IH];[reflexivity|];change(YDx(w2n w)+base32*(YZD(w2n w)+base32*Yve(YaTu ws))=w2n w+18446744073709551616*limbs_value ws).
rewrite IH;pose proof(YaQ1(w2n w));unfold base32 in*;lia.
Qed.
Lemma YaTx ds:List.Forall(fun n=>n<base32)ds ->split_digits(List.length ds) (Yve ds)=ds.
Proof.
intros H;induction H as[|x ds X H IH];[reflexivity|].
change(YDx(x+base32*Yve ds)::split_digits(List.length ds) (YZD(x+base32*Yve ds))=x::ds).
replace(base32*Yve ds)with(Yve ds*base32)by ring.
unfold YDx,YZD;rewrite N.Div0.mod_add,N.mod_small by exact X.
rewrite N.div_add by discriminate;rewrite N.div_small by exact X;exact(f_equal(cons x)IH).
Qed.
Inductive digit_source:=low_limb(key:mlstring)(i:nat)|high_limb(key:mlstring)(i:nat)|zero_limb.
Definition YaTy src:exp 64:=match src with|low_limb key i=>low32(YQF key(N.of_nat i))
|high_limb key i=>high32(YQF key(N.of_nat i))
|zero_limb=>literal 0 end.
Definition YaTz key:=List.flat_map(fun i=>[low_limb key i;high_limb key i]) (List.seq 0 4).
Definition YaU0:=["pr";"L";"H";"c";"col";"col2";"dg"]++factors++outputs.
Definition YaU1:=List.combine input_a(YaTz(strlit "a")) ++List.combine input_b(YaTz(strlit "b")) ++List.map(fun k=>(k,zero_limb))YaU0.
Definition YaU2 steps tail:=List.fold_right(fun step body=>Dec(strlit(fst step))One(YaTy(snd step))body)tail steps.
Lemma YaU3:Yi guestFn_fq_mul=YaU2 YaU1 accumulator.
Proof. reflexivity. Qed.
Definition YaU4(a b:list(word 64))src:=match src with|low_limb key i=>YDx(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0)))
|high_limb key i=>YZD(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0)))
|zero_limb=>0 end.
Fixpoint setup_state {F} a b(steps:list(string*digit_source)) (s:state 64 F):=match steps with[]=>s| (key,src)::rest=>setup_state a b rest(YY0 key(YaU4 a b src)s)end.
Definition field_value {F} (s:state 64 F)key ws:=Yir s key ws.
Lemma YaU5 {F} (s:state 64 F)key a b c d i: (i<4)%nat ->field_value s key[a;b;c;d] ->eval s(YQF key(N.of_nat i))=Some(ValWord(n2w(w2n(List.nth i[a;b;c;d] (n2w 0))))).
Proof.
intros I V;unfold field_value,Yir in V;cbn[YQF eval];rewrite V.
do 4(destruct i as[|i];[cbn[N.of_nat List.nth];rewrite n2w_w2n;reflexivity|]);lia.
Qed.
Definition YaU6 step:=let '(key,src):=step in
negb(bool_decide(strlit key=strlit "a")) &&negb(bool_decide(strlit key=strlit "b")) &&match src with low_limb name i|high_limb name i=>(bool_decide(name=strlit "a") ||bool_decide(name=strlit "b")) &&Nat.ltb i 4|zero_limb=>true end.
Lemma YaU7:List.forallb YaU6 YaU1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaU8 {F} steps tail(s:state 64 F)a b c d e f g h(P:panSem.v 64->Prop):List.forallb YaU6 steps=true ->field_value s(strlit "a") [a;b;c;d] ->field_value s(strlit "b") [e;f;g;h] ->checks(setup_state[a;b;c;d] [e;f;g;h]steps s)tail(fun _=>True)P ->checks s(YaU2 steps tail) (fun _=>True)P.
Proof.
revert s;induction steps as[|[key src]steps IH];intros s Safe A B Tail;[exact Tail|].
apply Bool.andb_true_iff in Safe as[Key Safe];unfold YaU6 in Key;apply Bool.andb_true_iff in Key as[Keys Source];apply Bool.andb_true_iff in Keys as[Ka Kb].
assert(NE:forall x y:mlstring,negb(bool_decide(x=y))=true ->x<>y)by(intros x y H ->;unfold bool_decide in H;destruct(decide _);congruence||discriminate).
apply NE in Ka;apply NE in Kb;apply Ya83;intros v V.
assert(Value:eval s(YaTy src)=Some(ValWord(n2w(YaU4[a;b;c;d] [e;f;g;h]src)))).
{ destruct src as[name i|name i|];[| |reflexivity].
all:apply Bool.andb_true_iff in Source as[Names I];apply Nat.ltb_lt in I;apply Bool.orb_true_iff in Names;destruct Names as[N|N];apply bool_decide_spec in N;subst name;cbn[YaTy YaU4].
all:repeat match goal with|- context[if decide ?D then _ else _]=>destruct(decide D);try solve[congruence|exfalso;discriminate]end.
all:first[apply YaQZ|apply high_value];[apply YaU5;assumption|exact(w2n_lt _)].
}
change(eval s(YaTy src)=Some v)in V;rewrite Value in V;injection V as<-;apply IH;[exact Safe| | |exact Tail].
all:unfold field_value,Yir in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);cbn[fst]in*;congruence.
Qed.
Fixpoint initialized_by(steps:list(string*digit_source))key:option digit_source:=match steps with[]=>None| (j,src)::rest=>match initialized_by rest key with Some x=>Some x|None=>if decide(key=j)then Some src else None end end.
Lemma YaU9 {F} steps a b(s:state 64 F)key:FLOOKUP(locals(setup_state a b steps s))(strlit key)=match initialized_by steps key with Some src=>Some(ValWord(n2w(YaU4 a b src)))|None=>FLOOKUP(locals s)(strlit key)end.
Proof.
revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state initialized_by];rewrite IH;destruct(initialized_by steps key);[reflexivity|].
cbn[YY0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _), (decide _);congruence.
Qed.
Lemma YaUA {F} steps a b(s:state 64 F)key src:initialized_by steps key=Some src ->YqW(setup_state a b steps s)key(YaU4 a b src).
Proof. intro E;unfold YqW,Ya;rewrite YaU9,E;reflexivity. Qed.
Lemma YaUB {F} steps a b(s:state 64 F):code(setup_state a b steps s)=code s.
Proof. revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state];rewrite IH;reflexivity. Qed.
Lemma YaUC {F} (s:state 64 F)a b c d e f g h:let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in
YaRf(setup_state xs ys YaU1 s) (YaTu xs) (YaTu ys)0.
Proof.
intros xs ys;set(st:=setup_state xs ys YaU1 s).
assert(Zero:forall name,List.In name YaRI ->YqW st name 0).
{ assert(All:List.forallb(fun key=>match initialized_by YaU1 key with Some zero_limb=>true|_=>false end)YaRI=true)by(vm_compute;reflexivity).
intros name InN;apply List.forallb_forall with(x:=name)in All;[|exact InN].
destruct(initialized_by YaU1 name)as[[k i|k i|]|]eqn:D;try discriminate All;exact(YaUA YaU1 xs ys s name zero_limb D). }
split;[intros key I;exists 0;apply Zero,I|].
split;[apply Zero;declared|];split;[apply Zero;declared|];split;[apply Zero;declared|];split;[reflexivity|].
assert(Small:forall ds i,List.nth i(YaTu ds)0<base32).
{ intros ds i;destruct(Nat.lt_ge_cases i(List.length(YaTu ds))).
- pose proof(YaTv ds)as Hs;rewrite List.Forall_forall in Hs;apply Hs,List.nth_In;assumption.
- rewrite List.nth_overflow by assumption;reflexivity. }
split;intros i I;split;try apply Small;do 8(destruct i as[|i];[lazymatch goal with|- YqW _(YH7 ?ks ?idx)_=>let src:=eval vm_compute in(initialized_by YaU1(YH7 ks idx))in
lazymatch src with Some ?source=>exact(YaUA YaU1 xs ys s(YH7 ks idx)source eq_refl)end end|]);lia.
Qed.
Theorem YaUD {F} (s t:state 64 F)a b c d e f g h v:let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yh ->Yir s(strlit "a")xs ->Yir s(strlit "b")ys ->limbs_value xs<Yhs ->limbs_value ys<Yhs ->evaluate(Yi guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B X Y E;rewrite YaU3 in E.
set(st:=setup_state xs ys YaU1 s).
assert(Hx:split_digits 8(limbs_value xs)=YaTu xs).
{ rewrite<-YaTw;exact(YaTx _(YaTv xs)). }
assert(Hy:split_digits 8(limbs_value ys)=YaTu ys).
{ rewrite<-YaTw;exact(YaTx _(YaTv ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(YaU8 YaU1 accumulator s a b c d e f g h(fun ret=>number ret(YaRY(YaTu xs) (YaTu ys)))YaU7 A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(YaTt st u(YaTu xs) (YaTu ys));[unfold st;rewrite YaUB;exact Code|apply YaUC|reflexivity|reflexivity|rewrite YaTw;exact X|rewrite YaTw;exact Y|exact Run].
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa2W Qa2Y.
Lemma YaUE {F} (s t:state 64 F)fn es ret:evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->exists args p ls sh u,extra.OPT_MMAP(eval s)es=Some args/\ lookup_code(code s)fn args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate|];injection E as ->_;exists args,p,ls,sh,u;auto.
Qed.
Definition YaUF n ret:=exists x,represents n 1 x/\ number ret(bn_mul x Y1C).
Theorem YaUG {F} (s t:state 64 F)n ret:code s=Yh ->YoG s(strlit "a")n ->0<n ->evaluate(Yi guestFn_fq_inv,s)=(Some(panSem.Return ret),t) ->YaUF n ret.
Proof.
intros C(av&A&An)Pos Run.
let form:=eval cbv[Yi guestFn_fq_inv body]in(Yi guestFn_fq_inv)in
lazymatch form with DecCall ?key ?shape ?fn ?es ?tail=>destruct(YQb s t key shape fn es tail _(or_intror(ex_intro _ ret eq_refl))Run)as(args&p&ls&sh&inv&u&last&Args&Look&Inv&Tail&_)end.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "modinv_bin")=Some([(strlit "a",Yg7);(strlit "m",Yg7)],(inverse_body,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Inv with evaluate(_,?entry)=_=>pose proof(YaTf entry u n inv C)as H end.
destruct H as(x&X&Rep);[exists av;split;[|exact An]|exists(quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665));split;[|do 4 eexists;split;reflexivity]|exact Pos|exact Inv|].
1,2:cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
exists x;split;[exact Rep|].
lazymatch type of Tail with evaluate(panLang.Call None ?fn ?es,?st)=_=>set(mid:=st)in*;destruct(YaUE mid last fn es ret Tail)as(vs&q&bindings&shape&done_&Vs&Found&Mul)end.
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inv)C).
cbn[extra.OPT_MMAP eval mid set_var set_locals locals]in Vs;rewrite FLOOKUP_UPDATE in Vs;injection Vs as<-.
assert(Dm:FLOOKUP Yh(strlit "fq_mul")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_mul,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in Found;rewrite Cm,Dm in Found;destruct(_&&_)%bool;[injection Found as<- <- <-|discriminate Found].
destruct X as(a&b&c&d& -> & <-).
lazymatch type of Mul with evaluate(_,?entry)=_=>eapply(YaUD entry done_ a b c d(n2w 12812017116984455391) (n2w 7129779742913871286) (n2w 17257524443456604923) (n2w 2377177743836652868))end;[exact Cm| | |exact(proj1 Rep)|vm_compute;reflexivity|exact Mul].
all:unfold Yir;cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary YaUH n ret top:YaUF n ret ->top<Yhs ->n<Yhs ->exists inverse,number ret inverse/\ inverse<Yhs/\ bn_mul(bn_mul top inverse)n=top.
Proof.
intros(x& (Bound&Eq) &Value)T Nn;exists(bn_mul x Y1C);split;[exact Value|split].
- exact(proj1(YaS6 x Y1C Bound ltac:(vm_compute;reflexivity))).
- exact(YaS9 top n x T Nn Bound ltac:(rewrite N.mul_comm;exact Eq)).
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y.
Definition Yvu {F} (s:state 64 F)base slot n:=exists a b c d,limbs_value[a;b;c;d]=n/\ YtG s base slot 0=panSem.Word a/\
YtG s base slot 1=panSem.Word b/\ YtG s base slot 2=panSem.Word c/\ YtG s base slot 3=panSem.Word d.
Lemma YaUI {F} (s:state 64 F)addr base slot n v:eval s addr=Some(ValWord(base+n2w(32*slot))%w) ->Yvu s base slot n ->eval s(panLang.Load Yg7 addr)=Some v ->number v n.
Proof.
intros A(a&b&c&d&Num&M0&M1&M2&M3)E;cbn[eval]in E;rewrite A in E;destruct(is_wf_shape _ _)in E;[|discriminate E].
cbn[ValWord Yg7 mem_load mem_load_f]in E.
repeat match type of E with context[classical_dec ?P]=>destruct(classical_dec P)in E;[|discriminate E]end.
unfold YtG in*.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in E.
repeat rewrite<-WORD_ADD_ASSOC in E;repeat rewrite word_add_n2w in E.
rewrite N.add_0_r in M0;rewrite M0 in E.
change(8*1)with 8 in M1;change(8*2)with 16 in M2;change(8*3)with 24 in M3.
change(8+8)with 16 in E;change(8+16)with 24 in E;rewrite M1,M2,M3 in E;injection E as<-;exists a,b,c,d;auto.
Qed.
Lemma YaUJ {F} (s t:state 64 F)q b p l shape v av bv:number av q ->number bv b ->q<Yhs ->b<Yhs ->code s=Yh ->lookup_code(code s) (strlit "fq_mul") [av;bv]=Some(p,(l,shape)) ->evaluate(p,set_locals l(dec_clock s))=(Some(panSem.Return v),t) ->number v(bn_mul q b).
Proof.
intros(a&b0&c&d& -> & <-) (e&f&g&h& -> & <-)Q B C L E.
assert(D:FLOOKUP Yh(strlit "fq_mul")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_mul,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply(YaUD(set_locals _(dec_clock s))t a b0 c d e f g h v C);[| |exact Q|exact B|exact E];reflexivity.
Qed.
Lemma Y0A {F} (s t:state 64 F)base i n:memory t=memory s ->Yvu s base i n ->Yvu t base i n.
Proof. unfold Yvu,YtG;intros ->;auto. Qed.
Theorem YaUK {F} (s t:state 64 F)dst src shift i quotient lead top:code s=Yh ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->YoG s(strlit "q")quotient ->Yvu s src i lead ->Yvu s dst(shift+i)top ->quotient<Yhs ->lead<Yhs ->bn_mul quotient lead=top ->shift+i<13 ->evaluate(snd YJW,s)=(None,t) ->forall j k,j<13 ->k<4 ->YtG t dst j k=if j=?shift+i then panSem.Word(n2w 0)else YtG s dst j k.
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Lb Product Bound Run.
destruct(YdV _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUI s YaTQ src i lead bi);[|exact Lead|exact Read].
unfold YaTQ;rewrite(YuA _ _ _ _ _ 32 B I);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YaUJ sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr;rewrite Product in Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yh)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(YdV _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUI sp YaTY dst(shift+i)top ai(YaTc sp dst shift i Da Ss Ii));[apply(Y0A s);assumption|exact Ai]. }
assert(Post:forall j k,j<13 ->k<4 ->YtG fin dst j k=if j=?shift+i then panSem.Word(n2w 0)else YtG sa dst j k).
{ apply(YaTd sa fin top dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | | | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii. }
intros j k J K;specialize(Post j k J K);unfold YtG in*;cbn[YcQ set_locals memory sa sp set_var]in*;rewrite Memory in Post;exact Post.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP.
Lemma YaUL {F} (s t:state 64 F)key f es params body sh:FLOOKUP(code s)f=Some(params,(body,sh)) ->evaluate(panLang.Call(Some(Some(Local,key),None))f es,s)=(None,t) ->exists v,FLOOKUP(locals t)key=Some v/\ shape_of v=sh.
Proof.
intros D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];unfold lookup_code in E;rewrite D in E;destruct(_&&_)%bool;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u];try destruct r;try discriminate E.
destruct(bool_decide _)eqn:Sh;cbn[negb]in E;[|discriminate];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
exists v;split;[cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|apply bool_decide_spec in Sh;exact Sh].
Qed.
Definition YaUM(base addr:word 64)j:=forall k,k<4 ->addr<>(base+n2w(32*j+8*k))%w.
Lemma YaUN {F} (s t:state 64 F)base shift i:code s=Yh ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->evaluate(YaTb,s)=(None,t) ->forall addr,YaUM base addr(shift+i) ->memory t addr=memory s addr.
Proof.
intros C A S I E addr Out.
destruct(Ya3 _ _ _ _ E)as(mid&Sub&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Store&Inc).
assert(D:FLOOKUP(code s) (strlit "fq_sub")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_sub,Yg7)))by(rewrite C;vm_compute;reflexivity).
destruct(YaUL _ _ _ _ _ _ _ _ D Sub)as(v&Val&Shape).
destruct(YHi v Shape)as(a&b&c&d& ->).
destruct(YaMW _ _ _ _ _ Sub)as(args&p&ls&sh&ret&done_&Args&Look&R&Loc).
assert(At:eval mid YaTY=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTc;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YTh F(arithmetic_function 2) (Ytn 2)YaTZ ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@Yf7 F _ Yhb YaTa eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
rewrite End,(YaSt mid z YaTY(Var Local(strlit "ai"))base _ a b c d At Val Store addr),Frame.
cbn[limb_writes written_value].
set(j:=shift+i)in*.
assert(O0:addr<>(base+n2w(32*j))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite<-N.add_assoc;repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.
Theorem YaUO {F} (s t:state 64 F)base shift i:code s=Yh ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->evaluate(snd YJW,s)=(None,t) ->forall addr,YaUM base addr(shift+i) ->memory t addr=memory s addr.
Proof.
intros C A Sh I E addr Out;destruct(YdV _ _ _ _ _ _ E)as(bi&u&Read&Bind& ->).
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&shape&prod&z&last&Vs&Look&Mul&Decl& ->).
destruct(YdV _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
assert(Memory:memory z=memory s).
{ change(code s)with(code(set_var(strlit "bi")bi s))in C;rewrite C in Look.
exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock(set_var(strlit "bi")bi s)))z _ C Mul)). }
lazymatch type of Write with evaluate(_,?st)=_=>set(sa:=st)in*end.
assert(Fmem:=YaUN sa fin base shift i(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Args:Ya sa(strlit "a")base/\ Ya sa(strlit "s") (n2w shift) /\ Ya sa(strlit "i") (n2w i)).
{ unfold sa,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Da&Ds&Di);specialize(Fmem Da Ds Di Write addr Out).
change(memory fin addr=memory s addr);change(memory fin addr=memory z addr)in Fmem;rewrite Memory in Fmem;exact Fmem.
Qed.
End Qa2b.
Module QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b QbJ Qa1I Qa1E Qa18 Qa0Z Qa0X QnG Qa0Y Qa0 QfN Qa1J Qa1D Q6K Qa10 Qa19 Qa1Y Qau QfT.
Definition YaUP {F} (s:state 64 F)fp:=exists hp sp,YaK s hp fp sp/\ Ybz hp fp sp.
Lemma YaUQ {F} (s t:state 64 F)hp fp sp root fs mode:Yw8 s hp fp sp root fs mode ->evaluate(snd YkK,s)=(None,t) ->YaUP t fp.
Proof.
intros(M&P&O&Top&Md&Ch&Own&Kind)Run.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Room:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Size)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)as(next&m&_&Pt&Ot&_);exists next,sp;auto.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst;rewrite(YaA9 s Md Top)in Run.
destruct(YcY _ _ _ _ Run)as(w& [= <-] & ->);exists hp,sp;auto.
+destruct f as[|slot].
*destruct(YaG3 s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md ltac:(lia)Cap Ch Run)as(prev&_&_&_&Pt&Ot&_);exists(Yab hp(n2w 56)),sp;exact(conj Pt Ot).
*destruct(proj1 Own)as(br&Br&Safe).
destruct(YaFv s t hp fp sp scratchEnd br root child slot fs(w2n sp-w2n fp)M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(top&frames&mode&_&_&Pt&_);exists hp,sp;auto.
- destruct(YaHg s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &m&_&Pt&Ot&_).
exists next,sp';auto.
Qed.
Fixpoint falls_through(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>falls_through q|Seq x y|If _ x y=>falls_through x&&falls_through y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|_=>ordinary_code p end.
Lemma Yiq {F} p:falls_through p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Proof.
induction p;cbn[falls_through];intros H st t r E;try solve[exact(YaBc _ H _ _ _ E)|discriminate H].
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
Lemma YaUR {F} (s t:state 64 F)r:evaluate(snd YkK,s)=(r,t) ->YaBb r.
Proof. apply Yiq;vm_compute;reflexivity. Qed.
Import Qik.
Lemma witness_scan_frame {F} rank(s:state 64 F)fp:Y4I s rank ->YaUP s fp ->forall r t,evaluate(witness_scan,s)=(r,t) ->successful r ->r=None/\ YaUP t fp.
Proof.
revert s;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s ranked frame r t E good.
destruct ranked as[(-> &stop)|(hp&fp' &sp&root&fs&mode&config& ->)].
- rewrite(YaAA s stop)in E;injection E as<- <-;auto.
- assert(same:fp'=fp).
{ destruct frame as(h&sp0& (_&Fp&_) &_).
destruct config as(_& (_&Fp' &_) &_);rewrite Fp in Fp';injection Fp' as ->;reflexivity. }
subst fp'. unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst YkK))as[[[v]| | ]|];try solve[injection E as<- _;contradiction].
destruct(bool_decide _);[injection E as<- <-;auto|].
destruct(clock s=?0);[injection E as<- _;contradiction|].
destruct(evaluate(snd YkK,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUR _ _ _ B)as exit;destruct res;try contradiction;injection E as<- _;contradiction.
+destruct(YaHy(dec_clock s)u hp fp sp root fs mode config B)as(n&lt&next).
exact(IH n lt u next(YaUQ(dec_clock s)u hp fp sp root fs mode config B)r t E good).
Qed.
Definition YaUS {F} (s:state 64 F)p fp:=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->YaUP t fp.
Lemma YaUT {F} p(s:state 64 F)fp:after_declarations s p(fun u=>YaUS u(drop_declarations p)fp) ->YaUS s p fp.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg&u&V&run& ->).
exact(IH p _(H _ V)v u run).
Qed.
Theorem YaUU {F} (s:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->YaUS s(Yi guestFn__decode_witness_node_body)fp.
Proof.
intros M P O;apply YaUT.
change(drop_declarations(Yi guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YaUS.
cbn[Yi guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4I entry(Yoj(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yw8;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbL(n2w 0) /\ Ya entry Ygn(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(start:YaUP entry fp)by(exists hp,sp;split;assumption).
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as eq _;subst res;destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(bad&_);discriminate bad.
- destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(_&done).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact done.
Qed.
End QcJ.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN.
Definition YaUV:=While(fst YJW) (snd YJW).
Lemma YaUW {F} (s:state 64 F)n i:Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w i) ->n<13 ->i<=13 ->eval s(fst YJW)=Some(ValWord(if i<=?n then n2w 1 else n2w 0)).
Proof.
intros D I N B;change(fst YJW)with(@Cmp 64 NotLower(Var Local(strlit "db")) (Var Local(strlit "i"))).
cbn[eval];rewrite D,I;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.ltb_spec n i),(N.leb_spec i n);try lia;reflexivity.
Qed.
Lemma YaUX {F} n(P:N->state 64 F->Prop) :n<13 ->
(forall i(s t:state 64 F),i<=n ->Ya s(strlit "i") (n2w i) ->P i s ->evaluate(snd YJW,dec_clock s)=(None,t) ->P(i+1)t) ->forall(s t:state 64 F)i r,Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w i) ->i<=n+1 ->P i s ->
(r=None \/exists v,r=Some(panSem.Return v)) ->evaluate(YaUV,s)=(r,t) ->r=None/\ P(n+1)t.
Proof.
intros Cap Step s;remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K t i r D I B Inv Good E;unfold YaUV in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaUW _ _ _ D I Cap ltac:(lia))in E.
destruct(N.leb_spec i n)as[Active|Over];[|change((None,s)=(r,t))in E;injection E as<- <-;replace(n+1)with i by lia;auto].
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Zero;[destruct Good as[->|[rv ->]];discriminate E|apply N.eqb_neq in Zero].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YJW,dec_clock s))as[out u]eqn:Body.
pose proof(Yiq(snd YJW)eq_refl(dec_clock s)u out Body)as Flow.
destruct out as[exit|];[destruct exit;try contradiction;destruct Good as[->|[rv ->]];discriminate E|].
assert(Next:Ya u(strlit "i") (n2w(i+1))).
{ pose proof(YhO(strlit "i") (snd YJW)1 eq_refl(dec_clock s) (n2w i)I)as Nxt;rewrite Body in Nxt;rewrite<-word_add_n2w;exact Nxt. }
assert(Db:Ya u(strlit "db") (n2w n)).
{ unfold Ya;rewrite(Ybi(strlit "db") (snd YJW)eq_refl _ _ _ Body Logic.I);exact D. }
pose proof(evaluate_clock _ _ _ _ Body)as Time;cbn[clock dec_clock set_clock]in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(i+1)r Db Next ltac:(lia) (Step _ _ _ Active I Inv Body)Good E).
Qed.
Lemma YaUY {F} n(P:N->state 64 F->Prop) (s t:state 64 F)ret:n<13 ->Ya s(strlit "db") (n2w n) ->P 0(set_var(strlit "i")(ValWord(n2w 0))s) ->
(forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YJW,dec_clock u)=(None,v) ->P(i+1)v) ->evaluate(Yi guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->exists last,P(n+1)last/\ memory t=memory last.
Proof.
intros Cap Db Start Step E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin&V&Body& ->);injection V as<-.
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
lazymatch type of Body with context[evaluate(?p,?u)]=>change(evaluate(p,u))with(evaluate(YaUV,entry))in Body end.
destruct(evaluate(YaUV,entry))as[r last]eqn:L.
assert(Good:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Body as ->_;eauto|auto]. }
assert(D:Ya entry(strlit "db") (n2w n) /\ Ya entry(strlit "i") (n2w 0)).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct D as[D I];destruct(YaUX n P Cap Step entry last 0 r D I ltac:(lia)Start Good L)as[->Post].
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ.
Lemma YaUZ base j k slot:j<13 ->k<4 ->slot<13 ->j<>slot ->YaUM base(base+n2w(32*j+8*k))%w slot.
Proof.
intros J K B Diff l L Eq;apply Yds in Eq;try(change(dimword 64)with 18446744073709551616);lia.
Qed.
Definition YAo(dst src:word 64) :=forall i j k,i<13 ->j<13 ->k<4 ->YaUM dst(src+n2w(32*j+8*k))%w i.
Lemma YaUa dst src:w2n dst+416<=dimword 64 ->w2n src+416<=dimword 64 ->
(w2n dst+416<=w2n src \/w2n src+416<=w2n dst) ->YAo dst src.
Proof.
intros D S Gap i j k I J K l L Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Lemma YaUb {F} (s t:state 64 F)base i n:
(forall k,k<4 ->YtG t base i k=YtG s base i k) ->Yvu s base i n ->Yvu t base i n.
Proof.
intros T(a&b&c&d&V&A&B&C&D);exists a,b,c,d;rewrite !T by lia;auto.
Qed.
Definition division_args {F} (s:state 64 F)dst src shift q:=code s=Yh/\ Ya s(strlit "a")dst/\ Ya s(strlit "b")src/\
Ya s(strlit "s") (n2w shift) /\ YoG s(strlit "q")q.
Lemma YaUc {F} (s t:state 64 F)dst src shift q:division_args s dst src shift q ->evaluate(snd YJW,dec_clock s)=(None,t) ->division_args t dst src shift q.
Proof.
intros(C&A&B&Sh&v&Q&V)E;unfold division_args.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
unfold Ya;split;[rewrite(Ybi(strlit "a") (snd YJW)eq_refl _ _ _ E Logic.I);exact A|].
split;[rewrite(Ybi(strlit "b") (snd YJW)eq_refl _ _ _ E Logic.I);exact B|].
split;[rewrite(Ybi(strlit "s") (snd YJW)eq_refl _ _ _ E Logic.I);exact Sh|].
exists v;split;[rewrite(Ybi(strlit "q") (snd YJW)eq_refl _ _ _ E Logic.I);exact Q|exact V].
Qed.
Definition YaUd {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=division_args s dst src shift q/\ Yvu s src n lead/\
(if i<=?n then Yvu s dst(shift+n)top else
forall k,k<4 ->YtG s dst(shift+n)k=panSem.Word(n2w 0)) /\
forall j k,shift+n<j<13 ->k<4 ->YtG s dst j k=YtG orig dst j k.
Lemma YaUe {F} (orig s t:state 64 F)dst src shift n q lead top i:shift+n<13 ->YAo dst src ->q<Yhs ->lead<Yhs ->bn_mul q lead=top ->i<=n ->Ya s(strlit "i") (n2w i) ->YaUd orig dst src shift n q lead top i s ->evaluate(snd YJW,dec_clock s)=(None,t) ->YaUd orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q L Product Active I(Args&Src&Top&High)Run.
pose proof(YaUc _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C&A&B&Sh&Qn).
pose proof(YaUO(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YaUb s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+destruct(N.leb_spec(i+1)n)as[Earlier|Last].
*apply(YaUb s);[intros k K;apply Frame,YaUZ;lia|exact Top].
*assert(i=n)by lia;subst i;intros k K.
pose proof(YaUK(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q L Product Cap Run(shift+n)k Cap K)as Z.
rewrite N.eqb_refl in Z;exact Z.
+intros j k J K;rewrite<- (High j k J K);apply Frame,YaUZ;lia.
Qed.
Theorem YaUf {F} (s t:state 64 F)dst src shift n q lead top ret:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->Yvu s src n lead ->Yvu s dst(shift+n)top ->shift+n<13 ->YAo dst src ->q<Yhs ->lead<Yhs ->bn_mul q lead=top ->evaluate(Yi guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
(forall k,k<4 ->YtG t dst(shift+n)k=panSem.Word(n2w 0)) /\
(forall j k,shift+n<j<13 ->k<4 ->YtG t dst j k=YtG s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q L Product E.
set(P:=YaUd s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YaUd;destruct Args as(C&A&B&Sh&v&V&Val).
split;[unfold division_args,Ya,YoG;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YaUY n P s t ret ltac:(lia)D Start(fun i u v=>YaUe s u v dst src shift n q lead top i Cap Disjoint Q L Product)E)as(last&Post&Mem).
destruct Post as(_&_&Zero&High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
unfold YtG in*;rewrite Mem;auto.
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
Import Qa0d Qa0c Qa28 Qdf Ql2.
Local Opaque evaluate.
Definition zero_parts:=match YaPi with Dec _ _ _(Seq(While g b)_)=>(g,b)|_=>(Const(n2w 0),panLang.Skip)end.
Definition YaUg(bs:list(word 64)) :word 64:=if List.forallb(fun w=>bool_decide(w=n2w 0))bs then n2w 1 else n2w 0.
Lemma YaUh {F} (s:state 64 F)p i byte:Ya s(strlit "p")p ->Ya s YCi i ->prefix_byte s(p+i)%w byte ->evaluate(snd zero_parts,s)=if decide(byte=n2w 0)then(None,set_var YCi(ValWord(YaB5 i))s)else(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros P I(raw&Read& ->).
set(byte:=w2w raw:word 64).
set(e:=LoadByte(Op Add[Var Local(strlit "p");Var Local YCi]):exp 64).
assert(A:eval s e=Some(ValWord byte)).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YCi])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord byte));rewrite(Ya7p _ _ _ _ _ P I);cbn[ValWord];rewrite Read;reflexivity. }
change(snd zero_parts)with(Seq(If(Cmp NotEqual e(Const(n2w 0))) (panLang.Return(Const(n2w 0)))panLang.Skip) (Assign Local YCi(QU.increment YCi(n2w 1)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord(if decide(byte=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold e;rewrite A;cbn[word_cmp ValWord];unfold bool_decide;repeat destruct(decide _);congruence||reflexivity. }
rewrite G;fold byte;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body];change(eval _(QU.increment YCi(n2w 1)))with(eval s(QU.increment YCi(n2w 1)));rewrite(QU.Ybe _ _ _ _ I),(YaQO s _ _ _ I);reflexivity.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YaUi {F} bs(s:state 64 F)p i n:Ya s(strlit "p")p ->Ya s YCi i ->Ya s(strlit "n")n ->w2n i+N.of_nat(List.length bs)=w2n n ->length_bytes s p i bs ->checks s(While(fst zero_parts) (snd zero_parts))
(fun _=>YaUg bs=n2w 1) (fun v=>v=ValWord(YaUg bs)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes r t E;change(fst zero_parts)with(Cmp Lower(Var Local YCi) (Var Local(strlit "n")):exp 64)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local YCi) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(D:(w2n i<? w2n n)=false)by(apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change((None,s)=(r,t))in E;injection E as<- <-;reflexivity.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUh(dec_clock s)p i b P I Byte)in E.
unfold YaUg;cbn[List.forallb];unfold bool_decide;destruct(decide(b=n2w 0))as[Z|NZ];cbn[andb].
+set(u:=set_var YCi(ValWord(YaB5 i)) (dec_clock s))in*.
eapply(IH u(YaB5 i));[| | | | |exact E].
*unfold u,Ya,YCi;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YCi;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB5,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB6 s);[reflexivity|reflexivity|reflexivity|exact Rest].
+injection E as<- <-;reflexivity.
Qed.
Theorem YaUj {F} (s t:state 64 F)p n bs v:Ya s(strlit "p")p ->Ya s(strlit "n")n ->N.of_nat(List.length bs)=w2n n ->length_bytes s p(n2w 0)bs ->evaluate(YaPi,s)=(Some(panSem.Return v),t) ->v=ValWord(YaUg bs).
Proof.
intros P L Width Bytes E.
assert(H:checks s YaPi(fun _=>False) (fun x=>x=ValWord(YaUg bs))).
{ apply Ya83;intros i[= <-];apply Ya7y.
set(st:=set_var YCi(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YCi(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YCi;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(YaUi bs st p(n2w 0)n P' I L' Width(YaB6 s st _ _ _ eq_refl eq_refl eq_refl Bytes)r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];apply Ya82;intros x[= <-];rewrite Post;reflexivity. }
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
Import Qa0d Qa0c Qa28 Qdf Ql2 Qa22 Qa2e Qg5 Qio Qah QcD.
Local Opaque evaluate Yh.
Definition YaUk {F} (s:state 64 F)base index bytes:=N.of_nat(List.length bytes)=32/\ length_bytes s(Ygr base index 32) (n2w 0)bytes.
Lemma YaUl:FLOOKUP Yh(strlit "is_zero_bytes")=Some([(strlit "p",One);(strlit "n",One)],(YaPi,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YaUm {F}:@Y3U F YaPB.
Proof.
apply(@Yf7 F(grant(strlit "is_zero_bytes")no_reads)).
- apply Ya8j;[apply Yhb|];apply(Ya8i no_reads _ _ _ _ YaUl Yhb);reflexivity.
- reflexivity.
Qed.
Lemma YaUn {F} (s t:state 64 F)p i bs r:code s=Yh ->Ya s(strlit "a")p ->Ya s Y9H i ->YaUk s p i bs ->r=None \/ (exists v,r=Some(panSem.Return v)) ->evaluate(YaPA,s)=(r,t) ->r=if decide(YaUg bs=n2w 0)then Some(panSem.Return(ValWord i))else None.
Proof.
intros C A I[Width Bytes]Good E.
unfold YaPA in E;cbn[Yi guestFn_fq_poly_deg body]in E.
destruct(YQb _ _ _ _ _ _ _ _ Good E)as(args&pc&ls&sh&ret&u&last&Args&Lookup&Call&Tail&End).
change(extra.OPT_MMAP(eval s) [indexed_address(strlit "a")Y9H 32;Const(n2w 32)]=Some args)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(YuA _ _ _ _ _ 32 A I)in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,YaUl in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- <- <-.
match type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ptr:Ya entry(strlit "p") (Ygr p i 32) /\ Ya entry(strlit "n") (n2w 32)).
{ unfold Ya,entry;change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord(Ygr p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "p")=Some(ValWord(Ygr p i 32)) /\ FLOOKUP(FEMPTY|+ (strlit "p",ValWord(Ygr p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite !FLOOKUP_UPDATE;auto. }
destruct Ptr as[P Nn];pose proof(YaUj entry u _ _ bs _ P Nn Width(YaB6 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)Call)as ->.
set(st:=set_var(strlit "z") (ValWord(YaUg bs)) (set_locals(locals s)u))in*.
assert(Z:Ya st(strlit "z") (YaUg bs))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ii:Ya st Y9H i)by(unfold st,Ya,Y9H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
assert(G:eval st(Cmp Equal(Var Local(strlit "z")) (Const(n2w 0)))=Some(ValWord(if decide(YaUg bs=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Z;cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);reflexivity. }
rewrite G in Tail;destruct(decide _)in*.
- change(evaluate(panLang.Return(Var Local Y9H),st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Ii in Tail;injection Tail as<- _;reflexivity.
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
Import Qa0d Qa0c Qa28 Qdf Ql2 Qa22 Qa2e Qg5 Qio Qah QcD Qa2f QdP QGJ Qyo Qjb QaO.
Local Opaque evaluate Yh.
 
Fixpoint coefficient_view {F} (s:state 64 F)p(count:word 64) (cs:list(list(word 64))) :=match cs with[]=>True|bs::rest=>let i:=(count-n2w 1)%w in YaUk s p i bs/\ coefficient_view s p i rest end.
Fixpoint first_nonzero(count:word 64) (cs:list(list(word 64))) :option(word 64) :=match cs with[]=>None|bs::rest=>let i:=(count-n2w 1)%w in
if decide(YaUg bs=n2w 0)then Some i else first_nonzero i rest end.
Lemma YaUo {F} (s t:state 64 F)base cs:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->forall w,coefficient_view s base w cs ->coefficient_view t base w cs.
Proof.
intros M D B;induction cs as[|b cs IH];intros w H;[exact I|];destruct H as[[Width Bytes]Tail];split.
- split;[exact Width|eapply YaB6;eassumption].
- apply IH,Tail.
Qed.
Lemma YaUp {F} (s t:state 64 F)p w bs r:code s=Yh ->Ya s(strlit "a")p ->Ya s Y9H w ->YaUk s p(w-n2w 1)%w bs ->r=None \/ (exists v,r=Some(panSem.Return v)) ->evaluate(YaPB,s)=(r,t) ->r=if decide(YaUg bs=n2w 0)then Some(panSem.Return(ValWord(w-n2w 1)%w))else None.
Proof.
intros C A W[Width Bytes]Good E;unfold YaPB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Yw3 _))in E.
cbn[Yw3 evaluate_body]in E.
assert(V:eval s(Op Sub[Var Local Y9H;Const(n2w 1)])=Some(ValWord(w-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite W;reflexivity).
rewrite V,(YaQO _ _ _ _ W)in E.
set(mid:=set_var Y9H(ValWord(w-n2w 1)%w)s);change(evaluate(YaPA,mid)=(r,t))in E.
eapply(YaUn mid t p _ bs r C);[| | |exact Good|exact E].
- unfold mid,Ya,Y9H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Width|eapply(YaB6 s);[reflexivity|reflexivity|reflexivity|exact Bytes]].
Qed.
Lemma YaUq {F} cs(s:state 64 F)p w:code s=Yh ->Ya s(strlit "a")p ->Ya s Y9H w ->N.of_nat(List.length cs)=w2n w ->coefficient_view s p w cs ->checks s YaPC(fun _=>first_nonzero w cs=None) (fun v=>exists d,first_nonzero w cs=Some d/\ v=ValWord d).
Proof.
revert s w;induction cs as[|b cs IH];intros s w C A W Len View r t E;unfold YaPC in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(positive_guard Y9H)=Some(ValWord(if 0<? w2n w then n2w 1 else n2w 0)))by(cbn[positive_guard eval];rewrite W;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(B:(0<? w2n w)=false)by(apply N.ltb_ge;cbn in Len;lia).
rewrite B in E;change((None,s)=(r,t))in E;injection E as<- <-;reflexivity.
- change(N.of_nat(Datatypes.S(List.length cs))=w2n w)in Len;rewrite Nat2N.inj_succ in Len.
assert(B:(0<? w2n w)=true)by(apply N.ltb_lt;lia);rewrite B in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaPB,dec_clock s))as[out u]eqn:Step;destruct View as[[Width Bytes]Rest].
assert(Byte:YaUk(dec_clock s)p(w-n2w 1)%w b)by(split;[exact Width|exact(YaB6 s(dec_clock s)_ _ _ eq_refl eq_refl eq_refl Bytes)]).
destruct out as[exit|];[destruct exit|];try solve[injection E as<- <-;exact Logic.I].
+exfalso;exact(break_free_sound YaPB eq_refl _ _ Step).
+exfalso;pose proof(YhO(strlit "a")YaPB 0 eq_refl(dec_clock s)p A)as K;rewrite Step in K;exact K.
+injection E as<- <-;pose proof(YaUp(dec_clock s)u p w b _ C A W Byte(or_intror(ex_intro _ _ eq_refl))Step)as H;cbn[first_nonzero];destruct(decide _)in*;[injection H as ->;eexists;auto|discriminate H].
+pose proof(YaUp(dec_clock s)u p w b _ C A W Byte(or_introl eq_refl)Step)as H;cbn[first_nonzero];destruct(decide _)in*;[discriminate H|].
pose proof(YaUm(dec_clock s)u _ C Step)as Mem;apply(f_equal fst)in Mem.
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Endian&_).
refine(IH u(w-n2w 1)%w _ _ _ _ _ r t _);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)| | | | |exact E].
*unfold Ya;rewrite(Ybi(strlit "a")YaPB eq_refl _ _ _ Step I);exact A.
*exact(YaKL Y9H YaPA(dec_clock s)u w _ W eq_refl Step I).
*rewrite word_sub_w2n;[change(N.of_nat(List.length cs)=w2n w-1);lia|rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n w);lia].
*exact(YaUo s u p cs Mem Dom Endian _ Rest).
Qed.
Definition YaUr(d:option(word 64)):=match d with Some w=>w|None=>(n2w 0-n2w 1)%w end.
Theorem YaUs {F} (s t:state 64 F)p w cs v:code s=Yh ->Ya s(strlit "a")p ->Ya s(strlit "n")w ->N.of_nat(List.length cs)=w2n w ->coefficient_view s p w cs ->evaluate(Yi guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->v=ValWord(YaUr(first_nonzero w cs)).
Proof.
intros C A W Len View E.
assert(H:checks s(Yi guestFn_fq_poly_deg) (fun _=>False) (fun v=>v=ValWord(YaUr(first_nonzero w cs)))).
{ apply Ya83;intros x Init;cbn[eval]in Init;rewrite W in Init;injection Init as<-.
apply Ya7y;set(st:=set_var Y9H(ValWord w)s).
assert(V:Ya st(strlit "a")p/\ Ya st Y9H w)by(unfold st,Ya,Y9H;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct V as[P I];intros r u R;pose proof(YaUq cs st p w C P I Len(YaUo s st p cs eq_refl eq_refl eq_refl _ View)r u R)as Post.
destruct r as[res|];[destruct res;try exact Logic.I;destruct Post as(d&D& ->);rewrite D;reflexivity|].
apply Ya82;intros z[= <-];rewrite Post;reflexivity. }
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ.
Definition YaUt:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Definition YaUu:exp 64:=panLang.RStruct[panLang.Const(n2w 4332616871279656263);panLang.Const(n2w 10917124144477883021);panLang.Const(n2w 13281191951274694749);panLang.Const(n2w 3486998266802970665)].
Lemma YaUv:number YaUt Yhs.
Proof. do 4 eexists;split;reflexivity. Qed.
Definition YaUw:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");YaUu]:prog 64.
Lemma YaUx {F} (s t:state 64 F)d v:code s=Yh ->YoG s(strlit "d")d ->evaluate(Seq YaUw(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->number v((d+Yhs)mod YT7).
Proof.
intros C(dv&D&Num)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaUw,s))as[[res|]u]eqn:Step.
- injection E as ->_;exfalso;exact(YaMY _ _ _ _ _ _ Step).
- destruct(YaMW _ _ _ _ _ Step)as(args&p&ls&sh&w&z&A&L&Run&Slots).
cbn[extra.OPT_MMAP eval YaUu]in A;rewrite D in A;injection A as<-.
set(st:=set_var(strlit "m")YaUt s).
pose proof(@YaS0 F st(strlit "d") (strlit "m")d Yhs[dv;YaUt]p ls sh w z C)as H.
assert(Out:number w((d+Yhs)mod YT7)).
{ apply H;[exists dv;split;[|exact Num]|exists YaUt;split;[|exact YaUv]| |exact L|].
1,2:unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
- unfold st;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,D;reflexivity.
- unfold st;exact Run. }
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Slots,FLOOKUP_UPDATE in E.
change((if size_of_sh_with_ctxt(structs u)(shape_of w)<=?32 then(Some(panSem.Return w),empty_locals u)else(Some Error,u))=(Some(panSem.Return v),t))in E.
destruct(size_of_sh_with_ctxt(structs u)(shape_of w)<=?32);[injection E as ->_;exact Out|discriminate E].
Qed.
Theorem YaUy {F} (s t:state 64 F)x y v:code s=Yh ->YoG s(strlit "a")x ->YoG s(strlit "b")y ->x<Yhs ->y<Yhs ->evaluate(Yi guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(Y2t x y Yhs).
Proof.
intros C X Y Xb Yb E;unfold Y2t;destruct(N.ltb_spec x y)as[Lt|Ge];[|exact(YaSq s t x y v C X Y Ge E)].
cbn[Yi guestFn_fq_sub body]in E.
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP6 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
rewrite(proj2(N.ltb_lt _ _)Lt)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(YQA true)) (set_locals(locals s)u))in*.
assert(Xm:YoG mid(strlit "a")x/\ YoG mid(strlit "b")y).
{ unfold mid,YoG;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm&Ym).
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaRy F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in*.
assert(Cst:code st=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:YoG st(strlit "d") (YaRx x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(n2w 1)))by(unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If guard YaUw panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
rewrite<-(YaSA x y Yhs Lt Yb Xb ltac:(vm_compute;reflexivity));apply(YaUx st fin _ v Cst Dst).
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa5 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c.
Lemma YaUz {F} (s t:state 64 F)e exp base i n v:i<13 ->eval s e=Some(ValWord(base+n2w(32*i))%w) ->eval s exp=Some v ->number v n ->evaluate(panLang.Store e exp,s)=(None,t) ->Yvu t base i n.
Proof.
intros I A V(a&b&c&d& -> &Nn)E;exists a,b,c,d;split;[exact Nn|].
unfold YtG;repeat split;rewrite(YaSu _ _ _ _ _ _ _ _ _ _ I A V E)by(change(dimword 64)with 18446744073709551616;lia).
all:cbn[limb_writes offset_value];repeat match goal with|- context[?x=? ?y]=>destruct(N.eqb_spec x y)end;reflexivity||lia.
Qed.
Theorem YaV0 {F} (s t:state 64 F)x y base shift i:code s=Yh ->YoG s(strlit "ai")x ->YoG s(strlit "p")y ->x<Yhs ->y<Yhs ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->shift+i<13 ->evaluate(YaTb,s)=(None,t) ->Yvu t base(shift+i) (Y2t x y Yhs).
Proof.
intros C(av&A&An) (pv&P&Pn)Xb Yb Base Sh Id Bound E.
destruct(Ya3 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya3 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMW _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "fq_sub")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_sub,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y2t x y Yhs))by(apply(YaUy entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Xb|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTY=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTc;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@Yf7 F _ Yhb YaTa eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(Y0A z t);[exact(f_equal fst End)|exact(YaUz mid z YaTY(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YaV1 {F} (s t:state 64 F)dst src shift i quotient lead top:code s=Yh ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->YoG s(strlit "q")quotient ->Yvu s src i lead ->Yvu s dst(shift+i)top ->quotient<Yhs ->lead<Yhs ->top<Yhs ->shift+i<13 ->evaluate(snd YJW,s)=(None,t) ->Yvu t dst(shift+i) (Y2t top(bn_mul quotient lead)Yhs).
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Lb Tb Bound Run.
destruct(YdV _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUI s YaTQ src i lead bi);[|exact Lead|exact Read].
unfold YaTQ;rewrite(YuA _ _ _ _ _ 32 B I);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YaUJ sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yh)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(YdV _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUI sp YaTY dst(shift+i)top ai(YaTc sp dst shift i Da Ss Ii));[apply(Y0A s);assumption|exact Ai]. }
change(Yvu fin dst(shift+i) (Y2t top(bn_mul quotient lead)Yhs)).
apply(YaV0 sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact Tb|exact(proj1(YaS6 quotient lead Qb Lb))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
Definition YRs {F} (s:state 64 F)base:=forall j,j<13 ->exists x,Yvu s base j x/\ x<Yhs.
Lemma YaV2 {F} (s t:state 64 F)dst src shift i q:division_args s dst src shift q ->Ya s(strlit "i") (n2w i) ->YRs s dst ->YRs s src ->q<Yhs ->shift+i<13 ->YAo dst src ->evaluate(snd YJW,dec_clock s)=(None,t) ->YRs t dst/\ YRs t src.
Proof.
intros(C&A&B&Sh&Qn)I D S Q Cap Apart E.
destruct(D(shift+i)Cap)as(x&X&Xb);destruct(S i ltac:(lia))as(y&Y&Yb).
pose proof(YaV1(dec_clock s)t dst src shift i q y x C A B Sh I Qn Y X Q Yb Xb Cap E)as Stored.
pose proof(YaUO(dec_clock s)t dst shift i C A Sh I E)as Frame.
split;intros j J.
- destruct(N.eq_dec j(shift+i))as[->|Diff].
+exists(Y2t x(bn_mul q y)Yhs);split;[exact Stored|].
pose proof(proj1(YaS6 q y Q Yb));unfold Y2t;destruct(N.ltb_spec x(bn_mul q y));lia.
+destruct(D j J)as(z&Z&Zb);exists z;split;[apply(YaUb s);[intros k K;apply Frame,YaUZ;lia|exact Z]|exact Zb].
- destruct(S j J)as(z&Z&Zb);exists z;split;[apply(YaUb s);[intros k K;apply Frame,Apart;lia|exact Z]|exact Zb].
Qed.
Theorem YaV3 {F} (s t:state 64 F)dst src shift n q ret:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->YRs s dst ->YRs s src ->q<Yhs ->shift+n<13 ->YAo dst src ->evaluate(Yi guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->YRs t dst/\ YRs t src.
Proof.
intros Args Db D S Q Cap Apart E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q/\ YRs u dst/\ YRs u src).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C&A&B&Sh&v&V&Val);unfold P;split;[|auto].
unfold division_args,YoG,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YJW,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I(Ar&Du&Su)Body;split;[exact(YaUc _ _ _ _ _ _ Ar Body)|exact(YaV2 u v dst src shift i q Ar I Du Su Q ltac:(lia)Apart Body)]. }
destruct(YaUY n P s t ret ltac:(lia)Db Start Step E)as(last& (_&Dt&St) &Mem).
split;intros j J;first[destruct(Dt j J)as(x&X&Xb);exists x;split;[exact(Y0A last t dst j x Mem X)|exact Xb]|destruct(St j J)as(x&X&Xb);exists x;split;[exact(Y0A last t src j x Mem X)|exact Xb]].
Qed.
End Qa2i.
Module QUb.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Definition YyF {F} (s:state 64 F)base:=forall j k,j<13 ->k<4 ->let p:=(base+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs s p.
Definition YV4 {F} (s:state 64 F)base cutoff:=forall j k,cutoff<=j<13 ->k<4 ->YtG s base j k=panSem.Word(n2w 0).
End QUb.
Module QUw.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb.
Definition YaV4 {F} (s:state 64 F)base j k:=match YtG s base j k with panSem.Word w=>w end.
Definition YaV5 {F} (s:state 64 F)base j b:word 64:=w2w(get_byte(n2w(b mod 8)) (YaV4 s base j(b/8)) (be s)).
Fixpoint sample_bytes(count:nat) (offset:N) (f:N->word 64) :=match count with O=>[]|S k=>f offset::sample_bytes k(offset+1)f end.
Lemma YaV6 count off f:List.length(sample_bytes count off f)=count.
Proof. revert off;induction count;intros;cbn;auto. Qed.
Lemma YaV7 count off f:List.forallb(fun w=>bool_decide(w=n2w 0)) (sample_bytes count off f)=true<->forall b,off<=b<off+N.of_nat count ->f b=n2w 0.
Proof.
revert off;induction count as[|count IH];intros off;[cbn;split;intros;lia||reflexivity|].
cbn[sample_bytes List.forallb];rewrite Bool.andb_true_iff,bool_decide_spec,IH,Nat2N.inj_succ;split.
- intros[H R]b B;destruct(N.eq_dec off b)as[<-|D];[exact H|apply R;lia].
- intro R;split;[apply R;lia|intros;apply R;lia].
Qed.
Lemma YaV8 {F} (s:state 64 F)base j k:YtG s base j k=panSem.Word(YaV4 s base j k).
Proof. unfold YaV4;destruct(YtG s base j k);reflexivity. Qed.
Lemma YaV9(x:word8): (w2w x:word 64)=n2w 0 ->x=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold w2w in E;rewrite w2n_n2w,N.mod_small in E by(pose proof(w2n_lt x);change(w2n x<18446744073709551616);change(w2n x<256)in H;lia).
change(w2n x=0)in E;rewrite<-(n2w_w2n x),E;reflexivity.
Qed.
Lemma YaVA {F} (s:state 64 F)base j b:j<13 ->b<32 ->YyF s base ->prefix_byte s(base+n2w(32*j+b))%w(YaV5 s base j b).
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
exists(get_byte(n2w lane) (YaV4 s base j k) (be s));split;[|reflexivity].
rewrite Addr;unfold mem_load_byte;rewrite Aligned.
pose proof(YaV8 s base j k)as W;change(memory s p=panSem.Word(YaV4 s base j k))in W;rewrite W.
destruct(classical_dec _);[|contradiction];f_equal;rewrite<-(get_byte_cycle(p+n2w lane)%w _ _ ltac:(change(8<=64);lia)).
change(dimindex 64/8)with 8;rewrite Low;reflexivity.
Qed.
Definition YaVB {F} (s:state 64 F)base j:=sample_bytes 32 0(YaV5 s base j).
Lemma YaVC {F} (s:state 64 F)base j:j<13 ->YyF s base ->YaUk s base(n2w j) (YaVB s base j).
Proof.
intros J Region;split;[unfold YaVB;rewrite YaV6;reflexivity|].
assert(Run:forall(count:nat)off,off+N.of_nat count<=32 ->length_bytes s(Ygr base(n2w j)32) (n2w off) (sample_bytes count off(YaV5 s base j))).
{ induction count as[|count IH];intros off Room;[exact Logic.I|];rewrite Nat2N.inj_succ in Room;split.
- unfold Ygr;rewrite word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,(N.mul_comm j 32);apply YaVA;try assumption;lia.
- unfold YaB5;rewrite word_add_n2w;apply IH;lia. }
apply Run;reflexivity.
Qed.
Definition YZn {F} (s:state 64 F)base j:=forall k,k<4 ->YtG s base j k=panSem.Word(n2w 0).
Lemma YaVD {F} (s:state 64 F)base j:
(forall b,b<32 ->YaV5 s base j b=n2w 0) <->YZn s base j.
Proof.
split.
- intros Z k K;rewrite YaV8;f_equal;apply(word_eq_of_get_byte _ _(be s)).
{ split;[change(8<=64);lia|exists 8;reflexivity]. }
intros lane L;change(lane<8)in L;specialize(Z(lane+k*8)ltac:(lia)).
unfold YaV5 in Z;rewrite N.Div0.mod_add,N.div_add in Z by discriminate.
rewrite(N.mod_small _ _ L),(N.div_small _ _ L),N.add_0_l in Z.
rewrite get_byte_n2w_0;apply YaV9,Z.
- intros Zero b B;assert(K:b/8<4)by(apply N.div_lt_upper_bound;lia).
specialize(Zero _ K);rewrite YaV8 in Zero;injection Zero as Z;unfold YaV5;rewrite Z,get_byte_n2w_0;reflexivity.
Qed.
Lemma YaVE {F} (s:state 64 F)base j:YaUg(YaVB s base j)=if decide(YZn s base j)then n2w 1 else n2w 0.
Proof.
unfold YaUg,YaVB;destruct(List.forallb _ _)eqn:All;destruct(decide _)as[Z|NZ];try reflexivity.
- exfalso;apply NZ,YaVD;intros b B;apply(proj1(YaV7 32 0(YaV5 s base j))All);change(0<=b<32);lia.
- assert(Good:List.forallb(fun w:word 64=>bool_decide(w=n2w 0)) (sample_bytes 32 0(YaV5 s base j))=true).
{ apply YaV7;intros b B;apply(proj2(YaVD s base j)Z);exact(proj2 B). }
congruence.
Qed.
Lemma YaVF {F} (s:state 64 F)base j x:Yvu s base j x ->
(YZn s base j<->x=0).
Proof.
intros(a&b&c&d&Nn&A&B&C&D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;subst x;reflexivity.
- intros ->;pose proof(YaMM a b c d Nn)as Dig;injection Dig as -> -> -> ->.
intros k K;assert(k=0 \/k=1 \/k=2 \/k=3)by lia;destruct H as[->|[->|[->| ->]]];assumption.
Qed.
End QUw.
Module QT3.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Fixpoint descending_samples {F} (s:state 64 F)base(n:nat) :=match n with O=>[]|S k=>YaVB s base(N.of_nat k)::descending_samples s base k end.
Fixpoint highest_slot {F} (s:state 64 F)base(n:nat) :option N:=match n with O=>None|S k=>if decide(YZn s base(N.of_nat k))then highest_slot s base k else Some(N.of_nat k)end.
Lemma YaVG k: (n2w(N.of_nat(S k))-n2w 1:word 64)%w=n2w(N.of_nat k).
Proof. rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat k))with(N.of_nat k+1)by lia;rewrite<-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YaVH {F} (s:state 64 F)base n:YyF s base ->N.of_nat n<=13 ->coefficient_view s base(n2w(N.of_nat n)) (descending_samples s base n).
Proof.
intros A;induction n as[|k IH];intro B;[exact Logic.I|];cbn[descending_samples coefficient_view];rewrite YaVG;rewrite Nat2N.inj_succ in B.
split;[apply YaVC;assumption||lia|apply IH;lia].
Qed.
Lemma YaVI {F} (s:state 64 F)base n:first_nonzero(n2w(N.of_nat n)) (descending_samples s base n)=option_map n2w(highest_slot s base n).
Proof.
induction n as[|k IH];[reflexivity|];cbn[descending_samples highest_slot first_nonzero];rewrite YaVG,YaVE.
destruct(decide(YZn s base(N.of_nat k)));[exact IH|reflexivity].
Qed.
Lemma YaVJ {F} (s:state 64 F)base n:match highest_slot s base n with|Some d=>d<N.of_nat n/\ ~YZn s base d/\ forall j,d<j<N.of_nat n ->YZn s base j|None=>forall j,j<N.of_nat n ->YZn s base j end.
Proof.
induction n as[|k IH];[cbn;intros;lia|];cbn[highest_slot];rewrite Nat2N.inj_succ.
destruct(decide(YZn s base(N.of_nat k)))as[Z|NZ].
- destruct(highest_slot s base k)as[d|];[destruct IH as(B&H&High);split;[lia|split;[exact H|]]|];intros j J;destruct(N.eq_dec j(N.of_nat k))as[->|D];try exact Z;first[apply High;lia|apply IH;lia].
- split;[lia|split;[exact NZ|intros;lia]].
Qed.
Theorem YaVK {F} (s t:state 64 F)base v:code s=Yh ->Ya s(strlit "a")base ->Ya s(strlit "n") (n2w 13) ->YyF s base ->evaluate(Yi guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
(v=ValWord(n2w 0-n2w 1)%w/\ YV4 s base 0) \/exists d,d<13/\ v=ValWord(n2w d) /\ ~YZn s base d/\ YV4 s base(d+1).
Proof.
intros C A Nn Access E;pose proof(YaUs s t base(n2w 13) (descending_samples s base 13)v C A Nn ltac:(reflexivity)
(YaVH s base 13 Access ltac:(reflexivity))E)as Eq.
change(n2w 13:word 64)with(n2w(N.of_nat 13):word 64)in Eq;rewrite YaVI in Eq.
pose proof(YaVJ s base 13)as Spec;destruct(highest_slot s base 13)as[d|];cbn[option_map YaUr]in Eq.
- destruct Spec as(B&H&High);right;exists d;split;[exact B|split;[exact Eq|split;[exact H|]]].
intros j k J K;apply High;lia.
- left;split;[exact Eq|intros j k J K;apply Spec;lia].
Qed.
End QT3.
Module QUc.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay.
Lemma YaVL {F} (s t:state 64 F)dst src shift n q ret addr:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->shift+n<13 ->
(forall j,j<13 ->YaUM dst addr j) ->evaluate(Yi guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Args Db Cap Out E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q/\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C&A&B&Sh&v&V&Val);split;[|reflexivity].
unfold division_args,YoG,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YJW,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I(Ar&Mem)Body;split;[exact(YaUc _ _ _ _ _ _ Ar Body)|].
destruct Ar as(C&A&B&S&Q);rewrite<-Mem;exact(YaUO(dec_clock u)v dst shift i C A S I Body addr(Out(shift+i)ltac:(lia))). }
destruct(YaUY n P s t ret ltac:(lia)Db Start Step E)as(last& (_&Cell) &Mem);rewrite Mem;exact Cell.
Qed.
Definition YaVM(key:mlstring):=panLang.Call(Some(Some(Local,strlit "d0"),None)) (strlit "fq_poly_deg") [Var Local key;panLang.Const(n2w 13)]:prog 64.
Definition YaVN {F} (s:state 64 F)base(v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w/\ YV4 s base 0) \/exists d,d<13/\ v=ValWord(n2w d) /\ ~YZn s base d/\ YV4 s base(d+1).
Lemma YaVO {F} (s t:state 64 F)key base:code s=Yh ->Ya s key base ->YyF s base ->evaluate(YaVM key,s)=(None,t) ->exists v,locals t=locals s|+ (strlit "d0",v) /\ memory t=memory s/\ YaVN s base v.
Proof.
intros C Ptr Access E.
destruct(YaMW _ _ _ _ _ E)as(vs&p&ls&sh&v&z&Args&Look&Callee&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yi guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exists v;split;[exact Loc|split].
- exact(f_equal fst(@YTh F(arithmetic_function 2) (Ytn 2) (YaVM key)ltac:(vm_compute;reflexivity)s t _ C E)).
- lazymatch type of Callee with evaluate(_,?entry)=_=>exact(YaVK entry z base v C eq_refl eq_refl Access Callee)end.
Qed.
Definition YaVP:=panLang.Call(Some(None,None)) (strlit "fq_poly_submul")
[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]:prog 64.
Lemma YaVQ {F} (s t:state 64 F)dst src d n q:code s=Yh ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d ->YoG s(strlit "cf")q ->evaluate(YaVP,s)=(None,t) ->exists(entry final:state 64 F)ret,division_args entry dst src(d-n)q/\ Ya entry(strlit "db") (n2w n) /\
memory entry=memory s/\ evaluate(Yi guestFn_fq_poly_submul,entry)=(Some(panSem.Return ret),final) /\
memory t=memory final/\ locals t=locals s.
Proof.
intros C D S D0 D1 Le(v&V&Num)Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&E&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D,S,V,D0,D1 in Args;injection Args as<-.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(Decl:FLOOKUP Yh(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Yg7);(strlit "s",One);(strlit "db",One)],(Yi guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?entry)=_=>exists entry,z,ret end;split;[|split;[reflexivity|auto]].
unfold division_args;split;[exact C|split;[reflexivity|split;[reflexivity|split;[|exists v;split;[reflexivity|exact Num]]]]].
change(Some(@ValWord 64(n2w d-n2w n)%w)=Some(ValWord(n2w(d-n))));rewrite Sub;reflexivity.
Qed.
Definition division_tail:=Seq YaVP(YaVM(strlit "r0")).
Definition YZf {F} (s:state 64 F)base limit(v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w/\ YV4 s base 0) \/exists j,j<limit/\ v=ValWord(n2w j) /\ ~YZn s base j/\ YV4 s base(j+1).
Lemma YaVR {F} (s t:state 64 F)base d v:memory t=memory s ->YV4 s base d ->YaVN s base v ->YZf t base d v.
Proof.
intros Mem Z H;unfold YaVN,YZf,YZn,YV4,YtG in*;rewrite Mem.
destruct H as[Neg|(j&J&Eq&NZ&High)];[left;exact Neg|right;exists j;repeat split;try assumption].
destruct(N.lt_ge_cases j d);[assumption|exfalso;apply NZ;intros;apply Z;lia].
Qed.
Lemma YaVS {F} (s t:state 64 F)dst src d n q lead top:code s=Yh ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->YoG s(strlit "cf")q ->Yvu s src n lead ->Yvu s dst d top ->YRs s dst ->YRs s src ->YAo dst src ->YyF s dst ->q<Yhs ->lead<Yhs ->bn_mul q lead=top ->YV4 s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->exists v,locals t=locals s|+ (strlit "d0",v) /\ YZf t dst d v/\
YRs t dst/\ YRs t src/\ Yvu t src n lead.
Proof.
intros C D S D0 D1 Bound Qn Lead Top Rd Rs Apart Access Q L Product High E.
destruct(Ya3 _ _ _ _ E)as(u&Sub&Deg).
destruct(YaVQ s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent&fin&ret&Args&Db&Me&R&Mu&Loc).
assert(Sum:d-n+n=d)by lia.
assert(Re:forall base,YRs s base ->YRs ent base).
{ intros base Arr j J;destruct(Arr j J)as(x&X&Xb);exists x;split;[apply(Y0A s);assumption|exact Xb]. }
destruct(YaV3 ent fin dst src(d-n)n q ret Args Db(Re _ Rd) (Re _ Rs)Q ltac:(lia)Apart R)as(Td&Ts).
assert(TL:Yvu fin src n lead).
{ apply(YaUb ent);[|apply(Y0A s);assumption].
intros k K;apply(YaVL ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros j J;apply Apart;lia|exact R]. }
assert(Lead':Yvu ent src n lead)by(apply(Y0A s);assumption).
assert(Top':Yvu ent dst(d-n+n)top)by(rewrite Sum;apply(Y0A s);assumption).
destruct(YaUf ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q L Product R)as[Zero Rest];rewrite Sum in Zero,Rest.
assert(Zu:YV4 u dst d).
{ intros j k J K;unfold YtG;rewrite Mu;change(YtG fin dst j k=panSem.Word(n2w 0)).
destruct(N.eq_dec j d)as[->|Diff];[apply Zero,K|rewrite Rest by lia;unfold YtG;rewrite Me;apply High;lia]. }
assert(Au:YyF u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YyF in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVO u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[exact(YaVR u t dst d v Mt Zu Know)|]].
assert(Mem:memory t=memory fin)by(rewrite Mt,Mu;reflexivity).
split;[|split];try exact(Y0A fin t src n lead Mem TL).
all:intros j J;first[destruct(Td j J)as(x&X&Xb);exists x;split;[exact(Y0A fin t dst j x Mem X)|exact Xb]|destruct(Ts j J)as(x&X&Xb);exists x;split;[exact(Y0A fin t src j x Mem X)|exact Xb]].
Qed.
End QUc.
Module QUd.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL.
Definition YaVT:=panLang.Load Yg7(indexed_address(strlit "r0")(strlit "d0")32).
Definition YaVU:exp 64:=Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")].
Definition YaVV:exp 64:=Op Add[Var Local(strlit "q");Panop Mul[YaVU;panLang.Const(n2w 32)]].
Definition division_iteration:=Dec(strlit "top")Yg7 YaVT(DecCall(strlit "cf")Yg7(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")]
(Seq(panLang.Store YaVV(Var Local(strlit "cf")))division_tail)).
Fixpoint first_while(p:prog 64):option(prog 64):=match p with While _ _=>Some p|Dec _ _ _ b|DecCall _ _ _ _ b=>first_while b|Seq a b|If _ a b=>match first_while a with Some x=>Some x|None=>first_while b end|_=>None end.
Definition YQH:exp 64:=Cmp NotLess(Var Local(strlit "d0")) (Var Local(strlit "d1")).
Definition YaVW {F} (s t:state 64 F)base:=forall j k,j<13 ->k<4 ->YtG t base j k=YtG s base j k.
Lemma YaVX {F} (s t:state 64 F)base:YaVW s t base ->YRs s base ->YRs t base.
Proof. intros Same Arr j J;destruct(Arr j J)as(x&X&Xb);exists x;split;[apply(YaUb s);[intros;apply Same;assumption|exact X]|exact Xb]. Qed.
Lemma YaVY {F} (s t:state 64 F)base d:YaVW s t base ->YV4 s base d ->YV4 t base d.
Proof. intros Same Z j k J K;rewrite Same by lia;apply Z;assumption. Qed.
Lemma YaVZ {F} (s t:state 64 F)qbase d n cf x:Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->evaluate(panLang.Store YaVV(Var Local(strlit "cf")),s)=(None,t) ->forall base,YAo qbase base ->YaVW s t base.
Proof.
intros Q D Nn Bound V(a&b&c&e& -> &Num)Store base Apart j k J K.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVV=Some(ValWord(qbase+n2w(32*(d-n)))%w)).
{ cbn[YaVV YaVU eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qbase+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qbase+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
unfold YtG;set(addr:=(base+n2w(32*j+8*k))%w).
rewrite(YaSt s t YaVV(Var Local(strlit "cf"))qbase _ a b c e At V Store addr).
assert(Out:YaUM qbase addr(d-n))by(apply Apart;lia).
cbn[limb_writes written_value];assert(O0:addr<>(qbase+n2w(32*(d-n)))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite<-N.add_assoc;repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.
Theorem YaVa {F} (s t:state 64 F)dst src qbase d n lead inverse:code s=Yh ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->FLOOKUP(locals s)(strlit "linv")=Some inverse ->YaUF lead inverse ->n<=d<13 ->Yvu s src n lead ->lead<Yhs ->YRs s dst ->YRs s src ->YAo dst src ->YAo qbase dst ->YAo qbase src ->YyF s dst ->YV4 s dst(d+1) ->evaluate(division_iteration,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ YZf t dst d v/\
YRs t dst/\ YRs t src/\ Yvu t src n lead.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Lb Rd Rs Apart Qd Qs Access High E.
destruct(Rd d(proj2 Bound))as(top&Top&Tb).
destruct(YaUH lead inverse top Inv Tb Lb)as(x&X&Xb&Cancel).
destruct(YdV _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUI s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(YuA _ _ _ _ _ 32 D D0);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as<-.
pose proof(YaUJ st z top x p ls sh cf tv inverse Tn X Tb Xb C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qbase/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Same:forall base,YAo qbase base ->YaVW s mid base).
{ intros base Ab j k J K;rewrite(YaVZ sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold YtG;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaL.Ybl _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YyF mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold YyF in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ YoG mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,YoG;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
destruct(YaVS mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn(YaUb s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead)
(YaUb s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)
(YaVX s mid dst(Same dst Qd)Rd) (YaVX s mid src(Same src Qs)Rs)Apart Ac(proj1(YaS6 top x Tb Xb))Lb Cancel(YaVY s mid dst(d+1) (Same dst Qd)High)End)as(v&Loc&Cert&DA&SA&Lead').
exists v;split;[|exact(conj Cert(conj DA(conj SA Lead')))].
cbn[YcQ set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End QUd.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import Qah QnY Qa2P QGz Qdr Qa2S Qa0L QP6 Qv8 QoP Qqd QcS QcL Qa2U Qgd Qbk QcT.
Definition pre_guard i:exp 64:=Cmp Equal(Var Local(strlit "idx")) (panLang.Const i).
Definition YaVb i name tail:=Seq(If(pre_guard i) (Ykj name)panLang.Skip)tail.
Inductive pre_plan:prog 64 ->Type:=
|Last p:pre_plan p|Arm i name tail:pre_plan tail ->pre_plan(YaVb i name tail).
Definition YN1:=Yi guestFn_run_precompile.
Definition YaVc:pre_plan YN1.
Proof.
unfold YN1;cbn[Yi guestFn_run_precompile body];repeat first[refine(Arm _ _ _ _)|exact(Last _)].
Defined.
Definition YaVd(d:option bool) (left right:option N) :=match d with|Some true=>left|Some false=>right|None=>YzA N.max left right end.
Fixpoint pre_price decide c p(plan:pre_plan p) :=match plan with|Last q=>YdL c q|Arm i name tail rest=>Yji 5(YaVd(decide i) (YdL c(Ykj name))
(Yji 1(pre_price decide c tail rest)))end.
Definition YaVe:= [strlit "blake2_g";strlit "blake2b_f";strlit "st_le64";strlit "pre_blake2f";strlit "pre_identity"].
Definition YaVf:=List.fold_left Yul YaVe YaTW.
Theorem YaVg {F} : @Ydt F(YaW YaVf).
Proof. exact(QbH.YoE Yul(fun m=>@Ydt F(YaW m)) (@YJn F)YaVe YaTW YaTX). Qed.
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
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbR QcT QPk Qa1c.
Local Opaque evaluate Yh.
Import QhI Qa2j Qoe QcB QbH QGJ Qqd QbM.
Definition YaVh:=List.fold_left Yul[strlit "fn_inv";strlit "fp_inv";strlit "ec_to_affine"] (YaPg YaVf).
Definition YaVi:=YaKX YaVh(strlit "ec_mul2").
Definition YaVj:= [strlit "secp256k1_recover";strlit "secp256k1_ecrecover";strlit "pre_ecrecover"].
Definition YaVk:=List.fold_left Yul YaVj YaVi.
Lemma YaVl {F} : @Ydt F(YaW YaVk).
Proof.
apply(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)).
apply YaKY,(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)).
apply YaPh,YaVg.
Qed.
End Qa2k.
