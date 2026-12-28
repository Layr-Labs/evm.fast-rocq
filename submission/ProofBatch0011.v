From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0010 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0005 ProofBatch0004 ProofBatch0001 ProofBatch0006.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.

Module Qhw.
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
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy QaI5.
Import QaK2 Qay Qb3 Qdx QOO QaER.
Local Opaque evaluate Yi.
Import Qio QaH QdG Qb6 Qdn Qu6 Qrp.

Lemma YcAE {F} (s:state 64 F)key shape fn es tail a b : mapped s ->
(forall args p ls sh,extra.OPT_MMAP(eval s)es=Some args ->
lookup_code(code s)fn args=Some(p,(ls,sh)) ->
let entry:=set_locals ls(dec_clock s)in Qdx.YbV entry p a /\
forall ret u,evaluate(p,entry)=(Some(panSem.Return ret),u) ->
Qdx.YbV(set_var key ret(set_locals(locals s)u))tail b) ->
Qdx.YbV s(DecCall key shape fn es tail) (YI(DecCall key shape fn es tail)+(a+b)).
Proof.
intros M step r t k E ok W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|injection W as <-;lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as <-;lia].
destruct(clock s=?0);[injection W as <-;lia|];rewrite ?fix_clock_evaluate in E.
destruct(step _ _ _ _ eq_refl L)as[Pay Cont].
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[out u]eqn:B.
assert(nt:out<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI p entry)as[j J];rewrite J in W.
pose proof(Pay _ _ _ B nt J)as H;destruct out as[out|];try destruct out;cbn beta iota in W;
try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?st]=>destruct(YaQ YI tail st)as[h Z];rewrite Z in W;
destruct(evaluate(tail,st))as[res last]eqn:T;injection E as <- _;
pose proof(Cont _ _ eq_refl res last h T ok Z)end;injection W as <-;lia.
Qed.
Import Qaix.
Definition inverse_body :=Yh guestFn_modinv_bin.
Definition YcUK:=match inverse_body with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition zero_test :=seq_head YcUK.
Definition YbsS :=seq_tail 1 YcUK.
Definition Ybbh :=seq_tail 1(drop_declarations YbsS).
Definition Yd6D:=Yh guestFn_u256_is_zero.
Definition Ye3j :=match YdL(YaZ inverse_table)Yd6D,
YdL(YaZ inverse_table)zero_test,YdBy,
YdL(YaZ inverse_table)Ybbh with
| Some a,Some b,Some c,Some d=>Some(YI inverse_body+(a+(1+(b+declaration_work YbsS(1+(c+d))))))|_,_,_,_=>None end.

Lemma YH2(v0:v 64) : shape_of v0=YgM -> Ycp2 v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro Sh.
destruct vs as[|a vs];[discriminate Sh|];destruct vs as[|b vs];[discriminate Sh|];
destruct vs as[|c vs];[discriminate Sh|];destruct vs as[|d vs];[discriminate Sh|];
destruct vs;[|discriminate Sh].
destruct a as[[a]| | ],b as[[b]| | ],c as[[c]| | ],d as[[d]| | ];try discriminate Sh.
exists a,b,c,d;reflexivity.
Qed.
Lemma Ybcv {F} key sh e p(s:state 64 F)n :
(forall v,eval s e=Some v -> shape_of v=sh -> Qdx.YbV(set_var key v s)p n) ->
Qdx.YbV s(Dec key sh e p) ((1+operand_steps e)+n).
Proof.
intros step r t k E ok W;rewrite Ybn in W;cbn[work_layer]in W;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:S|];
try solve[injection W as <-;cbn[YI];lia].
apply bool_decide_spec in S.
destruct(YaQ YI p(set_var key v s))as[h H].
rewrite <-Ybn in W;change(Ylp(YI(Dec key sh e p)) (source_work YI p(set_var key v s))=Some k)in W;rewrite H in W.
destruct(evaluate(p,set_locals(locals s |+ (key,v))s))as[res u]eqn:R;injection E as <- _.
pose proof(step v eq_refl(eq_sym S)res u h R ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all:injection W as <-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
Fixpoint checked_declarations {F} (s:state 64 F) (p:prog 64) (P:state 64 F->Prop) :=
match p with Dec key sh e tail=>forall v,eval s e=Some v -> shape_of v=sh -> checked_declarations(set_var key v s)tail P
| _=>P s end.
Lemma checked_prefix {F} p(s:state 64 F)n :
checked_declarations s p(fun u=>Qdx.YbV u(drop_declarations p)n) ->
Qdx.YbV s p(declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun h=>h).
cbn[checked_declarations drop_declarations declaration_work];intro H;apply Ybcv;
intros v E Sh;apply(IH p _(H v E Sh)).
Qed.

Lemma Yja9 {F} (s:state 64 F) (P:state 64 F->Prop) : mapped s ->
(forall u a b,mapped u -> YaOS u a b -> P u) -> checked_declarations s YbsS P.
Proof.
intros M use;cbn[YbsS seq_tail YcUK inverse_body Yh guestFn_modinv_bin body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(YH2 v Sv)as(a & b & c & d & ->).
destruct(YH2 w Sw)as(e & f & g & h & ->).
cbn[eval set_var set_locals locals]in Bw;rewrite FLOOKUP_UPDATE in Bw.
change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in Bw.
injection Iv as <-;injection Jv as <-.
apply(use _(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));[exact M|].
repeat split.
- exists(quad a b c d);split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists a,b,c,d;auto].
- exists(quad e f g h);split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists e,f,g,h;auto].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0);unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists e,f,g,h;unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Bw.
Qed.
Lemma YkVL {F} price : Ye3j=Some price ->
forall(s:state 64 F),mapped s ->
Qdx.YbV s inverse_body price.
Proof.
intros Q s M;unfold Ye3j in Q.
destruct(YdL _ Yd6D)as[a|]eqn:Z;[|discriminate Q].
destruct(YdL _ zero_test)as[b|]eqn:T;[|discriminate Q].
destruct YdBy as[c|]eqn:Loop;[|discriminate Q].
destruct(YdL _ Ybbh)as[d|]eqn:D;[|discriminate Q].
injection Q as <-;apply(YcAE s(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YcUK a(1+(b+declaration_work YbsS(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",YgM)],(Yd6D,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split.
- intros r t k;exact(@Ye7 F _ YcpX _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YP _ entry u _ E M).
change(Qdx.YbV st(Seq zero_test YbsS) (1+(b+declaration_work YbsS(1+(c+d))))).
apply Ys3;[intros r t k;exact(@Ye7 F _ YcpX _ _ T st r t k Mu)|].
intros v Test;rewrite(Ybfk zero_test eq_refl st v Test).
apply checked_prefix;apply Yja9;[exact Mu|].
intros mid n m Mm I;change(Qdx.YbV mid(Seq Ybte Ybbh) (1+(c+d))).
apply Ys3;[exact(@YjiI F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Ye7 F _ YcpX _ _ D last r t k(YP _ _ _ _ R Mm)).
Qed.
Example checked_modinv : Ye3j=Some 96947719.
Proof. vm_compute;reflexivity. Qed.

Import QqD.
Definition Ygp6 :=96947719.
Definition YeYI(m:Qdt.Yoa) := m |+ (strlit "modinv_bin",Ygp6).
Lemma YgQv {F} m : @Ydk F(YaZ m) -> @Ydk F(YaZ(YeYI m)).
Proof.
intro Env;assert(Decl:FLOOKUP Yi(strlit "modinv_bin")=Some([(strlit "a",YgM);(strlit "m",YgM)],(inverse_body,YgM)))by(vm_compute;reflexivity).
apply(YmI _ _ _ _ _ _ Env Decl).
intros s r t k M;exact(@YkVL F Ygp6 checked_modinv s M r t k).
Qed.
End Qhw.

Module Qa1C.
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
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy.
Local Opaque evaluate Yi.
Lemma Yeta {F} (s t:state 64 F)a b v :
code s=Yi -> Yn4 s(strlit "a")a -> Yn4 s(strlit "b")b -> b<=a ->
evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) -> number v(a-b).
Proof.
intros C A B Le E;cbn[Yh guestFn_fq_sub body]in E.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args & p & ls & sh & cmp & u & last & Args & L & Run & Tail & End).
pose proof(@Yci6 F s _ _ a b args p ls sh cmp u C A B Args L Run)as ->.
rewrite(proj2(N.ltb_ge _ _)Le)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(n2w 0)) (set_locals(locals s)u)).
change(set_var(strlit "lt") (ValWord(YOY false)) (set_locals(locals s)u))with mid in Tail.
assert(Am:Yn4 mid(strlit "a")a /\ Yn4 mid(strlit "b")b).
{ unfold mid,Yn4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj A B). }
destruct Am as[Am Bm].
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs & sub & l & shape & d & z & fin & V & Look & R & Rest & End').
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YfbY F mid _ _ a b vs sub l shape d z Cmid Am Bm V Look R Le)as Diff.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in *.
assert(G:eval st(Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn[eval];unfold st,mid;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite G in Rest;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Rest;cbn iota in Rest.
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
change(evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body eval]in Rest;unfold st in Rest;cbn[set_var set_locals locals]in Rest;rewrite FLOOKUP_UPDATE in Rest.
change((if size_of_sh_with_ctxt(structs st) (shape_of d)<=?32 then(Some(panSem.Return d),empty_locals st)else(Some Error,st))=(Some(panSem.Return v),fin))in Rest.
destruct(size_of_sh_with_ctxt(structs st) (shape_of d)<=?32)in Rest;[injection Rest as -> _;exact Diff|discriminate Rest].
Qed.
Theorem YiJU {F} (s t:state 64 F)n v :
code s=Yi -> Yn4 s(strlit "a")n -> Yn4 s(strlit "b")n ->
evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
v=packed YaE6.
Proof.
intros C A B E;destruct(Yeta s t n n v C A B(N.le_refl n)E)as(a & b & c & d & -> & Eq).
rewrite N.sub_diag in Eq;change(packed[a;b;c;d]=packed YaE6);rewrite(Yd6F _ _ _ _ Eq);reflexivity.
Qed.
End Qa1C.

Module Qvj.
Import Base Classical.
Import words.
Import lemmas.

Import panLang.
Import panSem.
Import QeT QarD Qaiy Qa7 Qg1.
Open Scope N_scope.

Fixpoint limb_writes(offset:N) (ws:list(word 64)) : YavD :=
match ws with[]=>[] | w::tl=>(offset,w)::limb_writes(offset+8)tl end.

Lemma YjsZ ws(base:word 64)offset dom mem next :
mem_stores(base+n2w offset)%w(List.map panSem.Word ws)dom mem=Some next ->
forall addr,next addr=written_value base(limb_writes offset ws)addr(mem addr).
Proof.
revert offset mem;induction ws as[|w ws IH];intros offset mem E addr.
- injection E as <-;reflexivity.
- cbn[List.map mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate].
replace((base+n2w offset)+byte.bytes_in_word)%w with(base+n2w(offset+8))%w in E
by(change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite(IH _ _ E),combin.APPLY_UPDATE_THM;cbn[limb_writes written_value];destruct(decide _),(decide _);congruence.
Qed.

Theorem Ycb2 {F} (s t:state 64 F)e v base offset a b c d :
eval s e=Some(ValWord(base+n2w offset)%w) -> eval s v=Some(quad a b c d) ->
evaluate(Store e v,s)=(None,t) -> forall addr,
memory t addr=written_value base(limb_writes offset[a;b;c;d])addr(memory s addr).
Proof.
intros A V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,V in Run.
change(flatten(quad a b c d))with(List.map panSem.Word[a;b;c;d])in Run.
cbn[ValWord]in Run;destruct(mem_stores _ _ _ _)as[m|]eqn:E;[injection Run as <-|discriminate].
exact(YjsZ _ _ _ _ _ _ E).
Qed.

Lemma YfFe {F} (s t:state 64 F)e v base index a b c d :
index<13 -> eval s e=Some(ValWord(base+n2w(32*index))%w) -> eval s v=Some(quad a b c d) ->
evaluate(Store e v,s)=(None,t) -> forall i,i<dimword 64 ->
memory t(base+n2w i)%w=offset_value(limb_writes(32*index) [a;b;c;d])i(memory s(base+n2w i)%w).
Proof.
intros I A V E i Bound;rewrite(Ycb2 _ _ _ _ _ _ _ _ _ _ A V E),YSp;[reflexivity|exact Bound|].
cbn[limb_writes];repeat constructor;cbn[fst];change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition YsR {F} (s:state 64 F)base slot limb :=
memory s(base+n2w(32*slot+8*limb))%w.

Corollary YloZ {F} (s t:state 64 F)e v base slot :
slot<13 -> eval s e=Some(ValWord(base+n2w(32*slot))%w) ->
eval s v=Some(quad(n2w 0) (n2w 0) (n2w 0) (n2w 0)) ->
evaluate(Store e v,s)=(None,t) ->
forall j k,j<13 -> k<4 -> YsR t base j k=
if j=?slot then panSem.Word(n2w 0)else YsR s base j k.
Proof.
intros B A V E j k J K;unfold YsR;rewrite(YfFe _ _ _ _ _ _ _ _ _ _ B A V E)by(change(dimword 64)with 18446744073709551616;lia).
cbn[limb_writes offset_value];destruct(N.eqb_spec j slot);repeat match goal with |- context[?a =? ?b]=>destruct(N.eqb_spec a b)end;reflexivity || lia.
Qed.
End Qvj.

Module QfI.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qag Qcv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint arithmetic_body(allow:mlstring->bool) (p:prog 64) :=
match p with
| panLang.Primitive _ _ _=>true
| panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
| Seq p q | If _ p q=>arithmetic_body allow p && arithmetic_body allow q
| Dec _ _ _ p|While _ p=>arithmetic_body allow p
| DecCall _ _ f _ p=>allow f && arithmetic_body allow p
| _=>Ylk no_reads p end.
Lemma YRz {F} allow(env:@read_env F allow)p :
arithmetic_body allow p=true -> @Y1L F p.
Proof.
induction p;try solve[apply(Yf6 _ YgZ)].
all:cbn[arithmetic_body];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp A(set_locals _ st)_ _ C B).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:B;pose proof(IHp1 P _ _ _ C B)as D;destruct o;[injection E as <- <-;exact D|].
rewrite(IHp2 Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 P _ _ _ C E)|exact(IHp2 Q _ _ _ C E)].
- exact(Yho4 _ _(IHp A)_ _ _ C E).
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate A.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;reflexivity].
all:rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
all:destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as D.
all:destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact D].
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ P _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool;[|injection E as <- <-;exact D];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
exact(eq_trans(IHp Q(set_var m v(set_locals(locals st)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)D).
Qed.
Fixpoint arithmetic_function(depth:nat)name :=
match depth with O=>false|S k=> match FLOOKUP Yi name with
|Some(_,(p,_))=>arithmetic_body(arithmetic_function k)p|None=>false end end.
Theorem YsA {F} k : @read_env F(arithmetic_function k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[arithmetic_function]in Safe.
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exact(YRz _ IH _ Safe).
Qed.
Lemma YbG7 {F} : @Y8A F(strlit "fq_mul") /\ @Y8A F(strlit "fq_sub").
Proof. split;apply(YsA 2);vm_compute;reflexivity. Qed.
End QfI.

Module QwK.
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
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.
Import Qak QG9 Qay QaH Qik.
Import Classical.
Local Opaque Yi.
Lemma Ya5V {F} f arg pc ls sh rest(s t:state 64 F)value :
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
Definition YcZx key := FEMPTY |+ (strlit key,ValWord(n2w 1:word 64)).
Lemma Yb11 :
lookup_code Yi(strlit "charge_gas") [ValWord(n2w 1)]=
Some(Yh guestFn_charge_gas,(YcZx "amount",One)) /\
lookup_code Yi(strlit "pc_add") [ValWord(n2w 1)]=
Some(Yh guestFn_pc_add,(YcZx "n",One)).
Proof.
split;unfold lookup_code.
- assert(H:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite H. match goal with |- context[bool_decide ?P] => assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
- assert(H:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
rewrite H. match goal with |- context[bool_decide ?P] => assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
Qed.

Lemma Ycvx {F} (s t:state 64 F)ev value(offset:N) :
offset<dimword 64 -> offset<>0 ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t(ev+n2w offset)%w=memory s(ev+n2w offset)%w /\ globals t=globals s.
Proof.
intros small nonzero Ev E;unfold Yh in E;cbn[guestFn_pc_add body]in E.
destruct(YcM _ _ _ _ _ _ E)as(u & write & ret).
destruct(Yuk _ _ _ _ write)as[v V].
destruct(YDM _ _ _ _ V)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ydy s _ ev 0 Ev)V write)as(_ & _ & other).
destruct(Ybi _ _ _ _ write)as[_ G].
rewrite evaluate_eqn in ret;cbn[evaluate_body eval]in ret;destruct(_<=?_)in ret;[injection ret as _ <-|discriminate ret].
split;[|exact G]. apply other;intro Eq.
pose proof(proj1(Qa7.Ydg ev offset 0 small ltac:(vm_compute;reflexivity))Eq)as bad;exact(nonzero bad).
Qed.

Lemma YgCW {F} (s t:state 64 F)ev value :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w /\ globals t=globals s.
Proof.
apply(Ycvx s t ev value 64);vm_compute;discriminate || reflexivity.
Qed.

Theorem Yjl1 {F} (s t:state 64 F)ev before value k :
code s=Yi -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord before) ->
evaluate(Yh guestFn_op_jumpdest,s)=(Some(panSem.Return value),t) ->
source_work YI(Yh guestFn_op_jumpdest)s=Some k ->
exists after,memory t(ev+n2w 64)%w=panSem.Word after /\
w2n after+1=w2n before /\ k<=54*(w2n before-w2n after).
Proof.
intros C Ev bal E W. pose proof(YZv YI 1 _ _ YdCc s k C W)as work.
unfold Yh in E;cbn[guestFn_op_jumpdest body]in E.
destruct(Ya5V _ _ _ _ _ _ _ _ _ C(proj1 Yb11)E)
as(rv & u & debit & tail).
set(entry:=set_locals(YcZx "amount") (dec_clock s))in *.
assert(arg:Ya entry(strlit "amount") (n2w 1))by
(unfold Ya,entry,YcZx;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(balance:eval entry(Ya7(strlit "ev")64)=Some(ValWord before))by exact bal.
destruct(Y45 entry u ev before(n2w 1)rv Ev arg balance debit)as(after & stored & used).
assert(G:globals u=globals entry).
{ eapply(globals_check_sound(fun _=>false));[intros f H;discriminate H| |exact C|exact debit].
reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ debit)C)as Cu.
destruct(Ya5V _ _ _ _ _ _(set_locals(locals s)u)_ _ Cu(proj2 Yb11)tail)
as(rv2 & z & advance & done).
assert(EvU:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_ =>
destruct(YgCW start z ev rv2 EvU advance)as[keep _]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _ <-|discriminate done].
exists after;split;[etransitivity;[exact keep|exact stored]|].
change(w2n after+1=w2n before)in used;lia.
Qed.
End QwK.

Module Qrd.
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
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.
Import Qak QG9 Qay QaH Qik.
Import Classical.
Local Opaque Yi.
Import Qbp QwK.
Definition YgeH : prog 64 := Seq(panLang.Call(Some(None,None)) (strlit "op_jumpdest") [])
(panLang.Return(Const(n2w 0))).
Lemma YeC7 : YfR(n2w 91)dispatcher=Some(159,Some YgeH).
Proof. vm_compute;reflexivity. Qed.
Lemma YeC6 :
lookup_code Yi(strlit "op_jumpdest") (@nil(panSem.v 64))=
Some(Yh guestFn_op_jumpdest,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yi(strlit "op_jumpdest")=Some([],(Yh guestFn_op_jumpdest,One)))
by(vm_compute;reflexivity). rewrite H.
match goal with |- context[bool_decide ?P] => assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Lemma Yakn {F} f p(s t:state 64 F)rv :
code s=Yi -> lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
evaluate(Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return rv),t) ->
exists inner u,evaluate(p,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return inner),u) /\ memory t=memory u /\ globals t=globals u.
Proof.
intros C L run. rewrite(evaluate_eqn(Seq _ _))in run;cbn[evaluate_body]in run;rewrite fix_clock_evaluate in run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in run;cbn[evaluate_body extra.OPT_MMAP]in run.
rewrite C,L in run;destruct(clock s=?0);[discriminate run|];rewrite fix_clock_evaluate in run.
destruct(evaluate(p,_))as[[r|]u]eqn:body;try discriminate run.
destruct r;try discriminate run. destruct(negb _)in run;[discriminate run|].
rewrite evaluate_eqn in run;cbn[evaluate_body eval]in run;destruct(_<=?_)in run;[injection run as _ <-|discriminate run].
repeat eexists.
Qed.

Theorem Yixe {F} (s t:state 64 F)ev before rv k :
code s=Yi -> Ya s(strlit "op") (n2w 91) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work YI dispatcher s=Some k ->
exists after,memory t(ev+n2w 64)%w=panSem.Word after /\
w2n after+1=w2n before /\ k<=217*(w2n before-w2n after).
Proof.
intros C op Ev gas run W.
pose proof(YfQR _ _ _ s k jumpdest_dispatch_price C op W)as cap.
destruct(YkK _ _ _ YeC7 s op)as[_[path _]].
rewrite path in run. unfold YgeH in run.
destruct(Yakn _ _ _ _ _ C YeC6 run)as(ret & u & body & memory_eq & _).
set(entry:=set_locals FEMPTY(dec_clock s))in *.
destruct(YaQ YI(Yh guestFn_op_jumpdest)entry)as[j J].
destruct(Yjl1 entry u ev before _ j C Ev gas body J)as[after[balance[spent _]]].
exists after;rewrite memory_eq;split;[exact balance|lia].
Qed.

Definition Ylk8 : prog 64 := Seq(panLang.Call(Some(None,None)) (strlit "op_stop") [])
(panLang.Return(Const(n2w 0))).
Example stop_route : YfR(n2w 0)dispatcher=Some(15,Some Ylk8).
Proof. vm_compute;reflexivity. Qed.
Lemma Yha9 :
lookup_code Yi(strlit "op_stop") (@nil(panSem.v 64))=
Some(Yh guestFn_op_stop,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert(H:FLOOKUP Yi(strlit "op_stop")=Some([],(Yh guestFn_op_stop,One)))
by(vm_compute;reflexivity). rewrite H.
match goal with |- context[bool_decide ?P] => assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.

Theorem YfRd {F} (s t:state 64 F)ev rv k :
code s=Yi -> Ya s(strlit "op") (n2w 0) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work YI dispatcher s=Some k ->
globals t=globals s /\ memory t(ev+n2w 104)%w=panSem.Word(n2w 0) /\ k<=43.
Proof.
intros C op Ev run W.
pose proof(YfQR _ _ _ s k stop_dispatch_price C op W)as cap.
destruct(YkK _ _ _ stop_route s op)as[_[path _]].
rewrite path in run. destruct(Yakn _ _ _ _ _ C Yha9 run)as(ret & u & body & mem & globals_eq).
set(entry:=set_locals FEMPTY(dec_clock s))in *.
unfold Yh in body;cbn[guestFn_op_stop panLang.body]in body.
destruct(YcM _ _ _ _ _ _ body)as(mid & flag & tail).
destruct(YbE entry mid _(Const(n2w 0))_(n2w 0) (Ydy entry _ ev 104 Ev)
(eq_refl(Some(ValWord(n2w 0:word 64))))flag)as(_ & zero & _).
destruct(Ybi _ _ _ _ flag)as[_ G].
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ flag)C)as Cmid.
destruct(Ya5V _ _ _ _ _ _ mid _ _ Cmid(proj2 Yb11)tail)
as(rv2 & z & advance & done).
assert(EvU:FLOOKUP(globals mid) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_ =>
destruct(Ycvx start z ev rv2 104 ltac:(vm_compute;reflexivity)ltac:(discriminate)EvU advance)as[keep same]end.
rewrite evaluate_eqn in done;cbn[evaluate_body eval]in done;destruct(_<=?_)in done;[injection done as _ <-|discriminate done].
rewrite globals_eq,mem. split;[etransitivity;[exact same|exact G]|].
split;[etransitivity;[exact keep|exact zero]|exact cap].
Qed.
End Qrd.

Module QgZ.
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
Import QXz QT Qb6 Qoy Q2H QZn QfX Qb3 Qb1l.


Import Qak QwK Qrd Qdn.
Definition YkV f : prog 64 := Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const(n2w 0))).
Definition YcZn(p:prog 64) : option { f | p=YkV f } :=
match p as q return option {f | q=YkV f} with
| Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const w)) =>
match decide(w=n2w 0)with left H=>Some(exist _ f(f_equal(fun v=>Seq(panLang.Call(Some(None,None))f[]) (panLang.Return(Const v)))H))
|right _=>None end
| _=>None end.
Definition Yafq f(w:word 64)tail :=
Seq(panLang.Call(Some(None,None))f[Const w])tail.
Definition Ya4k(p:prog 64) : option { wt : word 64 * prog 64 |
p=Yafq(strlit "charge_gas") (fst wt) (snd wt) } :=
match p as q return option {wt | q=Yafq(strlit "charge_gas") (fst wt) (snd wt)} with
| Seq(panLang.Call(Some(None,None))f[Const w])tail =>
match decide(f=strlit "charge_gas")with left H=>Some(exist _(w,tail) (f_equal(fun name=>Yafq name w tail)H))
|right _=>None end
| _=>None end.




Lemma Yagr(w:word 64) :
lookup_code Yi(strlit "charge_gas") [ValWord w]=Some(Yh guestFn_charge_gas,(FEMPTY |+ (strlit "amount",ValWord w),One)).
Proof.
unfold lookup_code. assert(L:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite L;match goal with |- context[bool_decide ?P] => assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End QgZ.

Module QboA.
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

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import Qag QmJ QaMD QJw Qdr QgZ.
Definition YG4 name : exp 64:=Var Local(strlit name).
Definition Yb4a(rest:prog 64) := DecCall(strlit "need")One(strlit "add_sat")
[Op Add[YG4 "access_cost";YG4 "transfer_cost"];RField 0(YG4 "x")]
(Seq(Call(Some(None,None)) (strlit "charge_gas") [YG4 "need"])rest).
Definition YavB rest := Dec(strlit "transfer_cost")One(panLang.Const(n2w 0))
(Seq(If(Cmp Equal(YG4 "vz") (panLang.Const(n2w 0)))
(Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip) (Yb4a rest)).
Fixpoint find_fee_region(p:prog 64) : prog 64 :=
match p with Dec key _ _ q=>if bool_decide(key=strlit "transfer_cost")then p else find_fee_region q
| DecCall _ _ _ _ q | Seq _ q=>find_fee_region q|_=>panLang.Skip end.









Definition Yhjq(vz:word 64) : N:=if bool_decide(vz=n2w 0)then 11300 else 0.
End QboA.

Module QcBo.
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

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import Qag QmJ QaMD QJw Qdr QgZ.
Import QboA Q75.
Import QPo QAi Qrp.
Import QED QbMz.
Definition YfZ8 :=match Yh guestFn_fq12_reduce with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Ydwb:=17044791524107625692989.
Definition YfZ4:=6125082604576892342248509213403280048126.
Definition Yeur:=2+(1+((4+(4+Ydwb)*11)+2)).
Example checked_fq_loops :
(YdL(YaZ YXI)YfZ8,
YcOW(YaZ YXI) (Yh guestFn_fq_poly_deg))=
(Some Ydwb,Some YfZ4).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdL YXI.
Theorem YiPy {F} : @Ycm F YI(Yh guestFn_fq12_reduce)Yeur.
Proof.
unfold Yeur.
lazymatch goal with |- @Ycm _ _ ?p _=>let full:=eval cbv[Yh guestFn_fq12_reduce body]in p in
lazymatch full with Dec ?key ?sh(panLang.Const ?w) (Seq(While _(Seq _ ?rest)) ?tail)=>
exact(@YeF2 F key sh w rest tail Ydwb 2 eq_refl
(@Ye7 F _ YaVR YfZ8 Ydwb(f_equal fst checked_fq_loops))
(@Ye7 F _ YaVR tail 2 eq_refl))end end.
Qed.
Definition Ydv9 := YXI |+ (strlit "fq12_reduce",Yeur) |+ (strlit "fq_poly_deg",YfZ4).
Lemma Yeuo {F} : @Ydk F(YaZ Ydv9).
Proof.
assert(R:FLOOKUP Yi(strlit "fq12_reduce")=Some([(strlit "t",One)],(Yh guestFn_fq12_reduce,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
pose proof(@YmI F _ _ _ _ _ _ YaVR R YiPy)as seed.
exact(@YmI F _ _ _ _ _ _ seed D(@YfRS F _ YaVR _ _(f_equal snd checked_fq_loops))).
Qed.
End QcBo.

Module QaYr.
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

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import QbN QaC Qg1 Qa7 QaMD.
Import QRB Qd3 Qiz QcBo QPo QqD Qib.
Lemma Yes7 {F} g b base key scale price :
(forall(s t:state 64 F),mapped s -> evaluate(b,s)=(None,t) ->
exists w,eval s(indexed_address base key scale)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd) ->
no_continue_check b=true -> nested_stride base b=Some 0 -> nested_stride key b=Some 1 ->
0<scale<=32 -> @Ycm F YI b price -> let d:=YI(While g b)in
@Ycm F YI(While g b) (d+(d+price)*Yj2 scale).
Proof.
intros inside control keep inc small paid d s r t k M E ok W.
set(rank:=fun st:state 64 F=>1+YZx base key scale 1 st).
eapply N.le_trans with(m:=d+(d+price)*rank s).
- eapply(YnI YI g b(fun st n=>mapped st /\ n=rank st)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[Map ->]_ _ _ Run nt;split;[intros h;exact(paid(dec_clock st)res u h Map Run nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
+ exfalso;exact(YFQ b control _ _ Run).
+ destruct(inside(dec_clock st)u Map Run)as(w & A & Loc).
destruct(YajT _ _ _ _ _ A)as(p & i & P & I & Eq);injection Eq as ->.
pose proof(YhS _ _ _ keep(dec_clock st)p P)as Base.
pose proof(YhS _ _ _ inc(dec_clock st)i I)as Next.
rewrite Run,(proj1 WORD_ADD_0)in Base;rewrite Run in Next.
exists(rank u);split;[|split;[exact(YP _ _ _ _ Run Map)|reflexivity]].
unfold rank,YZx;rewrite(Yud _ _ _ _ _ scale Base Next),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;rewrite N.mul_1_l;apply N.add_lt_mono_l,Y9M;assumption.
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,YZx,Yj2;apply N.add_le_mono_l.
destruct(eval s _)as[[[w]| | ]|];try apply N.le_0_l.
unfold Ywx;rewrite N.mul_1_l;apply N.Div0.div_le_mono;lia.
Qed.
Definition YIU :=match Yh guestFn_fq_poly_submul with Dec _ _ _(Seq(While g p)_)=>(g,p)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition Ybpk :=indexed_address(strlit "b") (strlit "i")32.
Lemma Ylqg {F} (s t:state 64 F) : mapped s -> evaluate(snd YIU,s)=(None,t) ->
exists w,eval s Ybpk=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdH _ _ _ _ _ _ E)as(v & u & Read & _).
change(eval s(panLang.Load(Comb[One;One;One;One])Ybpk)=Some v)in Read.
cbn[eval]in Read;destruct(eval s Ybpk)as[[[w]| | ]|]eqn:A;try discriminate Read.
exists w;split;[reflexivity|].
unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec(pred_set.IN w(memaddrs s)))as[Loc|]in Read;[|destruct(is_wf_shape _ _)in Read;discriminate Read].
rewrite(proj2 M)in Loc;destruct(YBS _ Loc);lia.
Qed.
Definition YbQ8 c(g:exp 64)p:=option_map(fun cost=>(YI(While g p)+cost)*Yj2 32) (YdL c p).
Definition Yhd5 c:=normal_quote_using(YbQ8 c)c(Yh guestFn_fq_poly_submul).
Lemma Ylqj {F} c n : @Ydk F c -> Yhd5 c=Some n -> @Ycm F YI(Yh guestFn_fq_poly_submul)n.
Proof.
intro env;apply YAk;[exact env|];cbn[Yh guestFn_fq_poly_submul body loop_obligations];repeat split.
intros j Q;change(YbQ8 c(fst YIU) (snd YIU)=Some j)in Q;unfold YbQ8 in Q.
destruct(YdL c(snd YIU))as[b|]eqn:B;[|discriminate Q];injection Q as <-.
exact(Yes7(fst YIU) (snd YIU) (strlit "b") (strlit "i")32 b Ylqg eq_refl eq_refl eq_refl ltac:(lia) (@Ye7 F _ env _ _ B)).
Qed.
Definition Yhd6:=3291293366691.
Example checked_submul : Yhd5(YaZ Ydv9)=Some Yhd6.
Proof. vm_compute;reflexivity. Qed.
Definition Yeuq:=Ydv9 |+ (strlit "fq_poly_submul",Yhd6).
Theorem YiPx {F} : @Ydk F(YaZ Yeuq).
Proof.
assert(D:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
exact(@YmI F _ _ _ _ _ _ Yeuo D(@Ylqj F _ _ Yeuo checked_submul)).
Qed.
End QaYr.

Module QaGN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Definition YaR6 : exp 64 :=Op Add[Var Local(strlit "a");Panop Mul[Op Add[Var Local(strlit "s");Var Local(strlit "i")];panLang.Const(n2w 32)]].
Definition YfbW : prog 64:=panLang.Call(Some(Some(Local,strlit "ai"),None)) (strlit "fq_sub") [Var Local(strlit "ai");Var Local(strlit "p")].
Definition YdbI : prog 64:=Assign Local(strlit "i") (Op Add[Var Local(strlit "i");panLang.Const(n2w 1)]).
Definition Yd0x:=Seq YfbW(Seq(panLang.Store YaR6(Var Local(strlit "ai")))YdbI).


Lemma YcaS {F} (s:state 64 F)base shift i :
Ya s(strlit "a")base -> Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
eval s YaR6=Some(ValWord(base+n2w(32*(shift+i)))%w).
Proof.
intros A S I;cbn[YaR6 eval extra.OPT_MMAP];rewrite A,S,I.
change(Some(ValWord(base+(((n2w shift+(n2w i+n2w 0))*n2w 32)+n2w 0))%w)=Some(ValWord(base+n2w(32*(shift+i)))%w)).
rewrite !(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem Ylqe {F} (s t:state 64 F)n base shift i :
code s=Yi -> Yn4 s(strlit "ai")n -> Yn4 s(strlit "p")n ->
Ya s(strlit "a")base -> Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
shift+i<13 -> evaluate(Yd0x,s)=(None,t) ->
forall j k,j<13 -> k<4 -> YsR t base j k=
if j=?shift+i then panSem.Word(n2w 0)else YsR s base j k.
Proof.
intros C(av & A & An) (pv & P & Pn)Base Sh Id Bound E.
destruct(Ya3 _ _ _ _ E)as(mid & Sub & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & Store & Inc).
destruct(Yauf _ _ _ _ _ Sub)as(args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_sub,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:ret=packed YaE6)by
(apply(YiJU entry done_ n ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact R])end.
subst ret.
assert(V:eval mid(Var Local(strlit "ai"))=Some(packed YaE6))by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaR6=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YcaS;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YRz F(arithmetic_function 2) (YsA 2)YfbW ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@Yf6 F _ YgZ YdbI eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
intros j k J K;pose proof(YloZ mid z _ _ base(shift+i)Bound At V Store j k J K)as H.
unfold YsR in *;rewrite End,<-Frame;exact H.
Qed.
End QaGN.

Module QdhO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Lemma Yjde {F} (s:state 64 F)n :
code s=Yi -> Yn4 s(strlit "a")n -> Yn4 s(strlit "m")YgS ->
checks s YbsS(fun _=>False) (Yb1K n).
Proof.
intros C(av & A & An) (mv & M & Mn).
do 4(apply YauU;intros ? ?).
match goal with H:eval s _=Some ?v |- _=>change(FLOOKUP(locals s)(strlit "a")=Some v)in H;rewrite A in H;injection H as <- end.
match goal with H:eval(set_var _ _ s)_=Some ?v |- _=>cbn[eval set_var locals set_locals]in H;rewrite FLOOKUP_UPDATE in H;change(FLOOKUP(locals s)(strlit "m")=Some v)in H;rewrite M in H;injection H as <- end.
repeat match goal with H:eval _ _=Some _ |- _=>injection H as <- end.
eapply YcLf;[apply YjiH;[exact C|]|intros u Bad;contradiction].
destruct(Yjbi n)as[I J].
unfold YaWk,Yby7;split;[exists n,1|split;[exists YgS,0|]].
all:try split;try exact I;try exact J;try match goal with |- Yn4 _ x1_key 1 /\ _=>split end;try match goal with |- Yn4 _ x2_key 0 /\ _=>split end.
all:try exact I;try exact J.
all:unfold Yn4;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;exact M|].
all:try exact An;try exact Mn.
all:do 4 eexists;split;reflexivity.
Qed.

Theorem YjJb {F} (s t:state 64 F)n ret :
code s=Yi -> Yn4 s(strlit "a")n -> Yn4 s(strlit "m")YgS ->
0<n -> evaluate(inverse_body,s)=(Some(panSem.Return ret),t) -> Yb1K n ret.
Proof.
intros C(av & A & An)M Pos Run.
destruct An as(i & j & k & l & -> & V).
destruct(YOC s t(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YcUK _(or_intror(ex_intro _ ret eq_refl))Run)
as(args & p & ls & sh & flag & u & last & Args & Look & Test & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",YgM)],(Yd6D,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
assert(NZ:YiK i j k l<>YIc).
{ intro E;injection E as I J K L;subst;change(0<0)in Pos;lia. }
assert(Flag:flag=ValWord(n2w 0)).
{ eapply Yb4w;[|exact NZ|exact Test];cbn[set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
subst flag.
set(st:=set_var(strlit "az") (ValWord(n2w 0)) (set_locals(locals s)u))in *.
assert(Ct:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)C).
assert(Ready:checks st YbsS(fun _=>False) (Yb1K n)).
{ apply Yjde;[exact Ct|exists(quad i j k l);split;[|exists i,j,k,l;auto]|destruct M as(v & L & Nm);exists v;split;[|exact Nm]].
all:unfold st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(Ready(Some(panSem.Return ret))last).
assert(G:eval st(Cmp Equal(Var Local(strlit "az")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn[eval st set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exact(guard_return _ _ _ _ _ _ _ G Tail).
Qed.
End QdhO.

Module Qcpj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Definition YjJr:=panLang.RStruct(List.map literal[4332616871279656263;10917124144477883021;13281191951274694749;3486998266802970665]).
Definition Ygqd:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Lemma Ygqb:number Ygqd YgS.
Proof. do 4 eexists;split;reflexivity. Qed.
Lemma YgBk {F} fn pred : @pair_contract F fn pred -> forall(s t:state 64 F)x y a b p ls sh v,
code s=Yi -> number x a -> number y b ->
lookup_code(code s)fn[x;y]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) -> pred a b v.
Proof.
intros Contract s t x y a b p ls sh v C X Y L E.
set(call:=set_var(strlit "b")y(set_var(strlit "a")x s)).
assert(A:FLOOKUP(locals call)(strlit "a")=Some x /\ FLOOKUP(locals call)(strlit "b")=Some y)
by(unfold call;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct A as[A B];apply(Contract call(strlit "a") (strlit "b")a b[x;y]p ls sh v t C).
- exists x;auto.
- exists y;auto.
- cbn[extra.OPT_MMAP eval];rewrite A,B;reflexivity.
- exact L.
- exact E.
Qed.
Definition YdQG:=[reg "r";YjJr].
Definition YeYi:=panLang.Call None(strlit "u256_sub")YdQG:prog 64.
Definition YdQH:=Cmp Equal(reg "lt") (literal 0).
Definition reduction_tail:=Seq(If YdQH YeYi panLang.Skip) (panLang.Return(reg "r")).
Definition YeYj:=DecCall(strlit "lt")One(strlit "u256_lt")YdQG reduction_tail.
Lemma YkA8:YeNW=Dec(strlit "r")YgM Yc6a YeYj.
Proof. reflexivity. Qed.
Lemma reduce_args {F} (s:state 64 F)x:eval s(reg "r")=Some x ->
extra.OPT_MMAP(eval s)YdQG=Some[x;Ygqd].
Proof. intros V;cbn[YdQG extra.OPT_MMAP];rewrite V;reflexivity. Qed.
Lemma YkA9 {F} (s t:state 64 F)x n r:
code s=Yi -> eval s(reg "r")=Some x -> number x n -> YgS<=n ->
evaluate(YeYi,s)=(r,t) ->
r<>None /\ forall v,r=Some(panSem.Return v) -> number v(n-YgS).
Proof.
intros C V X Le E;unfold YeYi in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(reduce_args _ _ V)in E.
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock s=?0);[injection E as <- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[res|]u]eqn:Run;try destruct res;try solve[injection E as <- _;split;discriminate].
destruct(negb _)in E;[injection E as <- _;split;discriminate|];injection E as <- _;split;[discriminate|intros v' [= <-]].
exact(YgBk _ _ YfbY s u _ _ n YgS _ _ _ _ C X Ygqb L Run Le).
Qed.
Lemma YkA7 {F} (s:state 64 F)raw n :
code s=Yi -> eval s(reg "r")=Some raw -> number raw n ->
eval s YdQH=Some(ValWord(if n<?YgS then n2w 0 else n2w 1)) ->
checks s reduction_tail(fun _=>False) (fun v=>number v(YaTJ n)).
Proof.
intros C R X G;apply Yaqu,YaMW;unfold YaTJ;destruct(N.ltb_spec n YgS)as[Small|Large].
- intros w Z NZ;rewrite G in Z;injection Z as <-;contradiction.
- intros w Z NZ r t E;destruct(YkA9 s t raw n r C R X Large E)as[No Post];destruct r as[res|];[destruct res;try exact Logic.I;apply Post;reflexivity|contradiction].
- intros _;apply YaMY,YaMX;intros v E;rewrite R in E;injection E as <-;exact X.
- intros Z;rewrite G in Z;discriminate.
Qed.
Theorem Ygw0 {F} (s t:state 64 F)raw n v :
code s=Yi -> eval s Yc6a=Some raw -> number raw n ->
evaluate(YeNW,s)=(Some(panSem.Return v),t) -> number v(YaTJ n).
Proof.
intros C Packed Raw E;rewrite YkA8 in E.
assert(H:checks s(Dec(strlit "r")YgM Yc6a YeYj) (fun _=>False) (fun v=>number v(YaTJ n))).
{ apply YauU;intros x V;rewrite Packed in V;injection V as <-.
set(entry:=set_var(strlit "r")raw s).
assert(R:eval entry(reg "r")=Some raw)by(cbn[reg eval];unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|].
all:unfold YeYj in Run;match type of Run with evaluate(_,_)=(?rr,_)=>destruct(YOC _ _ _ _ _ _ _ rr ltac:(first[left;reflexivity|right;eexists;reflexivity])Run)
as(vs & p & ls & sh & ret & z & last & Args & Lookup & Body & Tail & End)end;
rewrite(reduce_args _ _ R)in Args;injection Args as <-;
pose proof(YgBk _ _ Yci6 entry z _ _ n YgS _ _ _ _ C Raw Ygqb Lookup Body)as ->;
set(mid:=set_var(strlit "lt") (ValWord(YOY(n<?YgS))) (set_locals(locals entry)z))in *;
assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C);
assert(Rm:eval mid(reg "r")=Some raw)by(unfold mid,entry;cbn[reg eval locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity);
assert(LT:eval mid YdQH=Some(ValWord(if n<?YgS then n2w 0 else n2w 1)))by
(unfold mid;cbn[YdQH reg literal eval locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(n<?YgS);reflexivity);
exact(YkA7 mid raw n CM Rm Raw LT _ _ Tail). }
exact(H _ _ E).
Qed.
Import Qb7S.
Lemma YdT4 {F} ops(s t:state 64 F) : Ybyj s t ops -> code t=code s.
Proof.
intros Run;pose proof(Run panLang.Skip)as E;rewrite(evaluate_eqn panLang.Skip)in E;
exact(evaluate_code_invariant _ _ _ _ E).
Qed.
Theorem Yhv5 {F} (s t:state 64 F)a b v :
code s=Yi -> Ybq7 s a b 0 -> List.length a=8%nat -> List.length b=8%nat ->
YuF a<YgS -> YuF b<YgS ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) -> number v(YaCw a b).
Proof.
intros C Entry A B Ra Rb E;pose proof(Ygmq 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaCw;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u & Eu & Fu & Rl).
pose proof(Yhme 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z & (_ & _ & _ & Carry & _) & Out & Rh).
assert(Code:code z=Yi)by(rewrite(YdT4 _ u z Rh),(YdT4 _ s u Rl);exact C).
assert(Calc:YaT6 a b=(ds,last))by(unfold YaT6;rewrite L;exact U).
destruct(Yh7U a b ds last A B Ra Rb Calc)as(Len & Small & _).
destruct(Ygyt z ds last Len Small Out Carry)as(raw & V & Num).
rewrite Yf45 in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(Ygw0 z t raw _ v Code V Num E).
Qed.
End Qcpj.

Module QaHf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qcpj Qb7S QaVN QazW.
Definition Yagq(ws:list(word 64)):=List.flat_map(fun w=>[YCe(w2n w);YXK(w2n w)])ws.
Lemma YcWb ws:List.Forall(fun n=>n<base32) (Yagq ws).
Proof.
induction ws as[|w ws IH];[constructor|];cbn[Yagq List.flat_map List.app];constructor;[apply Ya56|constructor;[apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt w)]|exact IH]].
Qed.
Lemma Yb2B ws:YuF(Yagq ws)=limbs_value ws.
Proof.
induction ws as[|w ws IH];[reflexivity|];change(YCe(w2n w)+base32*(YXK(w2n w)+base32*YuF(Yagq ws))=w2n w+18446744073709551616*limbs_value ws).
rewrite IH;pose proof(Ycbn(w2n w));unfold base32 in *;lia.
Qed.
Lemma YdYu ds:List.Forall(fun n=>n<base32)ds -> split_digits(List.length ds) (YuF ds)=ds.
Proof.
intros H;induction H as[|x ds X H IH];[reflexivity|].
change(YCe(x+base32*YuF ds)::split_digits(List.length ds) (YXK(x+base32*YuF ds))=x::ds).
replace(base32*YuF ds)with(YuF ds*base32)by ring.
unfold YCe,YXK;rewrite N.Div0.mod_add,N.mod_small by exact X.
rewrite N.div_add by discriminate;rewrite N.div_small by exact X;exact(f_equal(cons x)IH).
Qed.
Inductive digit_source:=low_limb(key:mlstring)(i:nat)|high_limb(key:mlstring)(i:nat)|zero_limb.
Definition YdWS src:exp 64:=match src with
|low_limb key i=>low32(YO3 key(N.of_nat i))
|high_limb key i=>high32(YO3 key(N.of_nat i))
|zero_limb=>literal 0 end.
Definition Yg9k key:=List.flat_map(fun i=>[low_limb key i;high_limb key i]) (List.seq 0 4).
Definition Yja6:=["pr";"L";"H";"c";"col";"col2";"dg"]++factors++outputs.
Definition YaRK:=List.combine input_a(Yg9k(strlit "a")) ++ List.combine input_b(Yg9k(strlit "b")) ++ List.map(fun k=>(k,zero_limb))Yja6.
Definition Yg50 steps tail:=List.fold_right(fun step body=>Dec(strlit(fst step))One(YdWS(snd step))body)tail steps.
Lemma YfCB:Yh guestFn_fq_mul=Yg50 YaRK accumulator.
Proof. reflexivity. Qed.
Definition Yc99(a b:list(word 64))src:=match src with
| low_limb key i=>YCe(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0)))
| high_limb key i=>YXK(w2n(List.nth i(if decide(key=strlit "a")then a else b) (n2w 0)))
| zero_limb=>0 end.
Fixpoint setup_state {F} a b(steps:list(string*digit_source)) (s:state 64 F):=
match steps with[]=>s| (key,src)::rest=>setup_state a b rest(YW3 key(Yc99 a b src)s)end.
Definition field_value {F} (s:state 64 F)key ws:=YhX s key ws.
Lemma YiPi {F} (s:state 64 F)key a b c d i : (i<4)%nat -> field_value s key[a;b;c;d] ->
eval s(YO3 key(N.of_nat i))=Some(ValWord(n2w(w2n(List.nth i[a;b;c;d] (n2w 0))))).
Proof.
intros I V;unfold field_value,YhX in V;cbn[YO3 eval];rewrite V.
do 4(destruct i as[|i];[cbn[N.of_nat List.nth];rewrite n2w_w2n;reflexivity|]);lia.
Qed.
Definition Ye69 step:=let '(key,src):=step in
negb(bool_decide(strlit key=strlit "a")) && negb(bool_decide(strlit key=strlit "b")) &&
match src with low_limb name i|high_limb name i=>(bool_decide(name=strlit "a") || bool_decide(name=strlit "b")) && Nat.ltb i 4 |zero_limb=>true end.
Lemma YfCA:List.forallb Ye69 YaRK=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg52 {F} steps tail(s:state 64 F)a b c d e f g h(P:panSem.v 64->Prop):
List.forallb Ye69 steps=true -> field_value s(strlit "a") [a;b;c;d] -> field_value s(strlit "b") [e;f;g;h] ->
checks(setup_state[a;b;c;d] [e;f;g;h]steps s)tail(fun _=>True)P ->
checks s(Yg50 steps tail) (fun _=>True)P.
Proof.
revert s;induction steps as[|[key src]steps IH];intros s Safe A B Tail;[exact Tail|].
apply Bool.andb_true_iff in Safe as[Key Safe];unfold Ye69 in Key;apply Bool.andb_true_iff in Key as[Keys Source];apply Bool.andb_true_iff in Keys as[Ka Kb].
assert(NE:forall x y:mlstring,negb(bool_decide(x=y))=true -> x<>y)by(intros x y H ->;unfold bool_decide in H;destruct(decide _);congruence || discriminate).
apply NE in Ka;apply NE in Kb;apply YauU;intros v V.
assert(Value:eval s(YdWS src)=Some(ValWord(n2w(Yc99[a;b;c;d] [e;f;g;h]src)))).
{ destruct src as[name i|name i|];[| |reflexivity].
all:apply Bool.andb_true_iff in Source as[Names I];apply Nat.ltb_lt in I;apply Bool.orb_true_iff in Names;destruct Names as[N|N];apply bool_decide_spec in N;subst name;cbn[YdWS Yc99].
all: repeat match goal with |- context[if decide ?D then _ else _]=>destruct(decide D);try solve[congruence|exfalso;discriminate]end.
all:first[apply Ycr7|apply high_value];[apply YiPi;assumption|exact(w2n_lt _)].
}
change(eval s(YdWS src)=Some v)in V;rewrite Value in V;injection V as <-;apply IH;[exact Safe| | |exact Tail].
all:unfold field_value,YhX in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);cbn[fst]in *;congruence.
Qed.
Fixpoint initialized_by(steps:list(string*digit_source))key:option digit_source:=
match steps with[]=>None | (j,src)::rest=>match initialized_by rest key with Some x=>Some x|None=>if decide(key=j)then Some src else None end end.
Lemma Yk96 {F} steps a b(s:state 64 F)key:
FLOOKUP(locals(setup_state a b steps s))(strlit key)=
match initialized_by steps key with Some src=>Some(ValWord(n2w(Yc99 a b src)))|None=>FLOOKUP(locals s)(strlit key)end.
Proof.
revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state initialized_by];rewrite IH;destruct(initialized_by steps key);[reflexivity|].
cbn[YW3 set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _), (decide _);congruence.
Qed.
Lemma Yg51 {F} steps a b(s:state 64 F)key src:initialized_by steps key=Some src ->
Yqi(setup_state a b steps s)key(Yc99 a b src).
Proof. intro E;unfold Yqi,Ya;rewrite Yk96,E;reflexivity. Qed.
Lemma Yg5I {F} steps a b(s:state 64 F):code(setup_state a b steps s)=code s.
Proof. revert s;induction steps as[|[j src]steps IH];intro s;[reflexivity|];cbn[setup_state];rewrite IH;reflexivity. Qed.
Lemma Yg5L {F} (s:state 64 F)a b c d e f g h :
let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in
Ybq7(setup_state xs ys YaRK s) (Yagq xs) (Yagq ys)0.
Proof.
intros xs ys;set(st:=setup_state xs ys YaRK s).
assert(Zero:forall name,List.In name YciQ -> Yqi st name 0).
{ assert(All:List.forallb(fun key=>match initialized_by YaRK key with Some zero_limb=>true|_=>false end)YciQ=true)by(vm_compute;reflexivity).
intros name InN;apply List.forallb_forall with(x:=name)in All;[|exact InN].
destruct(initialized_by YaRK name)as[[k i|k i|]|]eqn:D;try discriminate All;
exact(Yg51 YaRK xs ys s name zero_limb D). }
split;[intros key I;exists 0;apply Zero,I|].
split;[apply Zero;declared|];split;[apply Zero;declared|];split;[apply Zero;declared|];split;[reflexivity|].
assert(Small:forall ds i,List.nth i(Yagq ds)0<base32).
{ intros ds i;destruct(Nat.lt_ge_cases i(List.length(Yagq ds))).
- pose proof(YcWb ds)as Hs;rewrite List.Forall_forall in Hs;apply Hs,List.nth_In;assumption.
- rewrite List.nth_overflow by assumption;reflexivity. }
split;intros i I;split;try apply Small;do 8(destruct i as[|i];[
lazymatch goal with |- Yqi _(YG3 ?ks ?idx)_ =>
let src:=eval vm_compute in(initialized_by YaRK(YG3 ks idx))in
lazymatch src with Some ?source=>exact(Yg51 YaRK xs ys s(YG3 ks idx)source eq_refl)end end|]);lia.
Qed.
Theorem YfZ6 {F} (s t:state 64 F)a b c d e f g h v :
let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yi ->
YhX s(strlit "a")xs -> YhX s(strlit "b")ys ->
limbs_value xs<YgS -> limbs_value ys<YgS ->
evaluate(Yh guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B X Y E;rewrite YfCB in E.
set(st:=setup_state xs ys YaRK s).
assert(Hx:split_digits 8(limbs_value xs)=Yagq xs).
{ rewrite <-Yb2B;exact(YdYu _(YcWb xs)). }
assert(Hy:split_digits 8(limbs_value ys)=Yagq ys).
{ rewrite <-Yb2B;exact(YdYu _(YcWb ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(Yg52 YaRK accumulator s a b c d e f g h
(fun ret=>number ret(YaCw(Yagq xs) (Yagq ys)))YfCA A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(Yhv5 st u(Yagq xs) (Yagq ys));[unfold st;rewrite Yg5I;exact Code|apply Yg5L|reflexivity|reflexivity|rewrite Yb2B;exact X|rewrite Yb2B;exact Y|exact Run].
Qed.
End QaHf.

Module Q9g.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QdhO QaHf.
Lemma YgWh {F} (s t:state 64 F)fn es ret :
evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->
exists args p ls sh u,extra.OPT_MMAP(eval s)es=Some args /\ lookup_code(code s)fn args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate|];injection E as -> _;exists args,p,ls,sh,u;auto.
Qed.
Definition YamW n ret := exists x,represents n 1 x /\ number ret(bn_mul x YZC).
Theorem YfZ5 {F} (s t:state 64 F)n ret :
code s=Yi -> Yn4 s(strlit "a")n -> 0<n ->
evaluate(Yh guestFn_fq_inv,s)=(Some(panSem.Return ret),t) -> YamW n ret.
Proof.
intros C(av & A & An)Pos Run.
let form:=eval cbv[Yh guestFn_fq_inv body]in(Yh guestFn_fq_inv)in
lazymatch form with DecCall ?key ?shape ?fn ?es ?tail=>destruct(YOC s t key shape fn es tail _(or_intror(ex_intro _ ret eq_refl))Run)
as(args & p & ls & sh & inv & u & last & Args & Look & Inv & Tail & _)end.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "modinv_bin")=Some([(strlit "a",YgM);(strlit "m",YgM)],(inverse_body,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Inv with evaluate(_,?entry)=_=>pose proof(YjJb entry u n inv C)as H end.
destruct H as(x & X & Rep);[exists av;split;[|exact An]|exists(quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665));split;[|do 4 eexists;split;reflexivity]|exact Pos|exact Inv|].
1,2:cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
exists x;split;[exact Rep|].
lazymatch type of Tail with evaluate(panLang.Call None ?fn ?es,?st)=_=>set(mid:=st)in *;destruct(YgWh mid last fn es ret Tail)
as(vs & q & bindings & shape & done_ & Vs & Found & Mul)end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inv)C).
cbn[extra.OPT_MMAP eval mid set_var set_locals locals]in Vs;rewrite FLOOKUP_UPDATE in Vs;injection Vs as <-.
assert(Dm:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_mul,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Found;rewrite Cm,Dm in Found;destruct(_ && _)%bool;[injection Found as <- <- <-|discriminate Found].
destruct X as(a & b & c & d & -> & <-).
lazymatch type of Mul with evaluate(_,?entry)=_=>eapply(YfZ6 entry done_ a b c d(n2w 12812017116984455391) (n2w 7129779742913871286) (n2w 17257524443456604923) (n2w 2377177743836652868))end;[exact Cm| | |exact(proj1 Rep)|vm_compute;reflexivity|exact Mul].
all:unfold YhX;cbn[set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary YiPu n ret top : YamW n ret -> top<YgS -> n<YgS ->
exists inverse,number ret inverse /\ inverse<YgS /\ bn_mul(bn_mul top inverse)n=top.
Proof.
intros(x & (Bound & Eq) & Value)T Nn;exists(bn_mul x YZC);split;[exact Value|split].
- exact(proj1(YbbQ x YZC Bound ltac:(vm_compute;reflexivity))).
- exact(Yjq4 top n x T Nn Bound ltac:(rewrite N.mul_comm;exact Eq)).
Qed.
End Q9g.

Module QaGO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Definition YuR {F} (s:state 64 F)base slot n :=
exists a b c d,limbs_value[a;b;c;d]=n /\ YsR s base slot 0=panSem.Word a /\
YsR s base slot 1=panSem.Word b /\ YsR s base slot 2=panSem.Word c /\ YsR s base slot 3=panSem.Word d.
Lemma Ya5X {F} (s:state 64 F)addr base slot n v :
eval s addr=Some(ValWord(base+n2w(32*slot))%w) -> YuR s base slot n ->
eval s(panLang.Load YgM addr)=Some v -> number v n.
Proof.
intros A(a & b & c & d & Num & M0 & M1 & M2 & M3)E;cbn[eval]in E;rewrite A in E;destruct(is_wf_shape _ _)in E;[|discriminate E].
cbn[ValWord YgM mem_load mem_load_f]in E.
repeat match type of E with context[classical_dec ?P]=>destruct(classical_dec P)in E;[|discriminate E]end.
unfold YsR in *.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in E.
repeat rewrite <-WORD_ADD_ASSOC in E;repeat rewrite word_add_n2w in E.
rewrite N.add_0_r in M0;rewrite M0 in E.
change(8*1)with 8 in M1;change(8*2)with 16 in M2;change(8*3)with 24 in M3.
change(8+8)with 16 in E;change(8+16)with 24 in E;rewrite M1,M2,M3 in E;injection E as <-;exists a,b,c,d;auto.
Qed.
Lemma YeKs {F} (s t:state 64 F)q b p l shape v av bv :
number av q -> number bv b -> q<YgS -> b<YgS -> code s=Yi ->
lookup_code(code s) (strlit "fq_mul") [av;bv]=Some(p,(l,shape)) ->
evaluate(p,set_locals l(dec_clock s))=(Some(panSem.Return v),t) ->
number v(bn_mul q b).
Proof.
intros(a & b0 & c & d & -> & <-) (e & f & g & h & -> & <-)Q B C L E.
assert(D:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_mul,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply(YfZ6(set_locals _(dec_clock s))t a b0 c d e f g h v C);[| |exact Q|exact B|exact E];reflexivity.
Qed.

Lemma YYL {F} (s t:state 64 F)base i n :
memory t=memory s -> YuR s base i n -> YuR t base i n.
Proof. unfold YuR,YsR;intros ->;auto. Qed.

Theorem Ylqi {F} (s t:state 64 F)dst src shift i quotient lead top :
code s=Yi -> Ya s(strlit "a")dst -> Ya s(strlit "b")src ->
Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
Yn4 s(strlit "q")quotient -> YuR s src i lead -> YuR s dst(shift+i)top ->
quotient<YgS -> lead<YgS -> bn_mul quotient lead=top -> shift+i<13 ->
evaluate(snd YIU,s)=(None,t) ->
forall j k,j<13 -> k<4 -> YsR t dst j k=
if j=?shift+i then panSem.Word(n2w 0)else YsR s dst j k.
Proof.
intros C A B Sh I(q & Q & Qn)Lead Top Qb Lb Product Bound Run.
destruct(YdH _ _ _ _ _ _ Run)as(bi & u & Read & Bind & ->).
set(sb:=set_var(strlit "bi")bi s)in *.
assert(Bi:number bi lead).
{ eapply(Ya5X s Ybpk src i lead bi);[|exact Lead|exact Read].
unfold Ybpk;rewrite(Yud _ _ _ _ _ 32 B I);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof(YeKs sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr;rewrite Product in Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in *.
destruct(YdH _ _ _ _ _ _ Decl)as(ai & fin & Ai & Write & ->).
set(sa:=set_var(strlit "ai")ai sp)in *.
assert(Local: Ya sp(strlit "a")dst /\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da & Ss & Ii).
assert(Num:number ai top).
{ apply(Ya5X sp YaR6 dst(shift+i)top ai(YcaS sp dst shift i Da Ss Ii));[apply(YYL s);assumption|exact Ai]. }
assert(Post:forall j k,j<13 -> k<4 -> YsR fin dst j k=
if j=?shift+i then panSem.Word(n2w 0)else YsR sa dst j k).
{ apply(Ylqe sa fin top dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | | | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii. }
intros j k J K;specialize(Post j k J K);unfold YsR in *;cbn[YcP set_locals memory sa sp set_var]in *;rewrite Memory in Post;exact Post.
Qed.
End QaGO.

Module QadL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Lemma YbCk {F} (s t:state 64 F)key f es params body sh :
FLOOKUP(code s)f=Some(params,(body,sh)) ->
evaluate(panLang.Call(Some(Some(Local,key),None))f es,s)=(None,t) ->
exists v,FLOOKUP(locals t)key=Some v /\ shape_of v=sh.
Proof.
intros D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];unfold lookup_code in E;rewrite D in E;destruct(_ && _)%bool;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u];try destruct r;try discriminate E.
destruct(bool_decide _)eqn:Sh;cbn[negb]in E;[|discriminate];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
exists v;split;[cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|apply bool_decide_spec in Sh;exact Sh].
Qed.
Definition YaCK(base addr:word 64)j :=
forall k,k<4 -> addr<>(base+n2w(32*j+8*k))%w.
Lemma Yle6 {F} (s t:state 64 F)base shift i :
code s=Yi -> Ya s(strlit "a")base -> Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
evaluate(Yd0x,s)=(None,t) -> forall addr,YaCK base addr(shift+i) -> memory t addr=memory s addr.
Proof.
intros C A S I E addr Out.
destruct(Ya3 _ _ _ _ E)as(mid & Sub & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Store & Inc).
assert(D:FLOOKUP(code s) (strlit "fq_sub")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_sub,YgM)))by(rewrite C;vm_compute;reflexivity).
destruct(YbCk _ _ _ _ _ _ _ _ D Sub)as(v & Val & Shape).
destruct(YH2 v Shape)as(a & b & c & d & ->).
destruct(Yauf _ _ _ _ _ Sub)as(args & p & ls & sh & ret & done_ & Args & Look & R & Loc).
assert(At:eval mid YaR6=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YcaS;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YRz F(arithmetic_function 2) (YsA 2)YfbW ltac:(vm_compute;reflexivity)s mid _ C Sub)as Frame.
pose proof(@Yf6 F _ YgZ YdbI eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(f_equal fst)in End,Frame;change(memory t=memory z)in End;change(memory mid=memory s)in Frame.
rewrite End,(Ycb2 mid z YaR6(Var Local(strlit "ai"))base _ a b c d At Val Store addr),Frame.
cbn[limb_writes written_value].
set(j:=shift+i)in *.
assert(O0:addr<>(base+n2w(32*j))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite <-N.add_assoc;repeat match goal with |- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.
Theorem YcCV {F} (s t:state 64 F)base shift i :
code s=Yi -> Ya s(strlit "a")base -> Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
evaluate(snd YIU,s)=(None,t) -> forall addr,YaCK base addr(shift+i) -> memory t addr=memory s addr.
Proof.
intros C A Sh I E addr Out;destruct(YdH _ _ _ _ _ _ E)as(bi & u & Read & Bind & ->).
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & shape & prod & z & last & Vs & Look & Mul & Decl & ->).
destruct(YdH _ _ _ _ _ _ Decl)as(ai & fin & Ai & Write & ->).
assert(Memory:memory z=memory s).
{ change(code s)with(code(set_var(strlit "bi")bi s))in C;rewrite C in Look.
exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock(set_var(strlit "bi")bi s)))z _ C Mul)). }
lazymatch type of Write with evaluate(_,?st)=_=>set(sa:=st)in * end.
assert(Fmem:=Yle6 sa fin base shift i(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Args:Ya sa(strlit "a")base /\ Ya sa(strlit "s") (n2w shift) /\ Ya sa(strlit "i") (n2w i)).
{ unfold sa,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Da & Ds & Di);specialize(Fmem Da Ds Di Write addr Out).
change(memory fin addr=memory s addr);change(memory fin addr=memory z addr)in Fmem;rewrite Memory in Fmem;exact Fmem.
Qed.
End QadL.

Module QcE.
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
Definition Yb4U {F} (s:state 64 F)fp :=
exists hp sp,YaL s hp fp sp /\ YbK hp fp sp.
Lemma YlOY {F} (s t:state 64 F)hp fp sp root fs mode :
YEq s hp fp sp root fs mode -> evaluate(snd YmS,s)=(None,t) -> Yb4U t fp.
Proof.
intros(M & P & O & Top & Md & Ch & Own & Kind)Run.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Room:w2n hp<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Size)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(Ye0K s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)
as(next & m & _ & Pt & Ot & _);exists next,sp;auto.
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & [= <-] & ->);exists hp,sp;auto.
+ destruct f as[|slot].
* destruct(YbYP s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md ltac:(lia)Cap Ch Run)
as(prev & _ & _ & _ & Pt & Ot & _);exists(Yaa hp(n2w 56)),sp;exact(conj Pt Ot).
* destruct(proj1 Own)as(br & Br & Safe).
destruct(YcgY s t hp fp sp scratchEnd br root child slot fs(w2n sp-w2n fp)
M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(top & frames & mode & _ & _ & Pt & _);exists hp,sp;auto.
- destruct(YemG s t hp fp sp root fs M P O Top Md Ch Own Run)as(next & sp' & top & fs' & m & _ & Pt & Ot & _).
exists next,sp';auto.
Qed.

Fixpoint falls_through(p:prog 64) : bool :=
match p with Dec _ _ _ q | DecCall _ _ _ _ q=>falls_through q
| Seq x y | If _ x y=>falls_through x && falls_through y
| panLang.Call(Some(_,None))_ _|panLang.Skip=>true
| _=>ordinary_code p end.
Lemma Yih {F} p : falls_through p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> Yaw8 r.
Proof.
induction p;cbn[falls_through];intros H st t r E;try solve[exact(Yaod _ H _ _ _ E)|discriminate H].
all: rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as <- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(negb _);[injection E as <- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(_ && _)%bool;[|injection E as <- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Lemma YcFU {F} (s t:state 64 F)r : evaluate(snd YmS,s)=(r,t) -> Yaw8 r.
Proof. apply Yih;vm_compute;reflexivity. Qed.

Import QiZ.
Lemma witness_scan_frame {F} rank(s:state 64 F)fp :
YW2 s rank -> Yb4U s fp -> forall r t,
evaluate(witness_scan,s)=(r,t) -> successful r -> r=None /\ Yb4U t fp.
Proof.
revert s;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s ranked frame r t E good.
destruct ranked as[(-> & stop)|(hp & fp' & sp & root & fs & mode & config & ->)].
- rewrite(YcCu s stop)in E;injection E as <- <-;auto.
- assert(same:fp'=fp).
{ destruct frame as(h & sp0 & (_ & Fp & _) & _).
destruct config as(_ & (_ & Fp' & _) & _);rewrite Fp in Fp';injection Fp' as ->;reflexivity. }
subst fp'. unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst YmS))as[[[v]| | ]|];try solve[injection E as <- _;contradiction].
destruct(bool_decide _);[injection E as <- <-;auto|].
destruct(clock s=?0);[injection E as <- _;contradiction|].
destruct(evaluate(snd YmS,dec_clock s))as[[res|]u]eqn:B.
+ pose proof(YcFU _ _ _ B)as exit;destruct res;try contradiction;injection E as <- _;contradiction.
+ destruct(YbmI(dec_clock s)u hp fp sp root fs mode config B)as(n & lt & next).
exact(IH n lt u next(YlOY(dec_clock s)u hp fp sp root fs mode config B)r t E good).
Qed.

Definition YcRa {F} (s:state 64 F)p fp := forall v t,
evaluate(p,s)=(Some(panSem.Return v),t) -> Yb4U t fp.
Lemma Yil9 {F} p(s:state 64 F)fp :
after_declarations s p(fun u=>YcRa u(drop_declarations p)fp) -> YcRa s p fp.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(arg & u & V & run & ->).
exact(IH p _(H _ V)v u run).
Qed.
Theorem YlPh {F} (s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
YcRa s(Yh guestFn__decode_witness_node_body)fp.
Proof.
intros M P O;apply Yil9.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YcRa.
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
assert(start:Yb4U entry fp)by(exists hp,sp;split;assumption).
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as eq _;subst res;destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(bad & _);discriminate bad.
- destruct(witness_scan_frame _ entry fp Rank start _ _ L I)as(_ & done).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact done.
Qed.
End QcE.

Module QaHg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Definition YaR7:=While(fst YIU) (snd YIU).
Lemma Yhd4 {F} (s:state 64 F)n i :
Ya s(strlit "db") (n2w n) -> Ya s(strlit "i") (n2w i) -> n<13 -> i<=13 ->
eval s(fst YIU)=Some(ValWord(if i<=?n then n2w 1 else n2w 0)).
Proof.
intros D I N B;change(fst YIU)with(@Cmp 64 NotLower(Var Local(strlit "db")) (Var Local(strlit "i"))).
cbn[eval];rewrite D,I;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.ltb_spec n i),(N.leb_spec i n);try lia;reflexivity.
Qed.
Lemma Ylqf {F} n(P:N->state 64 F->Prop) :
n<13 ->
(forall i(s t:state 64 F),i<=n -> Ya s(strlit "i") (n2w i) -> P i s -> evaluate(snd YIU,dec_clock s)=(None,t) -> P(i+1)t) ->
forall(s t:state 64 F)i r,
Ya s(strlit "db") (n2w n) -> Ya s(strlit "i") (n2w i) -> i<=n+1 -> P i s ->
(r=None \/ exists v,r=Some(panSem.Return v)) -> evaluate(YaR7,s)=(r,t) ->
r=None /\ P(n+1)t.
Proof.
intros Cap Step s;remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K t i r D I B Inv Good E;unfold YaR7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yhd4 _ _ _ D I Cap ltac:(lia))in E.
destruct(N.leb_spec i n)as[Active|Over];[|change((None,s)=(r,t))in E;injection E as <- <-;replace(n+1)with i by lia;auto].
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Zero;[destruct Good as[->|[rv ->]];discriminate E|apply N.eqb_neq in Zero].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YIU,dec_clock s))as[out u]eqn:Body.
pose proof(Yih(snd YIU)eq_refl(dec_clock s)u out Body)as Flow.
destruct out as[exit|];[destruct exit;try contradiction;destruct Good as[->|[rv ->]];discriminate E|].
assert(Next:Ya u(strlit "i") (n2w(i+1))).
{ pose proof(YhS(strlit "i") (snd YIU)1 eq_refl(dec_clock s) (n2w i)I)as Nxt;rewrite Body in Nxt;rewrite <-word_add_n2w;exact Nxt. }
assert(Db:Ya u(strlit "db") (n2w n)).
{ unfold Ya;rewrite(Ybl(strlit "db") (snd YIU)eq_refl _ _ _ Body Logic.I);exact D. }
pose proof(evaluate_clock _ _ _ _ Body)as Time;cbn[clock dec_clock set_clock]in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(i+1)r Db Next ltac:(lia) (Step _ _ _ Active I Inv Body)Good E).
Qed.

Lemma YcCW {F} n(P:N->state 64 F->Prop) (s t:state 64 F)ret :
n<13 -> Ya s(strlit "db") (n2w n) -> P 0(set_var(strlit "i")(ValWord(n2w 0))s) ->
(forall i(u v:state 64 F),i<=n -> Ya u(strlit "i") (n2w i) -> P i u ->
evaluate(snd YIU,dec_clock u)=(None,v) -> P(i+1)v) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
exists last,P(n+1)last /\ memory t=memory last.
Proof.
intros Cap Db Start Step E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & fin & V & Body & ->);injection V as <-.
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
lazymatch type of Body with context[evaluate(?p,?u)]=>change(evaluate(p,u))with(evaluate(YaR7,entry))in Body end.
destruct(evaluate(YaR7,entry))as[r last]eqn:L.
assert(Good:r=None \/ exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Body as -> _;eauto|auto]. }
assert(D:Ya entry(strlit "db") (n2w n) /\ Ya entry(strlit "i") (n2w 0)).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct D as[D I];destruct(Ylqf n P Cap Step entry last 0 r D I ltac:(lia)Start Good L)as[-> Post].
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;destruct(_<=?_)in Body;[injection Body as <- <-|discriminate Body].
exists last;auto.
Qed.
End QaHg.

Module QaFx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Lemma YcOM base j k slot : j<13 -> k<4 -> slot<13 -> j<>slot ->
YaCK base(base+n2w(32*j+8*k))%w slot.
Proof.
intros J K B Diff l L Eq;apply Ydg in Eq;try(change(dimword 64)with 18446744073709551616);lia.
Qed.
Definition Yzn(dst src:word 64) :=
forall i j k,i<13 -> j<13 -> k<4 -> YaCK dst(src+n2w(32*j+8*k))%w i.
Lemma Yea1 dst src :
w2n dst+416<=dimword 64 -> w2n src+416<=dimword 64 ->
(w2n dst+416<=w2n src \/ w2n src+416<=w2n dst) -> Yzn dst src.
Proof.
intros D S Gap i j k I J K l L Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Lemma YatO {F} (s t:state 64 F)base i n :
(forall k,k<4 -> YsR t base i k=YsR s base i k) ->
YuR s base i n -> YuR t base i n.
Proof.
intros T(a & b & c & d & V & A & B & C & D);exists a,b,c,d;rewrite !T by lia;auto.
Qed.
Definition division_args {F} (s:state 64 F)dst src shift q :=
code s=Yi /\ Ya s(strlit "a")dst /\ Ya s(strlit "b")src /\
Ya s(strlit "s") (n2w shift) /\ Yn4 s(strlit "q")q.
Lemma YdbJ {F} (s t:state 64 F)dst src shift q :
division_args s dst src shift q -> evaluate(snd YIU,dec_clock s)=(None,t) ->
division_args t dst src shift q.
Proof.
intros(C & A & B & Sh & v & Q & V)E;unfold division_args.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
unfold Ya;split;[rewrite(Ybl(strlit "a") (snd YIU)eq_refl _ _ _ E Logic.I);exact A|].
split;[rewrite(Ybl(strlit "b") (snd YIU)eq_refl _ _ _ E Logic.I);exact B|].
split;[rewrite(Ybl(strlit "s") (snd YIU)eq_refl _ _ _ E Logic.I);exact Sh|].
exists v;split;[rewrite(Ybl(strlit "q") (snd YIU)eq_refl _ _ _ E Logic.I);exact Q|exact V].
Qed.
Definition YdDh {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=
division_args s dst src shift q /\ YuR s src n lead /\
(if i<=?n then YuR s dst(shift+n)top else
forall k,k<4 -> YsR s dst(shift+n)k=panSem.Word(n2w 0)) /\
forall j k,shift+n<j<13 -> k<4 -> YsR s dst j k=YsR orig dst j k.
Lemma Ylqm {F} (orig s t:state 64 F)dst src shift n q lead top i :
shift+n<13 -> Yzn dst src -> q<YgS -> lead<YgS -> bn_mul q lead=top ->
i<=n -> Ya s(strlit "i") (n2w i) -> YdDh orig dst src shift n q lead top i s ->
evaluate(snd YIU,dec_clock s)=(None,t) -> YdDh orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q L Product Active I(Args & Src & Top & High)Run.
pose proof(YdbJ _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C & A & B & Sh & Qn).
pose proof(YcCV(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YatO s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+ destruct(N.leb_spec(i+1)n)as[Earlier|Last].
* apply(YatO s);[intros k K;apply Frame,YcOM;lia|exact Top].
* assert(i=n)by lia;subst i;intros k K.
pose proof(Ylqi(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q L Product Cap Run(shift+n)k Cap K)as Z.
rewrite N.eqb_refl in Z;exact Z.
+ intros j k J K;rewrite <- (High j k J K);apply Frame,YcOM;lia.
Qed.
Theorem Ylqk {F} (s t:state 64 F)dst src shift n q lead top ret :
division_args s dst src shift q -> Ya s(strlit "db") (n2w n) ->
YuR s src n lead -> YuR s dst(shift+n)top -> shift+n<13 -> Yzn dst src ->
q<YgS -> lead<YgS -> bn_mul q lead=top ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
(forall k,k<4 -> YsR t dst(shift+n)k=panSem.Word(n2w 0)) /\
(forall j k,shift+n<j<13 -> k<4 -> YsR t dst j k=YsR s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q L Product E.
set(P:=YdDh s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YdDh;destruct Args as(C & A & B & Sh & v & V & Val).
split;[unfold division_args,Ya,Yn4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YcCW n P s t ret ltac:(lia)D Start
(fun i u v=>Ylqm s u v dst src shift n q lead top i Cap Disjoint Q L Product)E)as(last & Post & Mem).
destruct Post as(_ & _ & Zero & High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
unfold YsR in *;rewrite Mem;auto.
Qed.
End QaFx.

Module Qbbz.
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
Import QT QU QED Qwi QhI Qaiy QN QaP.
Local Opaque evaluate.
Open Scope N_scope.
Definition Y7C:=strlit "i".
Definition YbdI:=match Yh guestFn_fq_poly_deg with Dec _ _ _(Seq(While _(Seq _ rest))_)=>rest|_=>panLang.Skip end.
Definition Ybqf:=Seq(Ywp Y7C)YbdI.
Definition Ydq8:=While(positive_guard Y7C)Ybqf.
End Qbbz.

Module QmE.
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
Import QT QU QED Qwi QhI Qaiy QN QaP.
Local Opaque evaluate.
Open Scope N_scope.
Import Qbbz QcBm QQ Qb6 Qay QaH Qdx Qdz Qb3 Qhw Qrp QAi Qd3.
Import SourceSemantics.
Definition YbaX:=Yh guestFn_is_zero_bytes.
Definition after_zero:=match YbdI with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition YvA(_:mlstring):option N:=None.
Lemma Yy7 {F}:@Ydk F YvA.
Proof. intros f a p sh n L H;discriminate H. Qed.
Local Opaque Yi.
Lemma YlTX {F} (s:state 64 F)w : mapped s -> Ya s(strlit "n")w ->
Qdx.YbV s YbaX(9+32*w2n w).
Proof.
intros M H r t k E ok W.
pose proof(@Ye7v F 32 YvA Yy7 YbaX 9 eq_refl eq_refl s r t k M E ok W)as Cost.
pose proof(Yjjf s w H)as Iter;change(clock s<=w2n w+clock(snd(evaluate(YbaX,s))))in Iter;rewrite E in Iter;cbn in Iter;lia.
Qed.
Lemma Yin8 {F}:@Ycm F YI YbdI(7+(1033+6)).
Proof.
intros s r t k M;unfold YbdI;cbn[Yh guestFn_fq_poly_deg body].
refine(YcAE s _ _ _ _ _ 1033 6 M _ r t k).
intros args p ls sh A L entry.
cbn[extra.OPT_MMAP]in A;destruct(eval s(Op Add _))as[ptr|]eqn:Ptr;[|discriminate A].
injection A as <-.
assert(D:FLOOKUP Yi(strlit "is_zero_bytes")=Some([(strlit "p",One);(strlit "n",One)],(YbaX,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk in L end;[|discriminate L].
injection L as <- SL <-;subst ls;split.
- apply(YlTX entry(n2w 32)M);change(FLOOKUP((FEMPTY |+ (strlit "p",ptr)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity.
- intros ret u Run o z j;apply(@Ye7 F YvA Yy7 after_zero 6 eq_refl).
exact(YP _ entry u _ Run M).
Qed.
Lemma Yin7 {F}:@Ycm F YI Ybqf 1051.
Proof.
intros s r t k M;apply(YGN(Ywp Y7C)YbdI 4(7+(1033+6))s M);[|exact Yin8].
intros o u j;exact(@Ye7 F YvA Yy7(Ywp Y7C)4 eq_refl s o u j M).
Qed.
Definition Yem3:=panLang.Return(Op Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]):prog 64.
Definition Ybqh n:=2+(1+((4+(4+1051)*n)+4)).
Theorem YiPw {F} (s:state 64 F)w : mapped s -> Ya s(strlit "n")w ->
Qdx.YbV s(Yh guestFn_fq_poly_deg) (Ybqh(w2n w)).
Proof.
intros M Len r t k E ok W;unfold Ybqh.
change(Yh guestFn_fq_poly_deg)with(Dec Y7C One(Var Local(strlit "n")) (Seq Ydq8 Yem3))in E,W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s) (strlit "n")=Some v)in Init;rewrite Len in Init;injection Init as <-.
set(entry:=set_var Y7C(ValWord w)s).
apply(YGN Ydq8 Yem3 _ 4 entry M).
- intros res last j Run nt J;pose proof(Yekd Y7C YbdI 1051 eq_refl(@Yin7 F)entry res last j M Run nt J)as Cost.
assert(I:Ya entry Y7C w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(YvB _ _ _ _ I)in Cost;exact Cost.
- exact(@Ye7 F YvA Yy7 Yem3 4 eq_refl).
Qed.
End QmE.

Module Qa6n.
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
Import QT QN QU QaUW QaaY.
Open Scope N_scope.
Import QaVM QaYp QaeZ Qdz QmE.
Local Opaque evaluate.
Definition zero_parts:=match YbaX with Dec _ _ _(Seq(While g b)_)=>(g,b)|_=>(Const(n2w 0),panLang.Skip)end.
Definition Yait(bs:list(word 64)) : word 64 :=
if List.forallb(fun w=>bool_decide(w=n2w 0))bs then n2w 1 else n2w 0.
Lemma Yhs3 {F} (s:state 64 F)p i byte :
Ya s(strlit "p")p -> Ya s YBc i -> prefix_byte s(p+i)%w byte ->
evaluate(snd zero_parts,s)=
if decide(byte=n2w 0)then(None,set_var YBc(ValWord(YagL i))s)
else(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros P I(raw & Read & ->).
set(byte:=w2w raw:word 64).
set(e:=LoadByte(Op Add[Var Local(strlit "p");Var Local YBc]):exp 64).
assert(A:eval s e=Some(ValWord byte)).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YBc])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord byte));rewrite(Ybip _ _ _ _ _ P I);cbn[ValWord];rewrite Read;reflexivity. }
change(snd zero_parts)with(Seq(If(Cmp NotEqual e(Const(n2w 0))) (panLang.Return(Const(n2w 0)))panLang.Skip) (Assign Local YBc(QU.increment YBc(n2w 1)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord(if decide(byte=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold e;rewrite A;cbn[word_cmp ValWord];unfold bool_decide;repeat destruct(decide _);congruence || reflexivity. }
rewrite G;fold byte;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body];change(eval _(QU.increment YBc(n2w 1)))with(eval s(QU.increment YBc(n2w 1)));rewrite(QU.Ybc _ _ _ _ I),(YddZ s _ _ _ I);reflexivity.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YlUb {F} bs(s:state 64 F)p i n :
Ya s(strlit "p")p -> Ya s YBc i -> Ya s(strlit "n")n ->
w2n i+N.of_nat(List.length bs)=w2n n -> length_bytes s p i bs ->
checks s(While(fst zero_parts) (snd zero_parts))
(fun _=>Yait bs=n2w 1) (fun v=>v=ValWord(Yait bs)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes r t E;
change(fst zero_parts)with(Cmp Lower(Var Local YBc) (Var Local(strlit "n")):exp 64)in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local YBc) (Var Local(strlit "n")))=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(D:(w2n i <? w2n n)=false)by(apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change((None,s)=(r,t))in E;injection E as <- <-;reflexivity.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i <? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(Yhs3(dec_clock s)p i b P I Byte)in E.
unfold Yait;cbn[List.forallb];unfold bool_decide;destruct(decide(b=n2w 0))as[Z|NZ];cbn[andb].
+ set(u:=set_var YBc(ValWord(YagL i)) (dec_clock s))in *.
eapply(IH u(YagL i));[| | | | |exact E].
* unfold u,Ya,YBc;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
* unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold u,Ya,YBc;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
* unfold YagL,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
* eapply(Yagm s);[reflexivity|reflexivity|reflexivity|exact Rest].
+ injection E as <- <-;reflexivity.
Qed.
Theorem Yjjh {F} (s t:state 64 F)p n bs v :
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
N.of_nat(List.length bs)=w2n n -> length_bytes s p(n2w 0)bs ->
evaluate(YbaX,s)=(Some(panSem.Return v),t) -> v=ValWord(Yait bs).
Proof.
intros P L Width Bytes E.
assert(H:checks s YbaX(fun _=>False) (fun x=>x=ValWord(Yait bs))).
{ apply YauU;intros i[= <-];apply Yaqu.
set(st:=set_var YBc(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p /\ Ya st YBc(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YBc;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' & I & L');intros r u R;pose proof(YlUb bs st p(n2w 0)n P' I L' Width(Yagm s st _ _ _ eq_refl eq_refl eq_refl Bytes)r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];apply YaMX;intros x[= <-];rewrite Post;reflexivity. }
exact(H _ _ E).
Qed.
End Qa6n.

Module QbbA.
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
Import QT QN QU QaUW QaaY.
Open Scope N_scope.
Import QaVM QaYp QaeZ Qdz QmE.
Import Qbbz Qa6n Qg1 QhI Qag Qcv.
Local Opaque evaluate Yi.
Definition YcLI {F} (s:state 64 F)base index bytes :=
N.of_nat(List.length bytes)=32 /\ length_bytes s(Ygh base index 32) (n2w 0)bytes.
Lemma YdfO : FLOOKUP Yi(strlit "is_zero_bytes")=
Some([(strlit "p",One);(strlit "n",One)],(YbaX,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yk2h {F}:@Y1L F Ybqf.
Proof.
apply(@Yf6 F(grant(strlit "is_zero_bytes")no_reads)).
- apply YaBn;[apply YgZ|];apply(YaxJ no_reads _ _ _ _ YdfO YgZ);reflexivity.
- reflexivity.
Qed.
Lemma Yh5P {F} (s t:state 64 F)p i bs r :
code s=Yi -> Ya s(strlit "a")p -> Ya s Y7C i ->
YcLI s p i bs -> r=None \/ (exists v,r=Some(panSem.Return v)) ->
evaluate(YbdI,s)=(r,t) ->
r=if decide(Yait bs=n2w 0)then Some(panSem.Return(ValWord i))else None.
Proof.
intros C A I[Width Bytes]Good E.
unfold YbdI in E;cbn[Yh guestFn_fq_poly_deg body]in E.
destruct(YOC _ _ _ _ _ _ _ _ Good E)as(args & pc & ls & sh & ret & u & last & Args & Lookup & Call & Tail & End).
change(extra.OPT_MMAP(eval s) [indexed_address(strlit "a")Y7C 32;Const(n2w 32)]=Some args)in Args;
cbn[extra.OPT_MMAP]in Args;rewrite(Yud _ _ _ _ _ 32 A I)in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,YdfO in Lookup;destruct(_ && _)%bool in Lookup;[|discriminate Lookup];injection Lookup as <- <- <-.
match type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Ptr:Ya entry(strlit "p") (Ygh p i 32) /\ Ya entry(strlit "n") (n2w 32)).
{ unfold Ya,entry;change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord(Ygh p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "p")=Some(ValWord(Ygh p i 32)) /\ FLOOKUP(FEMPTY |+ (strlit "p",ValWord(Ygh p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite !FLOOKUP_UPDATE;auto. }
destruct Ptr as[P Nn];pose proof(Yjjh entry u _ _ bs _ P Nn Width(Yagm s entry _ _ _ eq_refl eq_refl eq_refl Bytes)Call)as ->.
set(st:=set_var(strlit "z") (ValWord(Yait bs)) (set_locals(locals s)u))in *.
assert(Z:Ya st(strlit "z") (Yait bs))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ii:Ya st Y7C i)by(unfold st,Ya,Y7C;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
assert(G:eval st(Cmp Equal(Var Local(strlit "z")) (Const(n2w 0)))=Some(ValWord(if decide(Yait bs=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Z;cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);reflexivity. }
rewrite G in Tail;destruct(decide _)in *.
- change(evaluate(panLang.Return(Var Local Y7C),st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Ii in Tail;injection Tail as <- _;reflexivity.
- change(evaluate(panLang.Skip,st)=(r,last))in Tail;rewrite evaluate_eqn in Tail;injection Tail as <- _;reflexivity.
Qed.
End QbbA.

Module Qbje.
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
Import QT QN QU QaUW QaaY.
Open Scope N_scope.
Import QaVM QaYp QaeZ Qdz QmE.
Import Qbbz Qa6n Qg1 QhI Qag Qcv.
Import QbbA Qd3 QED Qwi Qib QaP.
Local Opaque evaluate Yi.
 
Fixpoint coefficient_view {F} (s:state 64 F)p(count:word 64) (cs:list(list(word 64))) :=
match cs with[]=>True|bs::rest=>let i:=(count-n2w 1)%w in YcLI s p i bs /\ coefficient_view s p i rest end.
Fixpoint first_nonzero(count:word 64) (cs:list(list(word 64))) : option(word 64) :=
match cs with[]=>None|bs::rest=>let i:=(count-n2w 1)%w in
if decide(Yait bs=n2w 0)then Some i else first_nonzero i rest end.
Lemma YfFf {F} (s t:state 64 F)base cs :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
forall w,coefficient_view s base w cs -> coefficient_view t base w cs.
Proof.
intros M D B;induction cs as[|b cs IH];intros w H;[exact I|];destruct H as[[Width Bytes]Tail];split.
- split;[exact Width|eapply Yagm;eassumption].
- apply IH,Tail.
Qed.
Lemma Ygdx {F} (s t:state 64 F)p w bs r :
code s=Yi -> Ya s(strlit "a")p -> Ya s Y7C w ->
YcLI s p(w-n2w 1)%w bs -> r=None \/ (exists v,r=Some(panSem.Return v)) ->
evaluate(Ybqf,s)=(r,t) ->
r=if decide(Yait bs=n2w 0)then Some(panSem.Return(ValWord(w-n2w 1)%w))else None.
Proof.
intros C A W[Width Bytes]Good E;unfold Ybqf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Ywp _))in E.
cbn[Ywp evaluate_body]in E.
assert(V:eval s(Op Sub[Var Local Y7C;Const(n2w 1)])=Some(ValWord(w-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite W;reflexivity).
rewrite V,(YddZ _ _ _ _ W)in E.
set(mid:=set_var Y7C(ValWord(w-n2w 1)%w)s);change(evaluate(YbdI,mid)=(r,t))in E.
eapply(Yh5P mid t p _ bs r C);[| | |exact Good|exact E].
- unfold mid,Ya,Y7C;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Width|eapply(Yagm s);[reflexivity|reflexivity|reflexivity|exact Bytes]].
Qed.
Lemma Yk0W {F} cs(s:state 64 F)p w :
code s=Yi -> Ya s(strlit "a")p -> Ya s Y7C w ->
N.of_nat(List.length cs)=w2n w -> coefficient_view s p w cs ->
checks s Ydq8(fun _=>first_nonzero w cs=None) (fun v=>exists d,first_nonzero w cs=Some d /\ v=ValWord d).
Proof.
revert s w;induction cs as[|b cs IH];intros s w C A W Len View r t E;
unfold Ydq8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(positive_guard Y7C)=Some(ValWord(if 0 <? w2n w then n2w 1 else n2w 0)))by
(cbn[positive_guard eval];rewrite W;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert(B:(0 <? w2n w)=false)by(apply N.ltb_ge;cbn in Len;lia).
rewrite B in E;change((None,s)=(r,t))in E;injection E as <- <-;reflexivity.
- change(N.of_nat(Datatypes.S(List.length cs))=w2n w)in Len;rewrite Nat2N.inj_succ in Len.
assert(B:(0 <? w2n w)=true)by(apply N.ltb_lt;lia);rewrite B in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ybqf,dec_clock s))as[out u]eqn:Step;destruct View as[[Width Bytes]Rest].
assert(Byte:YcLI(dec_clock s)p(w-n2w 1)%w b)by(split;[exact Width|exact(Yagm s(dec_clock s)_ _ _ eq_refl eq_refl eq_refl Bytes)]).
destruct out as[exit|];[destruct exit|];try solve[injection E as <- <-;exact Logic.I].
+ exfalso;exact(break_free_sound Ybqf eq_refl _ _ Step).
+ exfalso;pose proof(YhS(strlit "a")Ybqf 0 eq_refl(dec_clock s)p A)as K;rewrite Step in K;exact K.
+ injection E as <- <-;pose proof(Ygdx(dec_clock s)u p w b _ C A W Byte(or_intror(ex_intro _ _ eq_refl))Step)as H;
cbn[first_nonzero];destruct(decide _)in *;[injection H as ->;eexists;auto|discriminate H].
+ pose proof(Ygdx(dec_clock s)u p w b _ C A W Byte(or_introl eq_refl)Step)as H;
cbn[first_nonzero];destruct(decide _)in *;[discriminate H|].
pose proof(Yk2h(dec_clock s)u _ C Step)as Mem;apply(f_equal fst)in Mem.
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Endian & _).
refine(IH u(w-n2w 1)%w _ _ _ _ _ r t _);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)| | | | |exact E].
* unfold Ya;rewrite(Ybl(strlit "a")Ybqf eq_refl _ _ _ Step I);exact A.
* exact(Ydq6 Y7C YbdI(dec_clock s)u w _ W eq_refl Step I).
* rewrite word_sub_w2n;[change(N.of_nat(List.length cs)=w2n w-1);lia|rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n w);lia].
* exact(YfFf s u p cs Mem Dom Endian _ Rest).
Qed.
Definition Yem4(d:option(word 64)):=match d with Some w=>w|None=>(n2w 0-n2w 1)%w end.
Theorem YiPt {F} (s t:state 64 F)p w cs v :
code s=Yi -> Ya s(strlit "a")p -> Ya s(strlit "n")w ->
N.of_nat(List.length cs)=w2n w -> coefficient_view s p w cs ->
evaluate(Yh guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
v=ValWord(Yem4(first_nonzero w cs)).
Proof.
intros C A W Len View E.
assert(H:checks s(Yh guestFn_fq_poly_deg) (fun _=>False) (fun v=>v=ValWord(Yem4(first_nonzero w cs)))).
{ apply YauU;intros x Init;cbn[eval]in Init;rewrite W in Init;injection Init as <-.
apply Yaqu;set(st:=set_var Y7C(ValWord w)s).
assert(V:Ya st(strlit "a")p /\ Ya st Y7C w)by(unfold st,Ya,Y7C;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct V as[P I];intros r u R;pose proof(Yk0W cs st p w C P I Len(YfFf s st p cs eq_refl eq_refl eq_refl _ View)r u R)as Post.
destruct r as[res|];[destruct res;try exact Logic.I;destruct Post as(d & D & ->);rewrite D;reflexivity|].
apply YaMX;intros z[= <-];rewrite Post;reflexivity. }
exact(H _ _ E).
Qed.
End Qbje.

Module Qcfp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Definition YdNs:=quad(n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Definition YgGI:exp 64:=panLang.RStruct[panLang.Const(n2w 4332616871279656263);panLang.Const(n2w 10917124144477883021);panLang.Const(n2w 13281191951274694749);panLang.Const(n2w 3486998266802970665)].
Lemma YkgV:number YdNs YgS.
Proof. do 4 eexists;split;reflexivity. Qed.
Definition Yes1:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");YgGI]:prog 64.
Lemma YiJy {F} (s t:state 64 F)d v:code s=Yi -> Yn4 s(strlit "d")d ->
evaluate(Seq Yes1(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->
number v((d+YgS)mod YSn).
Proof.
intros C(dv & D & Num)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yes1,s))as[[res|]u]eqn:Step.
- injection E as -> _;exfalso;exact(Yeba _ _ _ _ _ _ Step).
- destruct(Yauf _ _ _ _ _ Step)as(args & p & ls & sh & w & z & A & L & Run & Slots).
cbn[extra.OPT_MMAP eval YgGI]in A;rewrite D in A;injection A as <-.
set(st:=set_var(strlit "m")YdNs s).
pose proof(@YhrZ F st(strlit "d") (strlit "m")d YgS[dv;YdNs]p ls sh w z C)as H.
assert(Out:number w((d+YgS)mod YSn)).
{ apply H;[exists dv;split;[|exact Num]|exists YdNs;split;[|exact YkgV]| |exact L|].
1,2:unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- unfold st;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,D;reflexivity.
- unfold st;exact Run. }
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Slots,FLOOKUP_UPDATE in E.
change((if size_of_sh_with_ctxt(structs u)(shape_of w)<=?32 then(Some(panSem.Return w),empty_locals u)else(Some Error,u))=(Some(panSem.Return v),t))in E.
destruct(size_of_sh_with_ctxt(structs u)(shape_of w)<=?32);[injection E as -> _;exact Out|discriminate E].
Qed.
Theorem YfZ9 {F} (s t:state 64 F)x y v :
code s=Yi -> Yn4 s(strlit "a")x -> Yn4 s(strlit "b")y ->
x<YgS -> y<YgS -> evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v(Y0t x y YgS).
Proof.
intros C X Y Xb Yb E;unfold Y0t;destruct(N.ltb_spec x y)as[Lt|Ge];[|exact(Yeta s t x y v C X Y Ge E)].
cbn[Yh guestFn_fq_sub body]in E.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args & p & ls & sh & cmp & u & last & Args & L & Run & Tail & End).
pose proof(@Yci6 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
rewrite(proj2(N.ltb_lt _ _)Lt)in Tail.
set(mid:=set_var(strlit "lt") (ValWord(YOY true)) (set_locals(locals s)u))in *.
assert(Xm:Yn4 mid(strlit "a")x /\ Yn4 mid(strlit "b")y).
{ unfold mid,Yn4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm & Ym).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs & sub & l & shape & d & z & fin & V & Look & R & Rest & End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@Yhr0 F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in *.
assert(Cst:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:Yn4 st(strlit "d") (Yceh x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(n2w 1)))by(unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If guard Yes1 panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
rewrite <-(YfHy x y YgS Lt Yb Xb ltac:(vm_compute;reflexivity));apply(YiJy st fin _ v Cst Dst).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Rest.
Qed.
End Qcfp.

Module QaDf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import Qa7 Qcfp QaGN QaGO QaFx QadL QaHg.
Lemma YfbH {F} (s t:state 64 F)e exp base i n v :
i<13 -> eval s e=Some(ValWord(base+n2w(32*i))%w) -> eval s exp=Some v -> number v n ->
evaluate(panLang.Store e exp,s)=(None,t) -> YuR t base i n.
Proof.
intros I A V(a & b & c & d & -> & Nn)E;exists a,b,c,d;split;[exact Nn|].
unfold YsR;repeat split;rewrite(YfFe _ _ _ _ _ _ _ _ _ _ I A V E)by(change(dimword 64)with 18446744073709551616;lia).
all:cbn[limb_writes offset_value];repeat match goal with |- context[?x =? ?y]=>destruct(N.eqb_spec x y)end;reflexivity || lia.
Qed.
Theorem Ylqn {F} (s t:state 64 F)x y base shift i :
code s=Yi -> Yn4 s(strlit "ai")x -> Yn4 s(strlit "p")y -> x<YgS -> y<YgS ->
Ya s(strlit "a")base -> Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
shift+i<13 -> evaluate(Yd0x,s)=(None,t) ->
YuR t base(shift+i) (Y0t x y YgS).
Proof.
intros C(av & A & An) (pv & P & Pn)Xb Yb Base Sh Id Bound E.
destruct(Ya3 _ _ _ _ E)as(mid & Sub & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & Store & Inc).
destruct(Yauf _ _ _ _ _ Sub)as(args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_sub,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y0t x y YgS))by
(apply(YfZ9 entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Xb|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaR6=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YcaS;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@Yf6 F _ YgZ YdbI eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(YYL z t);[exact(f_equal fst End)|exact(YfbH mid z YaR6(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem Ylqh {F} (s t:state 64 F)dst src shift i quotient lead top :
code s=Yi -> Ya s(strlit "a")dst -> Ya s(strlit "b")src ->
Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
Yn4 s(strlit "q")quotient -> YuR s src i lead -> YuR s dst(shift+i)top ->
quotient<YgS -> lead<YgS -> top<YgS -> shift+i<13 ->
evaluate(snd YIU,s)=(None,t) ->
YuR t dst(shift+i) (Y0t top(bn_mul quotient lead)YgS).
Proof.
intros C A B Sh I(q & Q & Qn)Lead Top Qb Lb Tb Bound Run.
destruct(YdH _ _ _ _ _ _ Run)as(bi & u & Read & Bind & ->).
set(sb:=set_var(strlit "bi")bi s)in *.
assert(Bi:number bi lead).
{ eapply(Ya5X s Ybpk src i lead bi);[|exact Lead|exact Read].
unfold Ybpk;rewrite(Yud _ _ _ _ _ 32 B I);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof(YeKs sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in *.
destruct(YdH _ _ _ _ _ _ Decl)as(ai & fin & Ai & Write & ->).
set(sa:=set_var(strlit "ai")ai sp)in *.
assert(Local: Ya sp(strlit "a")dst /\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da & Ss & Ii).
assert(Num:number ai top).
{ apply(Ya5X sp YaR6 dst(shift+i)top ai(YcaS sp dst shift i Da Ss Ii));[apply(YYL s);assumption|exact Ai]. }
change(YuR fin dst(shift+i) (Y0t top(bn_mul quotient lead)YgS)).
apply(Ylqn sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact Tb|exact(proj1(YbbQ quotient lead Qb Lb))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.

Definition YPM {F} (s:state 64 F)base :=
forall j,j<13 -> exists x,YuR s base j x /\ x<YgS.
Lemma YkA5 {F} (s t:state 64 F)dst src shift i q :
division_args s dst src shift q -> Ya s(strlit "i") (n2w i) ->
YPM s dst -> YPM s src -> q<YgS -> shift+i<13 -> Yzn dst src ->
evaluate(snd YIU,dec_clock s)=(None,t) -> YPM t dst /\ YPM t src.
Proof.
intros(C & A & B & Sh & Qn)I D S Q Cap Apart E.
destruct(D(shift+i)Cap)as(x & X & Xb);destruct(S i ltac:(lia))as(y & Y & Yb).
pose proof(Ylqh(dec_clock s)t dst src shift i q y x C A B Sh I Qn Y X Q Yb Xb Cap E)as Stored.
pose proof(YcCV(dec_clock s)t dst shift i C A Sh I E)as Frame.
split;intros j J.
- destruct(N.eq_dec j(shift+i))as[->|Diff].
+ exists(Y0t x(bn_mul q y)YgS);split;[exact Stored|].
pose proof(proj1(YbbQ q y Q Yb));unfold Y0t;destruct(N.ltb_spec x(bn_mul q y));lia.
+ destruct(D j J)as(z & Z & Zb);exists z;split;[apply(YatO s);[intros k K;apply Frame,YcOM;lia|exact Z]|exact Zb].
- destruct(S j J)as(z & Z & Zb);exists z;split;[apply(YatO s);[intros k K;apply Frame,Apart;lia|exact Z]|exact Zb].
Qed.
Theorem YkA4 {F} (s t:state 64 F)dst src shift n q ret :
division_args s dst src shift q -> Ya s(strlit "db") (n2w n) ->
YPM s dst -> YPM s src -> q<YgS -> shift+n<13 -> Yzn dst src ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
YPM t dst /\ YPM t src.
Proof.
intros Args Db D S Q Cap Apart E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q /\ YPM u dst /\ YPM u src).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C & A & B & Sh & v & V & Val);unfold P;split;[|auto].
unfold division_args,Yn4,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n -> Ya u(strlit "i") (n2w i) -> P i u -> evaluate(snd YIU,dec_clock u)=(None,v) -> P(i+1)v).
{ intros i u v Active I(Ar & Du & Su)Body;split;[exact(YdbJ _ _ _ _ _ _ Ar Body)|exact(YkA5 u v dst src shift i q Ar I Du Su Q ltac:(lia)Apart Body)]. }
destruct(YcCW n P s t ret ltac:(lia)Db Start Step E)as(last & (_ & Dt & St) & Mem).
split;intros j J;first[destruct(Dt j J)as(x & X & Xb);exists x;split;[exact(YYL last t dst j x Mem X)|exact Xb]|destruct(St j J)as(x & X & Xb);exists x;split;[exact(YYL last t src j x Mem X)|exact Xb]].
Qed.
End QaDf.

Module QYp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Definition YxS {F} (s:state 64 F)base :=
forall j k,j<13 -> k<4 -> let p:=(base+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs s p.







Definition YT8 {F} (s:state 64 F)base cutoff :=
forall j k,cutoff<=j<13 -> k<4 -> YsR s base j k=panSem.Word(n2w 0).
End QYp.

Module QYU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Definition YbtY {F} (s:state 64 F)base j k :=match YsR s base j k with panSem.Word w=>w end.
Definition YbQm {F} (s:state 64 F)base j b : word 64 :=
w2w(get_byte(n2w(b mod 8)) (YbtY s base j(b/8)) (be s)).
Fixpoint sample_bytes(count:nat) (offset:N) (f:N->word 64) :=
match count with O=>[]|S k=>f offset::sample_bytes k(offset+1)f end.
Lemma YkX5 count off f:List.length(sample_bytes count off f)=count.
Proof. revert off;induction count;intros;cbn;auto. Qed.
Lemma Yg0v count off f :
List.forallb(fun w=>bool_decide(w=n2w 0)) (sample_bytes count off f)=true <->
forall b,off<=b<off+N.of_nat count -> f b=n2w 0.
Proof.
revert off;induction count as[|count IH];intros off;[cbn;split;intros;lia || reflexivity|].
cbn[sample_bytes List.forallb];rewrite Bool.andb_true_iff,bool_decide_spec,IH,Nat2N.inj_succ;split.
- intros[H R]b B;destruct(N.eq_dec off b)as[<-|D];[exact H|apply R;lia].
- intro R;split;[apply R;lia|intros;apply R;lia].
Qed.
Lemma Ydt8 {F} (s:state 64 F)base j k : YsR s base j k=panSem.Word(YbtY s base j k).
Proof. unfold YbtY;destruct(YsR s base j k);reflexivity. Qed.
Lemma YiHm(x:word8): (w2w x:word 64)=n2w 0 -> x=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold w2w in E;rewrite w2n_n2w,N.mod_small in E by(pose proof(w2n_lt x);change(w2n x<18446744073709551616);change(w2n x<256)in H;lia).
change(w2n x=0)in E;rewrite <-(n2w_w2n x),E;reflexivity.
Qed.
Lemma YleY {F} (s:state 64 F)base j b :
j<13 -> b<32 -> YxS s base ->
prefix_byte s(base+n2w(32*j+b))%w(YbQm s base j b).
Proof.
intros J B Range;set(k:=b/8);set(lane:=b mod 8).
assert(K:k<4)by(apply N.div_lt_upper_bound;lia).
assert(L:lane<8)by(apply N.mod_lt;lia).
assert(Split:b=8*k+lane)by(exact(N.div_mod b 8 ltac:(discriminate))).
destruct(Range j k J K)as(Align & Domain).
set(p:=(base+n2w(32*j+8*k))%w)in *.
assert(Addr:(base+n2w(32*j+b))%w=(p+n2w lane)%w)by(unfold p;rewrite <-WORD_ADD_ASSOC,word_add_n2w;replace(32*j+8*k+lane)with(32*j+b)by lia;reflexivity).
assert(Aligned:byte_align(p+n2w lane)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact L|change(lane<18446744073709551616);lia]]. }
assert(Low:w2n(p+n2w lane)%w mod 8=lane).
{ apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small lane)by lia;pose proof(w2n_lt p)as Fit;change(w2n p<18446744073709551616)in Fit.
assert(Room:w2n p+lane<18446744073709551616)by lia;rewrite(N.mod_small _ _ Room),N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
exists(get_byte(n2w lane) (YbtY s base j k) (be s));split;[|reflexivity].
rewrite Addr;unfold mem_load_byte;rewrite Aligned.
pose proof(Ydt8 s base j k)as W;change(memory s p=panSem.Word(YbtY s base j k))in W;rewrite W.
destruct(classical_dec _);[|contradiction];f_equal;rewrite <-(get_byte_cycle(p+n2w lane)%w _ _ ltac:(change(8<=64);lia)).
change(dimindex 64/8)with 8;rewrite Low;reflexivity.
Qed.
Definition Yc7K {F} (s:state 64 F)base j:=sample_bytes 32 0(YbQm s base j).
Lemma YkX6 {F} (s:state 64 F)base j : j<13 -> YxS s base ->
YcLI s base(n2w j) (Yc7K s base j).
Proof.
intros J Region;split;[unfold Yc7K;rewrite YkX5;reflexivity|].
assert(Run:forall(count:nat)off,off+N.of_nat count<=32 ->
length_bytes s(Ygh base(n2w j)32) (n2w off) (sample_bytes count off(YbQm s base j))).
{ induction count as[|count IH];intros off Room;[exact Logic.I|];rewrite Nat2N.inj_succ in Room;split.
- unfold Ygh;rewrite word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,(N.mul_comm j 32);apply YleY;try assumption;lia.
- unfold YagL;rewrite word_add_n2w;apply IH;lia. }
apply Run;reflexivity.
Qed.

Definition YXu {F} (s:state 64 F)base j:=forall k,k<4 -> YsR s base j k=panSem.Word(n2w 0).
Lemma Yfpm {F} (s:state 64 F)base j :
(forall b,b<32 -> YbQm s base j b=n2w 0) <-> YXu s base j.
Proof.
split.
- intros Z k K;rewrite Ydt8;f_equal;apply(word_eq_of_get_byte _ _(be s)).
{ split;[change(8<=64);lia|exists 8;reflexivity]. }
intros lane L;change(lane<8)in L;specialize(Z(lane+k*8)ltac:(lia)).
unfold YbQm in Z;rewrite N.Div0.mod_add,N.div_add in Z by discriminate.
rewrite(N.mod_small _ _ L),(N.div_small _ _ L),N.add_0_l in Z.
rewrite get_byte_n2w_0;apply YiHm,Z.
- intros Zero b B;assert(K:b/8<4)by(apply N.div_lt_upper_bound;lia).
specialize(Zero _ K);rewrite Ydt8 in Zero;injection Zero as Z;unfold YbQm;rewrite Z,get_byte_n2w_0;reflexivity.
Qed.
Lemma YkX4 {F} (s:state 64 F)base j :
Yait(Yc7K s base j)=if decide(YXu s base j)then n2w 1 else n2w 0.
Proof.
unfold Yait,Yc7K;destruct(List.forallb _ _)eqn:All;destruct(decide _)as[Z|NZ];try reflexivity.
- exfalso;apply NZ,Yfpm;intros b B;apply(proj1(Yg0v 32 0(YbQm s base j))All);change(0<=b<32);lia.
- assert(Good:List.forallb(fun w:word 64=>bool_decide(w=n2w 0)) (sample_bytes 32 0(YbQm s base j))=true).
{ apply Yg0v;intros b B;apply(proj2(Yfpm s base j)Z);exact(proj2 B). }
congruence.
Qed.
Lemma YcZp {F} (s:state 64 F)base j x : YuR s base j x ->
(YXu s base j <-> x=0).
Proof.
intros(a & b & c & d & Nn & A & B & C & D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;subst x;reflexivity.
- intros ->;pose proof(Yd6F a b c d Nn)as Dig;injection Dig as -> -> -> ->.
intros k K;assert(k=0 \/ k=1 \/ k=2 \/ k=3)by lia;destruct H as[->|[->|[->| ->]]];assumption.
Qed.
End QYU.

Module QYg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Fixpoint descending_samples {F} (s:state 64 F)base(n:nat) :=
match n with O=>[]|S k=>Yc7K s base(N.of_nat k)::descending_samples s base k end.
Fixpoint highest_slot {F} (s:state 64 F)base(n:nat) : option N :=
match n with O=>None|S k=>if decide(YXu s base(N.of_nat k))then highest_slot s base k else Some(N.of_nat k)end.
Lemma YgGh k : (n2w(N.of_nat(S k))-n2w 1:word 64)%w=n2w(N.of_nat k).
Proof. rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat k))with(N.of_nat k+1)by lia;rewrite <-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YirJ {F} (s:state 64 F)base n : YxS s base -> N.of_nat n<=13 ->
coefficient_view s base(n2w(N.of_nat n)) (descending_samples s base n).
Proof.
intros A;induction n as[|k IH];intro B;[exact Logic.I|];cbn[descending_samples coefficient_view];rewrite YgGh;rewrite Nat2N.inj_succ in B.
split;[apply YkX6;assumption || lia|apply IH;lia].
Qed.
Lemma YiNh {F} (s:state 64 F)base n :
first_nonzero(n2w(N.of_nat n)) (descending_samples s base n)=option_map n2w(highest_slot s base n).
Proof.
induction n as[|k IH];[reflexivity|];cbn[descending_samples highest_slot first_nonzero];rewrite YgGh,YkX4.
destruct(decide(YXu s base(N.of_nat k)));[exact IH|reflexivity].
Qed.
Lemma Yeyu {F} (s:state 64 F)base n :
match highest_slot s base n with
| Some d=>d<N.of_nat n /\ ~YXu s base d /\ forall j,d<j<N.of_nat n -> YXu s base j
| None=>forall j,j<N.of_nat n -> YXu s base j end.
Proof.
induction n as[|k IH];[cbn;intros;lia|];cbn[highest_slot];rewrite Nat2N.inj_succ.
destruct(decide(YXu s base(N.of_nat k)))as[Z|NZ].
- destruct(highest_slot s base k)as[d|];[destruct IH as(B & H & High);split;[lia|split;[exact H|]]|];
intros j J;destruct(N.eq_dec j(N.of_nat k))as[->|D];try exact Z;first[apply High;lia|apply IH;lia].
- split;[lia|split;[exact NZ|intros;lia]].
Qed.
Theorem Ydwa {F} (s t:state 64 F)base v :
code s=Yi -> Ya s(strlit "a")base -> Ya s(strlit "n") (n2w 13) ->
YxS s base -> evaluate(Yh guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
(v=ValWord(n2w 0-n2w 1)%w /\ YT8 s base 0) \/
exists d,d<13 /\ v=ValWord(n2w d) /\ ~YXu s base d /\ YT8 s base(d+1).
Proof.
intros C A Nn Access E;pose proof(YiPt s t base(n2w 13) (descending_samples s base 13)v C A Nn ltac:(reflexivity)
(YirJ s base 13 Access ltac:(reflexivity))E)as Eq.
change(n2w 13:word 64)with(n2w(N.of_nat 13):word 64)in Eq;rewrite YiNh in Eq.
pose proof(Yeyu s base 13)as Spec;destruct(highest_slot s base 13)as[d|];cbn[option_map Yem4]in Eq.
- destruct Spec as(B & H & High);right;exists d;split;[exact B|split;[exact Eq|split;[exact H|]]].
intros j k J K;apply High;lia.
- left;split;[exact Eq|intros j k J K;apply Spec;lia].
Qed.
End QYg.

Module QYq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Lemma Ygxf {F} (s t:state 64 F)dst src shift n q ret addr :
division_args s dst src shift q -> Ya s(strlit "db") (n2w n) -> shift+n<13 ->
(forall j,j<13 -> YaCK dst addr j) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> memory t addr=memory s addr.
Proof.
intros Args Db Cap Out E.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift q /\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ destruct Args as(C & A & B & Sh & v & V & Val);split;[|reflexivity].
unfold division_args,Yn4,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n -> Ya u(strlit "i") (n2w i) -> P i u -> evaluate(snd YIU,dec_clock u)=(None,v) -> P(i+1)v).
{ intros i u v Active I(Ar & Mem)Body;split;[exact(YdbJ _ _ _ _ _ _ Ar Body)|].
destruct Ar as(C & A & B & S & Q);rewrite <-Mem;exact(YcCV(dec_clock u)v dst shift i C A S I Body addr(Out(shift+i)ltac:(lia))). }
destruct(YcCW n P s t ret ltac:(lia)Db Start Step E)as(last & (_ & Cell) & Mem);rewrite Mem;exact Cell.
Qed.
Definition YbdH(key:mlstring):=panLang.Call(Some(Some(Local,strlit "d0"),None)) (strlit "fq_poly_deg") [Var Local key;panLang.Const(n2w 13)]:prog 64.
Definition YcqJ {F} (s:state 64 F)base(v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w /\ YT8 s base 0) \/
exists d,d<13 /\ v=ValWord(n2w d) /\ ~YXu s base d /\ YT8 s base(d+1).
Lemma YcHR {F} (s t:state 64 F)key base :
code s=Yi -> Ya s key base -> YxS s base ->
evaluate(YbdH key,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\ memory t=memory s /\ YcqJ s base v.
Proof.
intros C Ptr Access E.
destruct(Yauf _ _ _ _ _ E)as(vs & p & ls & sh & v & z & Args & Look & Callee & Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exists v;split;[exact Loc|split].
- exact(f_equal fst(@YRz F(arithmetic_function 2) (YsA 2) (YbdH key)ltac:(vm_compute;reflexivity)s t _ C E)).
- lazymatch type of Callee with evaluate(_,?entry)=_=>exact(Ydwa entry z base v C eq_refl eq_refl Access Callee)end.
Qed.
Definition Yb6v:=panLang.Call(Some(None,None)) (strlit "fq_poly_submul")
[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]:prog 64.
Lemma Yd0w {F} (s t:state 64 F)dst src d n q :
code s=Yi -> Ya s(strlit "r0")dst -> Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) -> n<=d ->
Yn4 s(strlit "cf")q -> evaluate(Yb6v,s)=(None,t) ->
exists(entry final:state 64 F)ret,division_args entry dst src(d-n)q /\ Ya entry(strlit "db") (n2w n) /\
memory entry=memory s /\ evaluate(Yh guestFn_fq_poly_submul,entry)=(Some(panSem.Return ret),final) /\
memory t=memory final /\ locals t=locals s.
Proof.
intros C D S D0 D1 Le(v & V & Num)Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & ret & z & Args & Look & E & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D,S,V,D0,D1 in Args;injection Args as <-.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(Decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",YgM);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?entry)=_=>exists entry,z,ret end;split;[|split;[reflexivity|auto]].
unfold division_args;split;[exact C|split;[reflexivity|split;[reflexivity|split;[|exists v;split;[reflexivity|exact Num]]]]].
change(Some(@ValWord 64(n2w d-n2w n)%w)=Some(ValWord(n2w(d-n))));rewrite Sub;reflexivity.
Qed.

Definition division_tail:=Seq Yb6v(YbdH(strlit "r0")).
Definition YXm {F} (s:state 64 F)base limit(v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w /\ YT8 s base 0) \/
exists j,j<limit /\ v=ValWord(n2w j) /\ ~YXu s base j /\ YT8 s base(j+1).
Lemma Ygq0 {F} (s t:state 64 F)base d v : memory t=memory s ->
YT8 s base d -> YcqJ s base v -> YXm t base d v.
Proof.
intros Mem Z H;unfold YcqJ,YXm,YXu,YT8,YsR in *;rewrite Mem.
destruct H as[Neg|(j & J & Eq & NZ & High)];[left;exact Neg|right;exists j;repeat split;try assumption].
destruct(N.lt_ge_cases j d);[assumption|exfalso;apply NZ;intros;apply Z;lia].
Qed.
Lemma YixP {F} (s t:state 64 F)dst src d n q lead top :
code s=Yi -> Ya s(strlit "r0")dst -> Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) -> n<=d<13 ->
Yn4 s(strlit "cf")q -> YuR s src n lead -> YuR s dst d top ->
YPM s dst -> YPM s src -> Yzn dst src -> YxS s dst ->
q<YgS -> lead<YgS -> bn_mul q lead=top -> YT8 s dst(d+1) ->
evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\ YXm t dst d v /\
YPM t dst /\ YPM t src /\ YuR t src n lead.
Proof.
intros C D S D0 D1 Bound Qn Lead Top Rd Rs Apart Access Q L Product High E.
destruct(Ya3 _ _ _ _ E)as(u & Sub & Deg).
destruct(Yd0w s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent & fin & ret & Args & Db & Me & R & Mu & Loc).
assert(Sum:d-n+n=d)by lia.
assert(Re:forall base,YPM s base -> YPM ent base).
{ intros base Arr j J;destruct(Arr j J)as(x & X & Xb);exists x;split;[apply(YYL s);assumption|exact Xb]. }
destruct(YkA4 ent fin dst src(d-n)n q ret Args Db(Re _ Rd) (Re _ Rs)Q ltac:(lia)Apart R)as(Td & Ts).
assert(TL:YuR fin src n lead).
{ apply(YatO ent);[|apply(YYL s);assumption].
intros k K;apply(Ygxf ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros j J;apply Apart;lia|exact R]. }
assert(Lead':YuR ent src n lead)by(apply(YYL s);assumption).
assert(Top':YuR ent dst(d-n+n)top)by(rewrite Sum;apply(YYL s);assumption).
destruct(Ylqk ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q L Product R)as[Zero Rest];rewrite Sum in Zero,Rest.
assert(Zu:YT8 u dst d).
{ intros j k J K;unfold YsR;rewrite Mu;change(YsR fin dst j k=panSem.Word(n2w 0)).
destruct(N.eq_dec j d)as[->|Diff];[apply Zero,K|rewrite Rest by lia;unfold YsR;rewrite Me;apply High;lia]. }
assert(Au:YxS u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YxS in *;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YcHR u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v & Slots & Mt & Know).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[exact(Ygq0 u t dst d v Mt Zu Know)|]].
assert(Mem:memory t=memory fin)by(rewrite Mt,Mu;reflexivity).
split;[|split];try exact(YYL fin t src n lead Mem TL).
all:intros j J;first[destruct(Td j J)as(x & X & Xb);exists x;split;[exact(YYL fin t dst j x Mem X)|exact Xb]|destruct(Ts j J)as(x & X & Xb);exists x;split;[exact(YYL fin t src j x Mem X)|exact Xb]].
Qed.
End QYq.

Module QYr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Definition Yfez:=panLang.Load YgM(indexed_address(strlit "r0")(strlit "d0")32).
Definition Ydr0:exp 64:=Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")].
Definition YaDj:exp 64:=Op Add[Var Local(strlit "q");Panop Mul[Ydr0;panLang.Const(n2w 32)]].
Definition division_iteration:=Dec(strlit "top")YgM Yfez
(DecCall(strlit "cf")YgM(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")]
(Seq(panLang.Store YaDj(Var Local(strlit "cf")))division_tail)).
Fixpoint first_while(p:prog 64):option(prog 64):=
match p with While _ _=>Some p | Dec _ _ _ b|DecCall _ _ _ _ b=>first_while b
| Seq a b|If _ a b=>match first_while a with Some x=>Some x|None=>first_while b end|_=>None end.
Definition YO4:exp 64:=Cmp NotLess(Var Local(strlit "d0")) (Var Local(strlit "d1")).


Definition YaZG {F} (s t:state 64 F)base :=
forall j k,j<13 -> k<4 -> YsR t base j k=YsR s base j k.
Lemma YbNF {F} (s t:state 64 F)base : YaZG s t base -> YPM s base -> YPM t base.
Proof. intros Same Arr j J;destruct(Arr j J)as(x & X & Xb);exists x;split;[apply(YatO s);[intros;apply Same;assumption|exact X]|exact Xb]. Qed.
Lemma YdfQ {F} (s t:state 64 F)base d : YaZG s t base -> YT8 s base d -> YT8 t base d.
Proof. intros Same Z j k J K;rewrite Same by lia;apply Z;assumption. Qed.
Lemma YeVp {F} (s t:state 64 F)qbase d n cf x :
Ya s(strlit "q")qbase -> Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) ->
n<=d<13 -> FLOOKUP(locals s)(strlit "cf")=Some cf -> number cf x ->
evaluate(panLang.Store YaDj(Var Local(strlit "cf")),s)=(None,t) ->
forall base,Yzn qbase base -> YaZG s t base.
Proof.
intros Q D Nn Bound V(a & b & c & e & -> & Num)Store base Apart j k J K.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaDj=Some(ValWord(qbase+n2w(32*(d-n)))%w)).
{ cbn[YaDj Ydr0 eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qbase+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qbase+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
unfold YsR;set(addr:=(base+n2w(32*j+8*k))%w).
rewrite(Ycb2 s t YaDj(Var Local(strlit "cf"))qbase _ a b c e At V Store addr).
assert(Out:YaCK qbase addr(d-n))by(apply Apart;lia).
cbn[limb_writes written_value];assert(O0:addr<>(qbase+n2w(32*(d-n)))%w)by(specialize(Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert(O1:=Out 1 ltac:(lia));assert(O2:=Out 2 ltac:(lia));assert(O3:=Out 3 ltac:(lia)).
change(8*1)with 8 in O1;change(8*2)with 16 in O2;change(8*3)with 24 in O3.
repeat rewrite <-N.add_assoc;repeat match goal with |- context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end;reflexivity.
Qed.

Theorem YixG {F} (s t:state 64 F)dst src qbase d n lead inverse :
code s=Yi -> Ya s(strlit "r0")dst -> Ya s(strlit "r1")src ->
Ya s(strlit "q")qbase -> Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse -> YamW lead inverse ->
n<=d<13 -> YuR s src n lead -> lead<YgS -> YPM s dst -> YPM s src ->
Yzn dst src -> Yzn qbase dst -> Yzn qbase src ->
YxS s dst -> YT8 s dst(d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ YXm t dst d v /\
YPM t dst /\ YPM t src /\ YuR t src n lead.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Lb Rd Rs Apart Qd Qs Access High E.
destruct(Rd d(proj2 Bound))as(top & Top & Tb).
destruct(YiPu lead inverse top Inv Tb Lb)as(x & X & Xb & Cancel).
destruct(YdH _ _ _ _ _ _ E)as(tv & u & Read & Bind & ->).
assert(Tn:number tv top).
{ apply(Ya5X s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yud _ _ _ _ _ 32 D D0);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in *.
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as <-.
pose proof(YeKs st z top x p ls sh cf tv inverse Tn X Tb Xb C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & End).
assert(Inputs:Ya sc(strlit "q")qbase /\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc & Dc & Nc & Fc).
assert(Same:forall base,Yzn qbase base -> YaZG s mid base).
{ intros base Ab j k J K;rewrite(YeVp sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold YsR;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaJ.Ybi _ _ _ _ Store)as(Lm & Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YxS mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm & _);destruct(evaluate_invariants _ _ _ _ Store)as(Ds & _).
unfold YxS in *;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst /\ Ya mid(strlit "r1")src /\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ Yn4 mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,Yn4;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md & Ms & M0 & M1 & Mn).
destruct(YixP mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn
(YatO s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead)
(YatO s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)
(YbNF s mid dst(Same dst Qd)Rd) (YbNF s mid src(Same src Qs)Rs)Apart Ac
(proj1(YbbQ top x Tb Xb))Lb Cancel(YdfQ s mid dst(d+1) (Same dst Qd)High)End)as(v & Loc & Cert & DA & SA & Lead').
exists v;split;[|exact(conj Cert(conj DA(conj SA Lead')))].
cbn[YcP set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End QYr.
