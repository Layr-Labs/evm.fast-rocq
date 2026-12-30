From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0011 ProofBatch0016 ProofBatch0014 ProofBatch0012 ProofBatch0008 ProofBatch0007 ProofBatch0003 ProofBatch0023 ProofBatch0009 ProofBatch0010 ProofBatch0025 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0015 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0019 ProofBatch0027 ProofBatch0026 ProofBatch0020 ProofBatch0013 ProofBatch0030 ProofBatch0028 ProofBatch0034 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics Require ast.
From InitE.InitE Require SourceSemantics Parameters.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.

Module QcS5.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbMN QcS4.
Definition Ydxc {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,
n<13 /\YamW lead inv /\Yzn a b /\Yzn qb a /\Yzn qb b /\
YaHt s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\YXm s a 13 v /\
Ya s(strlit "s0")x /\Ya s(strlit "s1")y /\Ya s(strlit "tmp")tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\YJy tmp a.
Definition Ydw5 {F} (s:state 64 F)n:=exists a b qb x y tmp lead v,
mapped s /\Ya s(strlit "r0")a /\Ya s(strlit "r1")b /\Ya s(strlit "q")qb /\
Ya s(strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\YXm s a 13 v /\
n<13 /\0<lead /\YuR s b n lead /\
YxS s a /\Yzn a b /\Yzn qb a /\Yzn qb b /\
Ya s(strlit "s0")x /\Ya s(strlit "s1")y /\Ya s(strlit "tmp")tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\YJy tmp a.
Lemma YiTr {F} (s u:state 64 F)n:
Ydw5 s n ->caller_path Yad2 YJr u Ycxv s ->Ydxc u n.
Proof.
intros(a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep)Path.
unfold Ycxv in Path;inversion Path;subst.
unfold YeBT in H7;inversion H7;subst.
pose proof(Ygno _ _ _ _ _ H14 eq_refl)as Same;subst u.
assert(Num:number v0 lead).
{ apply(Ya5X s(indexed_address(strlit "r1")(strlit "d1")32)b n lead v0);[rewrite(Yud _ _ _ _ _ 32 B D1);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
pose proof(proj1 M)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=Some([(strlit "a",YgM)],(Yh guestFn_fq_inv,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s))with(code s)in Look;rewrite Code,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set(entry:=st)in H11 end.
assert(Answer:YamW lead v1)by(apply(YfZ5 entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s)by(exact(f_equal fst(@YRz F _(YsA 9)_ inverse_data entry mid _ Code H11))).
set(u:=set_var(strlit "linv")v1(set_locals(locals(set_var(strlit "lead")v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u)by exact(YP _ _ _ _ H11(M:mapped entry)).
assert(Cells:forall base,YaZG s u base).
{ intros base j k J K;unfold YsR;change(memory u)with(memory mid);rewrite Mem;reflexivity. }
assert(Degree':YXm u a 13 v).
{ unfold YXm,YT8,YXu,YsR in Degree|-*;change(memory u)with(memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold YaHt;split;[exact UM|];unfold Ya;repeat first[solve[unfold YxS;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact(YYL s u b n lead Mem Slot)|apply(YbNF s u _(Cells _));assumption|unfold YxS in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold Ya;repeat first[split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End QcS5.

Module QbRE.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import QcS5 QbMN Qbte.
Lemma YiTg {F} (s t:state 64 F)n:
Ydw5 s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\YJy qb a /\YJy qb b) ->
evaluate(YcLv,s)=(None,t) ->Ydw5 t n.
Proof.
intros(a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep)Layout E.
destruct(Layout a b qb A B Q)as(Align & Room & Br & Sa & Sb).
destruct(YgKq _ _ qb(proj1 M)Q Align Room E)as(Loc & Cells).
pose proof(Cells a Ar Sa)as Ca;pose proof(Cells b Br Sb)as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(YP _ _ _ _ E M)|].
unfold Ya in *;rewrite Loc.
repeat first[assumption|exact(Ydq9 s t a 13 v ltac:(lia)Ca Degree)|exact(YatO s t b n lead(fun k K=>Cb n k N K)Slot)|
solve[unfold YxS;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma YiTf {F} (s u:state 64 F)n:Ydw5 s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\YJy qb a /\YJy qb b) ->
caller_path Yad2 YJr u YbWe s ->Ydxc u n.
Proof.
intros Data Layout Path;unfold YbWe in Path;inversion Path;subst.
eapply YiTr;[eapply YiTg;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition YbrZ {F} (s:state 64 F):=exists a b qb x y tmp,
Ya s(strlit "r0")a /\Ya s(strlit "r1")b /\Ya s(strlit "q")qb /\
Ya s(strlit "s0")x /\Ya s(strlit "s1")y /\Ya s(strlit "tmp")tmp /\
YxS s a /\YxS s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\YJy qb a /\YJy qb b /\YJy a b /\YJy tmp a.
Local Opaque YDj YJr YbWe YbX6 Yi evaluate.
Theorem Ydxb {F} (s u:state 64 F):
mapped s ->YbrZ s ->caller_path Yad2 YJr u YDj s ->
exists n,Ydxc u n.
Proof.
intros M(a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep)Path.
rewrite pass_scan_shape in Path.
destruct(YdIh _ _ _ _ _ b M B Ab Path)as(d1 & s1 & Guard & Deg1 & Mem1 & Dom1 & Loc1 & M1).
destruct(YewN _ _ Guard)as(G & Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1)by(rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as[[Zero _]|(n & Small & -> & NZ & _)].
{ rewrite Zero in Have1;contradiction(YewO _ _ Have1 G). }
assert(A1:Ya s1(strlit "r0")a)by(unfold Ya;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:YxS s1 a)by(unfold YxS;rewrite Dom1;exact Aa).
destruct(YdIh _ _ _ _ _ a M1 A1 Ac1 Tail)as(v & st & Rest & Degree & Mem & Dom & Loc & Map).
assert(Data:memory st=memory s)by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:Ya st(strlit "q")qb)by(unfold Ya;rewrite Keys by discriminate;exact Q).
assert(Ast:Ya st(strlit "r0")a)by(unfold Ya;rewrite Keys by discriminate;exact A).
assert(Bst:Ya st(strlit "r1")b)by(unfold Ya;rewrite Keys by discriminate;exact B).
exists n;eapply YiTf;[| |exact Rest].
- destruct(YcfJ s b n)as(lead & Slot).
assert(Pos:0<lead)by(destruct(N.eq_dec lead 0);[exfalso;exact(NZ(proj2(YcZp _ _ _ _ Slot)e))|lia]).
assert(Cells:forall base,YaZG s st base)by(intros base j k J K;unfold YsR;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(Ydq9 s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold YsR;rewrite Mem;reflexivity))Degree)|].
assert(Access:YxS st a)by(unfold YxS;rewrite Dom,Dom1;exact Aa).
repeat first[assumption|exact(YYL s st b n lead Data Slot)|
solve[apply Yea1;unfold YJy in *;lia]|solve[unfold Ya;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold Ya in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End QbRE.

Module QcS6.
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
Import QaDf QbvK Qbtf QbqG.
Import QcBJ QaER.
Import Logic.Classical_Pred_Type.
Import QbBZ.
Theorem YlUu {F} (s t:state 64 F)dst src shift n ret :
division_args s dst src shift 0 -> Ya s(strlit "db") (n2w n) -> shift+n<13 ->
(forall i,i<=n ->exists a b,YuR s src i a /\ YuR s dst(shift+i)b) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift 0 /\ memory u=memory s).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ split;[|reflexivity];destruct Args as(C & A & B & Sh & v & V & Val).
unfold division_args,Yn4,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n -> Ya u(strlit "i") (n2w i) -> P i u ->
evaluate(snd YIU,dec_clock u)=(None,v) -> P(i+1)v).
{ intros i u v Active I[Ar Mem]Body;split;[exact(YdbJ _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active)as(a & b & Src & Dst).
transitivity(memory u);[|exact Mem].
exact(YlUv(dec_clock u)v dst src shift i a b Ar I
(YYL s(dec_clock u)src i a Mem Src) (YYL s(dec_clock u)dst(shift+i)b Mem Dst)ltac:(lia)Body). }
destruct(YcCW n P s t ret ltac:(lia)Db Start Step Run)as(last & [_ Preserved] & End).
exact(eq_trans End Preserved).
Qed.
End QcS6.

Module Qdih.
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
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Import Qb1D.
Import Qcpz QaxK QbRo Qb3 Qay QaH Qdx QQ.
Import QbMN QcS6.
Lemma YlT0 {F} (s t:state 64 F)dst src d n:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->
Yn4 s(strlit "cf")0 -> YxS s dst ->
~YXu s dst d -> YT8 s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->
memory t=memory s /\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(Ya3 _ _ _ _ End)as(u & Sub & Deg).
destruct(Yd0w s u dst src d n 0 C D S D0 D1(proj1 Bounds)Q Sub)as(ent & fin & ret & Args & Db & Me & R & Mu & Loc).
assert(P:memory fin=memory ent).
{ apply(YlUu ent fin dst src(d-n)n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(YcfJ ent src j)as[a A];destruct(YcfJ ent dst(d-n+j))as[b B];exists a,b;auto. }
assert(M:memory u=memory s)by(rewrite Mu,P,Me;reflexivity).
assert(Au:YxS u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YxS in *;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YcHR u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v & Slots & Mt & Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(YcfJ s dst d)as[x X];assert(Xu:YuR u dst d x)by(apply(YYL s);assumption).
assert(HighU:YT8 u dst(d+1))by(unfold YT8,YsR in *;rewrite M;exact High).
destruct(Yg1H u t dst d v x(proj2 Bounds)Xu HighU Know Mt)as[[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(YcZp s dst d x X)Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qdih.

Module QcS7.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qag Qcv.
Open Scope N_scope.
Import Qac.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition YcHr {F} (p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition YhBX {F} f:=forall(vs:list(v 64))pc ls sh,lookup_code Yi f vs=Some(pc,(ls,sh)) ->@YcHr F pc.
Definition Yfqb {F} allow:=forall f,allow f=true ->@YhBX F f.
Definition Yeay(p:prog 64):=match p with
|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate Yi.
Lemma YhEH {F} p:Yeay p=true ->@YcHr F p.
Proof.
destruct p;intro H;cbn[Yeay]in H;try discriminate H;
try match type of H with(match ?k with Local=>_ | Global=>_ end)=_=>destruct k;try discriminate H end;
intros s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat first[solve[injection E as <- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check(allow:mlstring->bool) (p:prog 64) :=
match p with
| panLang.Primitive _ _ _=>true
| panLang.Call(Some(None,None))f _|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
| Seq p q | If _ p q=>ambient_check allow p && ambient_check allow q
| Dec _ _ _ p|While _ p=>ambient_check allow p
| DecCall _ _ f _ p=>allow f && ambient_check allow p
| _=>Yeay p end.
Lemma Yfqa {F} allow(env:@Yfqb F allow)p :
ambient_check allow p=true -> @YcHr F p.
Proof.
induction p;try solve[apply YhEH].
all:cbn[ambient_check];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp A(set_locals _ st)_ _ C B).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:B;pose proof(IHp1 P _ _ _ C B)as D;destruct o;[injection E as <- <-;exact D|].
rewrite(IHp2 Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 P _ _ _ C E)|exact(IHp2 Q _ _ _ C E)].
- exact(@YcdL F _ ambient _ _(IHp A)_ _ _ C E).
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
Fixpoint ambient_routine(depth:nat)name :=
match depth with O=>false|S k=> match FLOOKUP Yi name with
|Some(_,(p,_))=>ambient_check(ambient_routine k)p|None=>false end end.
Theorem YhBZ {F} k : @Yfqb F(ambient_routine k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[ambient_routine]in Safe.
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exact(Yfqa _ IH _ Safe).
Qed.
Import QYr.
Lemma Yixv {F}:@YcHr F division_iteration.
Proof. apply(Yfqa _(YhBZ 10));vm_compute;reflexivity. Qed.
End QcS7.

Module Qdii.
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
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Import Qb1D.
Import Qcpz QaxK QbRo Qb3 Qay QaH Qdx QQ.
Import QbMN QcS6.
Import QmM QcS7.
Lemma YlUj {F} (s t:state 64 F)qb d n cf:
Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->
n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->
evaluate(panLang.Store YaDj(Var Local(strlit "cf")),s)=(None,t) ->
YuR t qb(d-n)0 /\ (YXu s qb(d-n) -> memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaDj=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn[YaDj Ydr0 eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(YfbH s t YaDj(Var Local(strlit "cf"))qb(d-n)0 cf ltac:(lia)At V Num Store)|intro Empty].
destruct Num as(a & b & c & e & -> & Val);pose proof(Yd6F a b c e Val)as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(Ycb2 s t YaDj(Var Local(strlit "cf"))qb _ _ _ _ _ At V Store addr).
set(slot:=d-n)in *;cbn[limb_writes written_value];repeat rewrite <-N.add_assoc.
pose proof(Empty 0 ltac:(lia))as A;pose proof(Empty 1 ltac:(lia))as B;pose proof(Empty 2 ltac:(lia))as C;pose proof(Empty 3 ltac:(lia))as H.
unfold YsR in A,B,C,H;rewrite N.add_0_r in A;change(8*1)with 8 in B;change(8*2)with 16 in C;change(8*3)with 24 in H.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma YhBY {F} p(s t:state 64 F):@YcHr F p ->code s=Yi ->
evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run)as Ambient;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & Sh & Be & E & Base & Struct & Code & _).
destruct s,t;unfold ambient in Ambient;cbn in *;injection Ambient;intros;subst;reflexivity.
Qed.
End Qdii.

Module Qdij.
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
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import Qb1D QbMN Qdih Qdii QmM QcS7.
Theorem Ylja {F} (s t:state 64 F)dst src qb d n lead top inverse:
Ybzt s dst src qb d n lead top inverse ->n<=d<13 ->YamW lead inverse ->
Yzn qb dst ->Yadn top=top ->top<>0 ->
evaluate(division_iteration,s)=(None,t) ->
YXu t qb(d-n) /\ (YXu s qb(d-n) ->t=set_clock(clock t)s).
Proof.
intros(C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High)Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<YAi)by(destruct Lead as(a & b & c & e & <- & _);exact(Yaj6[a;b;c;e])).
assert(T:top<YAi)by(destruct Top as(a & b & c & e & <- & _);exact(Yaj6[a;b;c;e])).
destruct(YgcR lead top inverse Inv T L)as(x & X & Xb & Cancel & Stuck);rewrite Fixed in Stuck.
destruct(YdH _ _ _ _ _ _ E)as(tv & u & Read & Bind & ->).
assert(Tn:number tv top).
{ apply(Ya5X s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yud _ _ _ _ _ 32 D D0);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in *.
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as <-.
pose proof(YeKy st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & End).
assert(Inputs:Ya sc(strlit "q")qb /\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc & Dc & Nc & Fc).
assert(Saved:=YlUj sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite <-Stuck;exact Cf)Store).
assert(Same:forall base,Yzn qb base -> YaZG s mid base).
{ intros base Ab j k J K;rewrite(YeVp sc mid qb d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold YsR;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaJ.Ybi _ _ _ _ Store)as(Lm & Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YxS mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm & _);destruct(evaluate_invariants _ _ _ _ Store)as(Ds & _).
unfold YxS in *;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst /\ Ya mid(strlit "r1")src /\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ Yn4 mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,Yn4;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md & Ms & M0 & M1 & Mn).

assert(Mn0:Yn4 mid(strlit "cf")0)by(rewrite <-Stuck;exact Mn).
assert(Tmid:YuR mid dst d top)by(exact(YatO s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)).
destruct(YlT0 mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac
ltac:(intro Z;apply NZ;apply(YcZp mid dst d top Tmid);exact Z)
(YdfQ s mid dst(d+1) (Same dst Qd)High)End)as[SameMem SameLoc].
destruct Saved as[Cleared Id];split.
- apply(proj2(YcZp _ _ _ _(YYL mid fin qb(d-n)0 SameMem Cleared)));reflexivity.
- intro Empty;apply(YhBY division_iteration s _ Yixv C Original).
+ apply(YcED(strlit "top")tv);apply(YcED(strlit "cf")cf);rewrite SameLoc,Lm;reflexivity.
+ change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold YXu,YsR in *;cbn[sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
End Qdij.

Module QcS8.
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
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Import QbMN Qb1D Qdij Qb3 Qay QaH Qdx QQ QfX QbRo QaxK.
Lemma YixN {F} (s u t:state 64 F)flag r:
eval s YO4=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->
evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While YO4 division_iteration,s)=(r,t) ->
evaluate(While YO4 division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:L;[apply N.eqb_eq in L;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma YfRC {F} (s u:state 64 F)dst src qb n lead inverse:
YaHt s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->
YuR u src n lead ->YaHt u dst src qb n lead inverse.
Proof.
intros(M & D & S & Q & D1 & Linv & L & Access)Run Lu;unfold YaHt;split;[exact(YP _ _ _ _ Run M)|].
repeat match goal with |- Ya _ ?key _ /\ _=>split;[unfold Ya;rewrite(Ybl key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybl(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YxS in *;rewrite Dom;exact Access.
Qed.
Definition YixL {F} (s:state 64 F)dst qb n fuel:=
(exists j,YbFU s dst j /\fuel=j+2) \/
exists d top,n<=d<13 /\Ya s(strlit "d0")(n2w d) /\YT8 s dst(d+1) /\
YuR s dst d top /\Yadn top=top /\top<>0 /\
(fuel=2 \/ (fuel=1 /\YXu s qb(d-n))).
Lemma YiTk {F} (s:state 64 F)dst src qb n lead inverse fuel body:
(forall st:state 64 F,mapped st -> Ya st(strlit "d1") (n2w n) -> Qdx.YbV st division_iteration body) ->
n<13 ->YamW lead inverse ->Yzn dst src ->Yzn qb dst ->Yzn qb src ->
YaHt s dst src qb n lead inverse ->YbFU s dst fuel ->
Qdx.YbV s(While YO4 division_iteration)
(let g:=YI(While YO4 division_iteration)in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun(u:state 64 F)j=>YaHt u dst src qb n lead inverse /\YixL u dst qb n j /\evaluate(While YO4 division_iteration,u)=(r,t)).
assert(Max:fuel<=13)by(destruct Index as[[-> _]|(d & D & -> & _)];lia).
eapply N.le_trans with(m:=YI(While YO4 division_iteration)+(YI(While YO4 division_iteration)+body)*(fuel+2)).
2:{ set(g:=YI(While YO4 division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(YnI YI YO4 division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u(Ctx & Phase & Loop)G NZ Cl Run Nt.
destruct Ctx as(M & D & S & Q & D1 & Linv & L & Acc).
assert(Ctx:YaHt st dst src qb n lead inverse)by(unfold YaHt;repeat first[assumption|split]).
split;[intros h H;exact(Paid(dec_clock st)M D1 res u h Run Nt H)|].
assert(Pos:0<j)by(destruct Phase as[(i & _ & ->)|(d & a & _ & _ & _ & _ & _ & _ & [->|[-> _]])];lia).
destruct res as[res|];[destruct res;try exact Pos;exfalso;exact(Yih division_iteration eq_refl(dec_clock st)u _ Run)|].
pose proof(YixN st u t flag r G NZ Cl Run Loop)as Again.
destruct Phase as[(i & Index' & ->)|(d & top & Bound & D0 & High & Top & Fixed & Nonzero & Reserve)].
- destruct(YixC st dst i n flag Ncap Index' D1 G NZ)as(d & Bound & -> & D0 & High).
destruct(YcfJ st dst d)as(top & Top).
destruct(Ydw7(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as(v & Value & Lu & Tu & Hu & Cases & _).
pose proof(YfRC st u dst src qb n lead inverse Ctx Run Lu)as Stay.
destruct Cases as[[Z Cert]|[Ne ->]].
+ destruct Cert as[(-> & _)|(nd & Less & -> & _ & Above)].
* exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
* exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+ exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(Yadn top);repeat first[assumption|exact(Yghc top)|left;reflexivity|split]|exact Again]]].
- assert(Context:Ybzt(dec_clock st)dst src qb d n lead top inverse)by(unfold Ybzt;repeat first[assumption|exact(proj1 M)|split]).
destruct(Ylja(dec_clock st)u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run)as[Cleared Same].
destruct Reserve as[->|[-> Empty]].
+ destruct(Ydw7(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as(v & Value & Lu & Tu & Hu & Cases & _).
rewrite Fixed in Tu,Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(YfRC st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first[assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+ exfalso;apply Ok;assert(U:u=set_clock(clock u)st)by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st)by(pose proof(evaluate_clock _ _ _ _ Run)as H;cbn[dec_clock set_clock clock]in H;lia).
apply(YbWf(While YO4 division_iteration)st(clock u)r t Sm Loop);rewrite <-U;exact Again.
Qed.

Definition YevC:=option_map(fun b=>let g:=YI(While YO4 division_iteration)in g+(g+b)*15)Ydks.
Theorem Yf2e {F} (s:state 64 F)dst src qb n lead inverse fuel price:
YevC=Some price ->n<13 ->YamW lead inverse ->Yzn dst src ->Yzn qb dst ->Yzn qb src ->
YaHt s dst src qb n lead inverse ->YbFU s dst fuel ->
Qdx.YbV s(While YO4 division_iteration)price.
Proof.
unfold YevC;destruct Ydks as[b|]eqn:B;[|discriminate];intros[= <-]Cap.
apply YiTk;[intros st M D;exact(YhOp st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:YevC=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End QcS8.

Module QcpA.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import QaAv QYr QaxK QbRo QYq QYg Q9g QaFx Qas5 QaAJ Qdn Qml Qb6 Qay Qb3 QAi Qdx QU.
Open Scope N_scope.
Import QbMN QcS8 Qcfs QHs Qcpl QaAY.
Definition YdTI:=match YaKs with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition YevH:=match YbgO YbRD,Yl0(YaZ YGL)2 YdTI with
|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:YevH=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma YiTF {F} price: YevH=Some price ->@Ycm F YI YaKs price.
Proof.
unfold YevH;destruct(YbgO YbRD)as[a|]eqn:A;[|discriminate].
destruct(Yl0(YaZ YGL)2 YdTI)as[b|]eqn:B;[|discriminate].
intros[= <-]s r t k M.
exact(YGN YbRD YdTI a b s M
(fun res u h=>YgjF YbRD a A s res u h M)
(@Yacr F(YaZ YGL)2 Yalc YdTI b B)r t k).
Qed.
Theorem Yf2l {F} (s:state 64 F)a b qb n lead inv v:
n<13 ->YamW lead inv ->Yzn a b ->Yzn qb a ->Yzn qb b ->
YaHt s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->YXm s a 13 v ->
YbV s YJr 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(YfRB s a v Slot Cert)as[fuel Index].
apply(YGN(panLang.While YO4 division_iteration)YaKs 913789 42786813772655 s(proj1 Ctx)).
- exact(Yf2e s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YiTF F _ reflected_full_rotation).
Qed.
End QcpA.

Module QbV2.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbu Qb6.
Import QbRE QcS5 QcpA QcS4 QbMN Qbyv.
Lemma YiTE {F} (s t:state 64 F)n:Ydxc s n ->
evaluate(YJr,s)=(None,t) ->YUt t<=n.
Proof.
intros(a & b & qb & x & y & tmp & lead & inv & v & N & Inv & AB & QA & QB & C & D & V & X & Y & T & Rt & Ra & Sep)E.
destruct(QaY.Ya3 _ _ _ _ E)as(u & Div & Rot).
destruct(YiTl _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)
as((M & A & B & _) & val & _ & Rem).
assert(P:Ya u(strlit "s0")x /\Ya u(strlit "s1")y /\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(Ybl key(While YO4 division_iteration)eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as(Xu & Yu & Tu).
destruct(Ydt3 u t a b x y tmp(proj1 M)A B Xu Yu Tu Rt Rot)
as(_ & Next & _ & _ & _ & Cells).
unfold YUt;rewrite Next;change(YaQg t a<=n).
rewrite(Ykqi u t a(Cells a Ra Sep));exact(YhYh _ _ _ _ Rem).
Qed.
Theorem Yevz {F} (s t:state 64 F)r:
mapped s ->YbrZ s ->evaluate(YDj,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) ->YUt t<YUt s.
Proof.
intros M Arrays E[->| ->];[|exfalso;exact(Yc1k _ _ _ E)].
destruct(YeQc _ _ _ _(reached_root YDj s)E)as(u & last & Path & _ & Rot & End).
destruct(Ydxb _ _ M Arrays Path)as(n & Inputs).
pose proof(YiTE _ _ _ Inputs Rot)as Bound.
destruct Inputs as(a & b & qb & x & y & tmp & lead & inv & v & N & _ & _ & _ & _ & (_ & _ & _ & _ & D1 & _) & _).
destruct Arrays as(a0 & b0 & qb0 & x0 & y0 & tmp0 & _ & B & _ & _ & _ & _ & _ & Acc & _).
pose proof(Yk3a s u b0 n(proj1 M)B Acc N D1 Path);lia.
Qed.
Import Qbfv Qcfs.
Local Opaque YDj YJr YaZ YGL source_work evaluate.
Lemma YiS8 {F} (s t:state 64 F)r k:mapped s ->YbrZ s ->
evaluate(YDj,s)=(r,t) ->r<>Some TimeOut ->source_work YI YDj s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@Ye7 F _ Yalc _ _ reflected_prefix)as Prefix.
destruct(YbFe _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold pass_cost,Yc2e in *;lia.
- destruct(YdLk _ _ _ _ _ Path _ _ E)as(last & Run).
destruct(YaQ YI YJr u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(Ydxb _ _ M Arrays Path)as(n & Inputs).
destruct Inputs as(a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(Yf2l u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold pass_cost,Yc2e in *;lia.
Qed.
Import QaET.
End QbV2.

Module Qb1E.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import alignment.
Import Qab QbIM QbRE QbV2.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:Ya s(strlit "r0")a;workspace_r1:Ya s(strlit "r1")b;
workspace_q:Ya s(strlit "q")qb;workspace_s0:Ya s(strlit "s0")x;
workspace_s1:Ya s(strlit "s1")y;workspace_tmp:Ya s(strlit "tmp")tmp;
workspace_a_read:YxS s a;workspace_b_read:YxS s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:YJy qb a;workspace_q_b:YJy qb b;workspace_a_b:YJy a b;
workspace_s0_layout:Ybgi a b x;workspace_s1_layout:Ybgi a b y;workspace_tmp_layout:Ybgi a b tmp}.
Definition YaWi {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma YevM {F} (s:state 64 F):YaWi s -> YbrZ s.
Proof.
intros(a & b & qb & x & y & tmp & [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy[Tr[Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque YDj YJr evaluate Yi.
Lemma YiTD {F} (s t:state 64 F)a b qb x y tmp:
mapped s ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->
Ya s(strlit "q")qb ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<dimword 64 -> evaluate(YJr,s)=(None,t) ->
Ya t(strlit "r0")b /\Ya t(strlit "r1")a /\Ya t(strlit "q")qb /\
Ya t(strlit "s0")y /\Ya t(strlit "s1")tmp /\Ya t(strlit "tmp")x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(QaY.Ya3 _ _ _ _ Run)as(mid & Div & Rot).
assert(Keep:forall key,framed key(While YO4 division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)
by(intros;apply(Ybl _ _ H _ _ _ Div Logic.I)).
assert(Keys:Ya mid(strlit "r0")a /\Ya mid(strlit "r1")b /\Ya mid(strlit "s0")x /\Ya mid(strlit "s1")y /\Ya mid(strlit "tmp")tmp)
by(unfold Ya;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as(Am & Bm & Xm & Ym & Tm).
destruct(Ydt3 mid t a b x y tmp(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))Am Bm Xm Ym Tm Tr Rot)as(At & Bt & Xt & Yt & Tt & _).
assert(Qt:Ya t(strlit "q")qb)by(unfold Ya;rewrite(Ybl(strlit "q")YJr eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem YevL {F} (s t:state 64 F)a b qb x y tmp:
mapped s ->full_workspace s a b qb x y tmp ->evaluate(YDj,s)=(None,t) ->
full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as[A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(YeQc _ _ _ _(reached_root YDj s)Run)as(u & last & Path & Here & Rot & _).
assert(Registers:forall key,In key YaLT ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by(intros key In;exact(YgBE s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key YaLT ->Ya s key w ->Ya u key w)
by(intros key w In;unfold Ya;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key YaLT ->Ya last key w ->Ya t key w)
by(intros key w In;unfold Ya;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac Yg3 := cbn[YaLT List.map In];auto 7.
destruct(YiTD u last a b qb x y tmp(path_mapped _ _ _ _ M Here)
(Enter(strlit "r0")_ ltac:(Yg3)A) (Enter(strlit "r1")_ ltac:(Yg3)B) (Enter(strlit "q")_ ltac:(Yg3)Q)
(Enter(strlit "s0")_ ltac:(Yg3)X) (Enter(strlit "s1")_ ltac:(Yg3)Y) (Enter(strlit "tmp")_ ltac:(Yg3)T) (proj1 St)Rot)
as(At & Bt & Qt & Xt & Yt & Tt).
pose proof(proj2(proj2(Registers(strlit "r0")ltac:(Yg3))))as Mem.
assert(Cells:forall base,Ydaq last t base)by(intros base j k J K;unfold YsR;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
constructor;try assumption;try solve[eapply Exit;[Yg3|assumption]].
- unfold YxS;rewrite Dom;exact Ab.
- unfold YxS;rewrite Dom;exact Aa.
- unfold YJy in *;tauto.
- apply YcAL;exact Sy.
- apply YcAL;exact St.
- apply YcAL;exact Sx.
Qed.
End Qb1E.

Module QcpB.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Local Opaque evaluate.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import Qbhs QbkO QaJ.
Local Opaque YajY.
Lemma Ygaj {F} (target:prog 64) (s u:state 64 F)a b :Yany(Seq a b)=false ->
caller_path Yany target u(Seq a b)s ->
exists t,evaluate(a,s)=(None,t) /\ caller_path Yany target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End QcpB.

Module QsY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import alignment.
Import QbIM Qbfv Qbu QaET Qb6 QdG.
Import Qb1E QbRE QbV2 Qa3L Qbhs Qbfw Qa7T QAb Qaw QVs.
Import Parameters SourceSemantics.

Import alignment.
Import Qiz QcpB QbqC Qvj QaJ.
Lemma YLw hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as(i & E & B).
change(i<3888119741)in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8)18446744073709551616)by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma YiM6 {F} (s t:state 64 F)hp a b c d:
mapped s ->Ya s(strlit "r0")hp ->evaluate(YdG3 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold YdG3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
change(eval s(Ygp9 0))with(FLOOKUP(locals s)(strlit "r0"))in Run;rewrite Ptr in Run.
change(eval s(Ygqc a b c d))with(Some(quad(n2w a)(n2w b)(n2w c)(n2w d)))in Run.
cbn[ValWord]in Run;destruct(mem_stores hp _ _ _)as[m|]eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp[panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m)in Stores.
cbn[mem_stores]in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _)as[Dom|Miss];[rewrite <-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem YeAv {F} (s u:state 64 F)hp:
mapped s ->Ya s(strlit "r0")hp ->
caller_path Yany YajY u YajV s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(Ygaj _ _ _ YetT _ eq_refl P)as(st & Clear & Path).
destruct(Ygaj _ _ _(YdG3 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255)_ eq_refl Path)as(mid & Store & _).
apply(YiM6 st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255(YP _ _ _ _ Clear M));[|exact Store].
unfold Ya;rewrite(Ybl(strlit "r0")YetT eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End QsY.

Module Qb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QT QU Qap QaF QaJ QnH Qat QaC QQ QaP QZ.
Open Scope N_scope.
Definition YlTb key off(p:prog 64):=match p with
|Store a(Const _)=>bool_decide(YyK key a=Some off)|_=>false end.
Fixpoint constructor_writes key off(p:prog 64):=match p with
|Seq a b=>YcRi a && (YlTb key off a || (framed key a && constructor_writes key off b))
|DecCall name _ _ _ b=>negb(bool_decide(name=key)) && constructor_writes key off b
|_=>false end.
Local Opaque evaluate.
Lemma YbcS {F} key off p:constructor_writes key off p=true ->
forall(s t:state 64 F)base ret,mapped s ->Ya s key base ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn[constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A & H).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:Left.
{ injection Run as -> ->;exfalso;exact(YlT _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+ destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite <-(proj2 M).
exact(proj1(YbE st u e(Const w)_ w(YamU _ _ _ _ _ Hit B)eq_refl Left)).
+ apply andb_true_iff in Next as(Fr & Next);apply(IHp2 Next u t base ret(YP _ _ _ _ Left M));[|exact Run].
unfold Ya;rewrite(Ybl _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff & H);apply Bool.negb_true_iff in Diff .
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & _ & _ & Call & Tail & _).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret(YP _ _ _ _ Call M));[|exact Tail]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes(strlit "e")40 YaHk=true /\
constructor_writes(strlit "e")216 YaHk=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.

Import Parameters.
Import Qiz QsY Qap QY.
Definition YdJ(ev:word 64):=w2n ev+280<=dimword 64 /\
forall i,40<=i<=216 -> i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma YkS ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->YdJ ev.
Proof.
intros First Last;destruct(YBS _ First)as(Low & _);destruct(YBS _ Last)as(_ & High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(YBS _ First)as(L & H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase)with 2701131776 in L;change(heapEnd)with 33806089704 in H.
change(dimword 64)with 18446744073709551616 in *;change(40 mod 18446744073709551616)with 40 in L,H.
pose proof(w2n_lt ev)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40)with((w2n ev+40-18446744073709551616)+1*18446744073709551616)in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 -> w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;lia).
pose proof(YLw _ First)as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0)in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40)in Low;change(w2n ev+216+8<=33806089704)in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(ev+n2w i)%w)at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End Qb1.

Module QVD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qb1B Qb1.
Lemma YdPi {F}(s t:state 64 F)name key pc ls sh ret:
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name[]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\code t=code s /\FLOOKUP(globals s)key=Some ret.
Proof.
intros Fn Lookup Run;unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval set_locals globals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)key)as[v|]eqn:Value in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate Run].
Qed.
Theorem YiP6 {F} (s t:state 64 F)msg ret:
mapped s ->Ybd s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\Yj t child 8=panSem.Word base /\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;destruct(YdPi _ _ _ _ _ _ _ _ SM Look M)as(Gu & Cu & Smark).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc' & ls' & sh' & m' & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YdPi mid _ _ _ _ _ _ _ FM Look' M')as(Gv & Cv & Fmark).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YyY in Look''.
destruct(_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp & fp & S0 & F0 & Above & Room & -> & Mz & Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as <-;injection Smark as <-.
set(e:=Ypx(n2w 280)sp)in *;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "stack_mark")sp /\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De & Sr & Stack & Mark).
assert(Al:aligned 3 e=true)by(unfold e,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(YWH _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry)by(exact(Ybg6 _ _ _ _ Rest(YP _ _ _ _ E Map))).
assert(Em:Ybd entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:YdJ e).
{ apply YkS.
- exact(YbcS _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbcS _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(Yjdq entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base & Limit & FinalArena & Slot & Height & Cap & Output).
pose proof(proj1 Cells)as End;exists fp,sp,e,base;repeat split;assumption || reflexivity.
Qed.
End QVD.

Module QcBK.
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
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qdr QgB QqB.
Theorem Yf0u {F} (s t:state 64 F)child parent kind msg ceiling ret :
code s=Yi -> child_arena s ceiling -> YpE s ->
Ya s(strlit "parent")parent -> Ya s(strlit "child")child ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(YaBd,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n ceiling /\child_arena t rec) /\
(forall a,w2n ceiling<=w2n a -> memory t a=memory s a).
Proof.
intros C(fp & sp & Fp & Sp & Order & Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & lo & Hi & Low & OrderedRec & Room & -> & Mem & Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as <-.
specialize(Room Order);set(rec:=Ypx(n2w 104)sp)in *.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
destruct(Y2T v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev & Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YcUA entry z rec parent prev child kind msg ret)as(_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|split;[lia|]]|intros a Above].
{ assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)(eq_trans Cu C))).
exists fp,rec;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord rec) /\ w2n fp<=w2n rec<=w2n rec).
rewrite(YcRz(strlit "frame_mem_ptr")Ybgd eq_refl entry z _ Ce Finish),(YcRz(strlit "scratch_ptr")Ybgd eq_refl entry z _ Ce Finish).
change(globals entry)with(globals w);rewrite Gw;change(globals v)with(globals u);rewrite Gl,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia. }
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.
End QcBK.

Module QyW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qmo QgB QXi Qa2.
Import QbRw QcW.
Import QVD QcBK.
Theorem Yf0t {F} (s t:state 64 F)parent kind msg ret :
mapped s ->Ybd s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists fp sp child rec base,FLOOKUP(globals s)Yzw=Some(ValWord fp) /\FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
Yj t child 8=panSem.Word base /\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg E.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YiP6 entry u msg val Map Empty eq_refl New)as(fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply(Yf0u v z child parent kind msg base ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Below & NewArena) & Keep).
exists fp,sp,child,ptr,base;split;[exact Fp|split;[exact Sp|]];repeat first[exact Result|exact Global|exact Cur|exact NewArena|exact Below|exact Size|exact Gap|split].
all:lazymatch goal with |-Yj _ ?c ?i = ?rhs=>change(memory z(c+n2w i)%w=rhs)end;rewrite Keep;try assumption;rewrite Yq by lia;lia.
Qed.
Theorem YajI {F} (s t:state 64 F)parent kind msg fp sp len ret :
mapped s ->Ybd s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\w2n child+280<=w2n sp /\
Yj t child 8=panSem.Word base /\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32).
Proof.
intros M Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Run.
destruct(Yf0t s t parent kind msg ret M Empty Ev Cont K Msg Run)
as(f & p & child & rec & base & F0 & S0 & R & Current & Active & Arena & Below & Bank & End & Ptr & Height & Cap & _).
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-;specialize(End Order).
exists child,rec,base;repeat first[assumption|split].
Qed.
End QyW.

Module QcS9.
Import asm.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaJ Qap QiG QbF.
Import Qs9 QaF Qag Qat.

Import Qq7 Qc7.
Import QdS.
Lemma YjSb ev rec tail base count:
Yi9 ev rec tail ->YUg tail(fun a=>w2n ev<=w2n a) ->
w2n base+32*count<=w2n ev ->
(w2n base+32*count<=w2n rec \/w2n rec+104<=w2n base) ->
YaPO ev rec tail base count.
Proof.
intros Place Old Upper Gap;pose proof(proj1(Yag3 _ _ _ Place))as Room;destruct Place as(_ & Pos & _).
split;[lia|intros f[<-|In]].
- split.
+ intros i I;cbn[fst];right;assert(i<280)by(cbn[YaHy List.In]in I;intuition lia);rewrite Yq by lia;lia.
+ intros i I;cbn[snd];assert(i<=40)by(cbn[YasX List.In]in I;intuition lia);unfold Ylg;rewrite Yq by lia;lia.
- refine(YbeT _ _ _ _ Old f In);intros a A;right;lia.
Qed.
End QcS9.

Module QcfI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Lemma Yklj(vs:list(panSem.v 64))b ls rt:
lookup_code Yi(strlit "stack_push")vs=Some(b,(ls,rt)) ->
b=Yh guestFn_stack_push /\ forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
assert(D:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|intros L;discriminate L].
apply Bool.andb_true_iff in A as[_ A];apply bool_decide_spec in A.
inversion A as[|x val xs vals Shape Rest];subst;inversion Rest;subst.
intros[= <- <- <-];split;[reflexivity|];intros z Z.
change(Some val=Some z)in Z;injection Z as <-.
change(Comb[One;One;One;One]=shape_of val)in Shape.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs). { induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]. }
rewrite Len;rewrite length_flatten_eq_size_of_shape,<-Shape;[reflexivity|rewrite <-Shape;reflexivity].
Qed.
Theorem Yli1 {F} (s t:state 64 F)ev rec tail base sp cap fp top es r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
YaPO ev rec tail base(w2n cap) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->w2n sp=1024 /\err=ValWord(n2w 3) /\Yx t=Yx s
|_=>True end.
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;exact I].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact I].
destruct(Yklj _ _ _ _ L)as[-> Width].
destruct(clock s=?0);[injection E as <- <-;exact I|];rewrite fix_clock_evaluate in E.
set(x:=set_locals ls(dec_clock s))in E.
destruct(YrG s x ev rec tail eq_refl Ch)as(Cx & Wx).
destruct(evaluate(_,x))as[[res|]u]eqn:R;[destruct res|];try solve[injection E as <- <-;exact I].
- destruct(negb _)in E;[injection E as <- <-;exact I|injection E as <- <-].
destruct(YkQ9 x u ev rec tail base sp cap fp top _ M Cx Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width R)as[Cu Le].
destruct(YrG u(set_locals(locals s)u)_ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia].
- injection E as <- <-;intros ->;exact(YNP x u ev sp cap _ M(proj1 Place) (proj1 Ch)Sp Cap Height(proj2 Range)R).
Qed.
End QcfI.

Module QAe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QyW QcS9 QcfI Qkw.
Import Parameters.
Definition YQK {F} (s:state 64 F)ev rec tail:=
exists base sp cap,YaPO ev rec tail base(w2n cap) /\Yj s ev 8=panSem.Word base /\Yj s ev 16=panSem.Word sp /\Yj s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\child_arena s rec.


Corollary Yc1O {F} (s t:state 64 F)ev rec tail es r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->Yx t=Yx s
|_=>True end.
Proof.
intros M C P(base & sp & cap & Bank & Base & Sp & Cap & Height & Range & fp & top & Lo & Hi & Ord & Below)Run.
pose proof(Yli1 s t ev rec tail base sp cap fp top es r M C P Bank Base Sp Cap Hi Lo Ord Below Height Range Run)as Bound.
destruct r as[[]|];try exact I;try exact Bound;intros T;exact(proj2(proj2(Bound T))).
Qed.
End QAe.

Module QzR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QAe Qkw QhY.
Lemma YeMG {F} (s t:state 64 F)ev rec tail:
globals t=globals s ->(forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->
YQK s ev rec tail ->YQK t ev rec tail.
Proof.
intros G Cells(base & sp & cap & Region & B & S & C & Height & Range & Arena).
exists base,sp,cap;rewrite !Cells by(cbn;auto);split;[exact Region|];unfold child_arena in *;rewrite G;auto 8.
Qed.
Lemma Yaef {F} (s t:state 64 F)ev rec tail:
Yx t=Yx s ->YQK s ev rec tail ->YQK t ev rec tail.
Proof.
intros Eq;injection Eq as Mem Gl;apply YeMG;[exact Gl|intros;unfold Yj;rewrite Mem;reflexivity].
Qed.
Theorem Yeg8 {F} (s t:state 64 F)ev rec tail v:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YQK s ev rec tail ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return v),t) ->YQK t ev rec tail.
Proof.
intros Ev Layout R;destruct(YI8 s t ev v Ev R)as(G & W).
apply(YeMG s t ev rec tail G);[|exact Layout].
intros i[<-|[<-|[<-|[]]]];unfold Yj;apply W;intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QzR.

Module QGN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import Qkw QhY.
Import QzR QAe.
Definition YOc:prog 64:=match Yh guestFn_op_push with Seq _ q=>q|_=>panLang.Skip end.
Definition YaBG(n:word 64):word 64:=if bool_decide(n=n2w 0)then n2w 2 else n2w 3.
Theorem YaBF {F} (s:state 64 F)n:
Ya s(strlit "nbytes")n ->
evaluate(Yh guestFn_op_push,s)=evaluate(Yafq(strlit "charge_gas")(YaBG n)YOc,s).
Proof.
intros N;unfold Yafq;rewrite(evaluate_eqn(Yh guestFn_op_push)),(evaluate_eqn(Seq _ _));cbn[Yh guestFn_op_push body evaluate_body YOc].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite N;cbn[ValWord word_cmp];unfold YaBG.
destruct(bool_decide(n=n2w 0));reflexivity.
Qed.
End QGN.

Module QcTa.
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
Import QnG.
Import Qbjg Qdr Qdl Qik QfZ.
Import Qac.
Import Qbd Qne QaP Qag QaF.
Definition YeeG:prog 64:=match Yh guestFn_buffer_read with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YfEC:prog 64:=If(Cmp Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))
(Assign Local(strlit "avail")(Var Local(strlit "size")))panLang.Skip.
Lemma Yh4A {F} (s t:state 64 F)size avail:
Ya s(strlit "size")size ->Ya s(strlit "avail")avail ->evaluate(YfEC,s)=(None,t) ->
exists n,w2n n<=w2n size /\Ya t(strlit "avail")n /\Yx t=Yx s /\
(forall k,k<>strlit "avail" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros S A E;rewrite evaluate_eqn in E;cbn[YfEC evaluate_body eval]in E;rewrite S,A in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n size)(w2n avail)).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite S in E;destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
exists size;split;[lia|split;[apply YaS|split;[reflexivity|]]];intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;injection E as <-;exists avail;repeat split;auto;lia.
Qed.
Theorem YhP8 {F} (s t:state 64 F)base size len start:
code s=Yi ->Ya s(strlit "out")base ->Ya s(strlit "size")size ->Ya s(strlit "avail")(n2w 0) ->
Ya s(strlit "buf_len")len ->Ya s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<=dimword 64 ->evaluate(YeeG,s)=(None,t) ->
exists n,w2n n<=w2n size /\Ya t(strlit "avail")n /\Ya t(strlit "out")base /\Ya t(strlit "size")size /\globals t=globals s /\YdA s t(w2n base)(w2n size).
Proof.
intros C Out S A Len Start Fit Room E.
destruct(YpI _ _ _ _ E)as[(w & _ & _ & R)| ->].
2:{exists(n2w 0);repeat first[exact A|exact Out|exact S|reflexivity|split|intros a H;reflexivity|apply N.le_0_l]. }
destruct(Ya3 _ _ _ _ R)as(x & Assign & Rest);destruct(Ya3 _ _ _ _ Rest)as(y & Clip & Copy).
destruct(YcU _ _ _ _ Assign)as(v & Sub & ->).
cbn[eval extra.OPT_MMAP]in Sub;rewrite Len,Start in Sub;injection Sub as <-.
lazymatch type of Clip with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Su:Ya u(strlit "size")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
destruct(Yh4A u y size _ Su ltac:(apply YaS)Clip)as(n & Bound & Av & Same & Keys).
assert(Oy:Ya y(strlit "out")base)by(unfold Ya;rewrite Keys by discriminate;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sy:Ya y(strlit "size")size)by(unfold Ya;rewrite Keys by discriminate;exact Su).
injection Same as Mem G;assert(Cy:code y=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Clip)C)).
lazymatch type of Copy with evaluate(Call _ _[_;?src;_],y)=_=>destruct(copy_call_range y t(Var Local(strlit "out"))src(Var Local(strlit "avail"))base(w2n n)Cy Oy ltac:(rewrite n2w_w2n;exact Av)ltac:(lia)ltac:(lia)Copy)as(L & W)end.
lazymatch type of Copy with evaluate(?p,_)=_=>pose proof(globals_check_sound _ YzT p eq_refl y t _ Cy Copy)as Gt end.
exists n;split;[exact Bound|];unfold Ya;rewrite L;repeat split;try assumption.
- exact(eq_trans Gt G).
- intros a H;rewrite W by lia;exact(f_equal(fun m=>m a)Mem).
Qed.
End QcTa.

Module Qpl.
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
Import QnG.
Import Qbjg Qdr Qdl Qik QfZ.
Import Qac.
Import Qbd Qne QaP Qag QaF.
Import QcTa QcE.
Definition buffer_end:prog 64:=match Yh guestFn_buffer_read with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YbbY {F} (s t:state 64 F)base size len start ret:
code s=Yi ->Ya s(strlit "out")base ->Ya s(strlit "size")size ->
Ya s(strlit "buf_len")len ->Ya s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<dimword 64 ->
evaluate(Yh guestFn_buffer_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YdA s t(w2n base)(w2n size).
Proof.
intros C Out S Len Start Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(z & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:forall k w,k<>strlit "avail" ->Ya s k w ->Ya entry k w).
{ intros k w Ne H;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. }
destruct(Ydl YeeG buffer_end entry last ret(fun a b v R=>Yih YeeG eq_refl a b _ R)Run)as(u & Pref & End).
destruct(YhP8 entry u base size len start C(Keys(strlit "out")_ ltac:(discriminate)Out) (Keys(strlit "size")_ ltac:(discriminate)S)ltac:(apply YaS)
(Keys(strlit "buf_len")_ ltac:(discriminate)Len)(Keys(strlit "start")_ ltac:(discriminate)Start)Fit ltac:(lia)Pref)as(n & Small & Av & Ou & Su & Gu & Prefix).
destruct(Yp5 _ _ _ _ _ _ End)as(vs & b & ls & sh & rv & mid & A & L & Clear & Return).
rewrite(YoG _ _ _ Return).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Pref)C)).
cbn[extra.OPT_MMAP eval]in A;rewrite Ou,Av,Su in A;injection A as <-.
unfold lookup_code in L;rewrite Cu,YX1 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(dst:=(base+(n+n2w 0))%w).
assert(At:w2n dst=w2n base+w2n n).
{ unfold dst;rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n n)at 1;apply Yq;lia. }
assert(Bytes:(size-n)%w=n2w(w2n size-w2n n))by(rewrite <-(n2w_w2n(size-n)%w);rewrite word_sub_w2n by(apply WORD_LS;exact Small);reflexivity).
lazymatch type of Clear with evaluate(_,?st)=_=>set(inner:=st)in Clear end.
assert(N:Ya inner(strlit "n")(n2w(w2n size-w2n n)))by(rewrite <-Bytes;reflexivity).
pose proof(Ycin inner mid dst(w2n size-w2n n)rv eq_refl N ltac:(lia)ltac:(lia)Clear)as Z.
split;[exact(eq_trans(YaW6 inner mid _ Cu Clear)Gu)|].
intros a Outside;change(memory mid a=memory s a);rewrite Z by lia;exact(Prefix a Outside).
Qed.
End Qpl.

Module QcpC.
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
Import QnG.
Import Qbjg Qdr Qdl Qik QfZ.
Import Qac.
Import Qbd Qne QaP Qag QaF.
Import QcTa QcE.
Import Qpl.
Lemma YiNG(a b c d e:mlstring) (vs:list(panSem.v 64)):
list.LIST_REL(fun p v=>snd p=shape_of v) [(a,One);(b,One);(c,One);(d,One);(e,One)]vs ->
exists wa wb wc wd we,vs=[ValWord wa;ValWord wb;ValWord wc;ValWord wd;ValWord we].
Proof.
intro H;repeat match goal with
|R:list.LIST_REL _(_::_)_ |- _=>inversion R;subst;clear R
|R:list.LIST_REL _[]_ |- _=>inversion R;subst;clear R end.
repeat match goal with H:snd(_,One)=shape_of ?v |- _=>change(One=shape_of v)in H;destruct v as[[?]| | ];try discriminate H end;repeat eexists.
Qed.
Lemma Ycg1 {F} (s t:state 64 F)buf len start size out n dst:
code s=Yi ->eval s size=Some(ValWord n) ->eval s out=Some(ValWord dst) ->
w2n n+32<dimword 64 ->w2n dst+w2n n<dimword 64 ->
evaluate(Call(Some(None,None))(strlit "buffer_read")[buf;len;start;size;out],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n dst)(w2n n).
Proof.
intros C Sz Out Fit Room E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Sz,Out in E.
destruct(eval s buf)as[v0|],(eval s len)as[v1|],(eval s start)as[v2|];cbn[option.OPTION_BIND Basics.compose]in E;try discriminate E.
assert(Fn:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool eqn:A in E;[|discriminate E];apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YiNG _ _ _ _ _ _ Shape)as(a & b & c & d & e & Eq);injection Eq as -> -> -> <- <-.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E;lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(_,entry))as[[r|]u]eqn:Call;[destruct r|];try discriminate E;destruct(negb _)in E;[discriminate E|injection E as <-].
split;[reflexivity|exact(YbbY entry u dst n b c v C eq_refl eq_refl eq_refl eq_refl Fit Room Call)].
Qed.
End QcpC.

Module QHm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QzR QAe.
Import QGN Qdw Qae Qkw.
Definition Y1e:prog 64:=match YOc with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Lemma Yi7R {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->
evaluate(YOc,s)=(Some(panSem.Return ret),t) ->
exists(x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")n /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YM5).
pose proof(Ybg9 s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(Yar1 _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu & Cu & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdK entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YP _ _ _ _ Alloc(YP _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
End QHm.

Module Qbe.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.

Import Qag Qcv.
Fixpoint arithmetic_read_only allow(p:prog 64):=match p with
|Primitive _ _ _|panLang.Break|panLang.Continue=>true
|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
|Call _ _ _=>false
|Seq p q|If _ p q=>arithmetic_read_only allow p && arithmetic_read_only allow q
|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p
|DecCall _ _ f _ p=>allow f && arithmetic_read_only allow p
|_=>Ylk allow p end.
Local Opaque Yi evaluate.
Theorem Ydf {F} allow(env:@read_env F allow)p:
arithmetic_read_only allow p=true ->@Y1L F p.
Proof.
induction p;cbn[arithmetic_read_only];try solve[apply(Yf6 allow env)].
- intros Q st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp Q(set_locals _ st)_ _ C B).
- intros _ st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:B;pose proof(IHp1 A _ _ _ C B)as Mem.
destruct o;[injection E as <- <-;exact Mem|exact(eq_trans(IHp2 D _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)Mem)].
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 D _ _ _ C E)].
- intro Q;apply Yho4,IHp,Q.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try solve[intros H;discriminate H].
all: intros A st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;reflexivity];
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity];
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as Mem;
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact Mem];
destruct(negb _)in E;try destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;exact Mem.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;exact Mem];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
exact(eq_trans(IHp D(set_var m v(set_locals(locals st)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)Mem).
Qed.
Fixpoint arithmetic_reader(fuel:nat)f:=match fuel with
|O=>false|S n=>match FLOOKUP Yi f with Some(_, (p,_))=>arithmetic_read_only(arithmetic_reader n)p|None=>false end end.
Theorem YbP {F} fuel:@read_env F(arithmetic_reader fuel).
Proof.
induction fuel as[|n IH];intros f Q;[discriminate Q|];cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yi f)as[[args[b rt]]|]eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Ydf _ IH b Q).
Qed.
End Qbe.

Module QlM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QzR QAe.
Import QGN Qdw Qae Qkw.
Import QcpC QHm Qbe Qbc.
Definition YPi:prog 64:=match Y1e with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma Yabp {F} (s t:state 64 F)mark:
code s=Yi ->Ya s(strlit "mark")mark ->
evaluate(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")],s)=(None,t) ->
locals t=locals s /\memory t=memory s /\globals t=globals s |+ (strlit "heap_ptr",ValWord mark).
Proof.
intros C Mk Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP eval]in Run;rewrite Mk in Run;cbn[option.OPTION_BIND]in Run.
unfold lookup_code in Run;rewrite C,YbfC in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate,(evaluate_eqn(Yh guestFn_heap_release))in Run.
cbn[Yh guestFn_heap_release body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
lazymatch type of Run with context[FLOOKUP ?ls(strlit "m")]=>change(FLOOKUP ls(strlit "m"))with(Some(ValWord mark))in Run end.
cbn iota in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run];rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[|discriminate Run];destruct(negb _)in Run;[discriminate Run|injection Run as <-;auto].
Qed.
Lemma Yi7T {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
exists(x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\YdA s x(w2n dst)(w2n n) /\
evaluate(YPi,x)=(Some(panSem.Return ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y1e with Seq ?p ?q=>destruct(Ydl p q s t ret(fun a b w R=>YlT p eq_refl a b w R)Run)as(u & Read & Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(Ycg1 s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu & Gu & W)end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbP 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydl p q entry z ret(fun a b w R=>YlT p eq_refl a b w R)Rest)as(x & Release & Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(Yabp entry x mark Ce Me Release)as(_ & Mx & Gx).
exists x,z;split;[exact(YP _ _ _ _ Release(YP _ _ _ _ Decode(YP _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QlM.

Module QJ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2 Qbl.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Definition YeEQ:=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(loc "r")).
Definition YeEG(p:prog 64):=match p with Seq(Call _ f _) (panLang.Return _)=>bool_decide(f=strlit "heap_release")|_=>false end.
Definition YaH7:=Yh guestFn_ws_account_leaf.
Definition YeEN:=match YaH7 with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example leaf_heap_mark_path:prefix_target YeEG[strlit "mark"]YeEN=Some YeEQ.
Proof. reflexivity. Qed.
Local Opaque Yi guestAst evaluate YeEN.
Definition Yeyd(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]tail.
Definition YcoL(e:exp 64):=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return e).
Lemma YaDL {F}(x v:state 64 F)e ret:evaluate(panLang.Return e,x)=(Some(panSem.Return ret),v) ->v=empty_locals x.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval x e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma Yg2r {F} tail result_expr(s t:state 64 F)hp ret:
prefix_target YeEG[strlit "mark"]tail=Some(YcoL result_expr) ->
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(Yeyd tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros Capture C Hp E;unfold Yeyd in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & p & ls & rt & mark & z & last & _ & L & B & Run & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark Hp B)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(M:Ya en(strlit "mark")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgP _ _ _ _ Capture _ _ _ _ _(reached_root _ en)Run)as(u & v & Path & Site & Slots & End).
assert(Mu:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(YrI _ _ _ _ _ Path _ _ End)as(last' & R & Data);rewrite Run in R;injection R as <-.
destruct(YaB(Call(Some(None,None))(strlit "heap_release")[loc "mark"]) (panLang.Return result_expr)u v ret eq_refl End)as(x & Release & Exit).
destruct(Yabp u x hp(YN tail en C _ _ Site)Mu Release)as(_ & _ & G).
apply YaDL in Exit;subst v;pose proof(f_equal snd Data)as Gl;change(globals last=globals x)in Gl.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yd7s {F}(s t:state 64 F)hp ret:code s=Yi ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(YaH7,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof. exact(Yg2r YeEN(loc "r")s t hp ret leaf_heap_mark_path). Qed.
Definition YfnP:=match Yh guestFn_compute_contract_address with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YhxO:prefix_target YeEG[strlit "mark"]YfnP=Some(YcoL(Const(n2w 0))).
Proof. reflexivity. Qed.
End QJ6.

Module QCd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2 Qbl.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Definition YcQN f:=if decide(f=strlit "alloc")then true else if decide(f=strlit "ws_account_leaf")then true else enabled(YEu(strlit "heap_ptr"))f.
Lemma YfZp {F} low:@YtB(YaG low)F YcQN.
Proof.
intros f;unfold YcQN;destruct(decide _)as[->|_];[intro H;exact(YazF low(strlit "alloc")eq_refl)|].
destruct(decide _)as[->|_].
- intros _ vs p ls sh L s t val Map(hp & Hp & Range)E.
assert(Fn:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YaH7,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn ltac:(rewrite(proj1 Map);exact L))as ->.
exists hp;split;[exact(Yd7s(set_locals ls s)t hp val(proj1 Map)Hp E)|exact Range].
- intros Ok vs p ls sh L s t val Map(hp & Hp & Range)E;exists hp;split;[|exact Range].
rewrite(Yms(strlit "heap_ptr")f Ok _ _ _ _ L(set_locals ls s)t _(proj1 Map)E);exact Hp.
Qed.
Definition Yet7:=List.map strlit["htab_new";"htab_find_leaf";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"memeq";"htab_set";"acct_new";"acct_empty";"htab_get";"record_pre_state_read";"memzero";"mpt_fail";"rlp_fail";"rlp_read_length";"rlp_item_header";"_rlp_validate_items_body";"scratch_mark";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices"].
Definition YdvR:=fold_left Yp4 Yet7 YcQN.
Lemma YbZl {F} low:@YtB(YaG low)F YdvR.
Proof. exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)Yet7 YcQN(YfZp low)). Qed.
Example floor_decode_calls:YdvR(strlit "rlp_decode_fully")=true /\arena_check YdvR account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YiN5 {F} low:@YfLu(YaG low)F(strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E)as(it & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(err & z & _ & T & ->).
lazymatch type of T with evaluate(_,?entry)=_ =>
destruct(Yd9m 20(strlit "it") (strlit "rlp_decode_fully")_ account_tail entry z v(proj1 M)T)
as(args & pc & lc & rt & item & out & _ & found & call & tail);
pose proof(YbZl low(strlit "rlp_decode_fully") (proj1 floor_decode_calls)_ _ _ _ found(dec_clock entry)out item M A call)as Kept end.
lazymatch type of tail with evaluate(_,?entry)=_=>exact(Yp8 _(Ytr low)_(YbZl low)account_tail(proj2 floor_decode_calls)entry z _(YP _ _ _ _ call M)Kept tail Logic.I)end.
Qed.
Definition Yd5l f:=if decide(f=strlit "decode_account_from_leaf")then true else YdvR f.
Lemma YlM3 {F} low:@YtB(YaG low)F Yd5l.
Proof. intros f;unfold Yd5l;destruct(decide _)as[->|_];[intros _;apply YiN5|apply YbZl]. Qed.
Definition Yff4:=List.map strlit["heap_mark";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"compute_contract_address"].
Definition Ygwn:=fold_left Yp4 Yff4 Yd5l.
Lemma YjWN {F} low:@YtB(YaG low)F Ygwn.
Proof. exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)Yff4 Yd5l(YlM3 low)). Qed.

Definition Ycc5 f:=if decide(f=strlit "compute_contract_address")then true else Ygwn f.
Lemma YapD {F} low:@YtB(YaG low)F Ycc5.
Proof.
intros f;unfold Ycc5;destruct(decide _)as[->|_];[|apply YjWN].
intros _ vs p ls sh L s t val Map(hp & Hp & Range)E.
assert(Fn:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(Yeyd YfnP,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn ltac:(rewrite(proj1 Map);exact L))as ->.
exists hp;split;[exact(Yg2r _ _(set_locals ls s)t hp val YhxO(proj1 Map)Hp E)|exact Range].
Qed.
End QCd.

Module Qbz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Import QaZ QaP.
Fixpoint slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b
|_,_=>false end.
Lemma YoS {F} rest mark key sh f args b target(s u:state 64 F):
unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=Yi ->
child_run(DecCall key sh f args b)s b u ->
exists body ls rt val z,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var key val(set_locals(locals s)z).
Proof.
intros(((Decl & _) & _) & Tail)C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yakc(path_mark rest mark)Yl2 Decl _ _ _ _ _ _ C E(Ybmh _ _ _ _ Tail))as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma Ye5 {F} p(s:state 64 F)b u:code s=Yi ->child_run p s b u ->code u=Yi.
Proof. intros C Edge;exact(YN p s C _ _(reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque Yi guestAst evaluate.
Lemma Y0p(key name:mlstring) (v0:panSem.v 64)tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab |+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem Yre {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Ye5 _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(Ybl _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;cbn[set_var set_locals locals];apply Y0p;exact Safe.
+ destruct(YoS _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc & ls & rt & val & z & _ & _ & ->).
cbn[set_var set_locals locals];apply Y0p;exact Safe.
Qed.
End Qbz.

Module Qd5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Import QaZ QaP.
Import Qbz Qci.
Fixpoint spine_check ds(origin stop:prog 64->bool)(p:prog 64):bool:=match ds,p with
|[],_=>stop p
|seq_second::rest,Seq a b=>negb(stop p)&&negb(path_mark rest origin a)&&spine_check rest origin stop b
|declaration_tail::rest,Dec _ _ _ b|binding_tail::rest,DecCall _ _ _ _ b=>negb(stop p)&&spine_check rest origin stop b
|_,_=>false end.
Local Opaque Yi guestAst evaluate.
Theorem YxG {F} ds origin stop p goal(s t:state 64 F):unique_route ds origin p goal ->
spine_check ds origin stop p=true ->code s=Yi ->follows_route ds p s goal t ->caller_path stop goal t p s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s U Check C Path.
- destruct Path as[<- <-];apply at_mark;exact Check.
- destruct Path as(b & u & D & Edge & Tail).
assert(Next:unique_route rest origin b goal)by(cbn[unique_route]in U;rewrite D in U;exact(proj2 U)).
assert(Cu:code u=Yi)by exact(Ye5 _ _ _ _ C Edge).
destruct d,p;try discriminate Check;injection D as <-;cbn[spine_check]in Check;repeat rewrite andb_true_iff in Check.
+ destruct Check as((Off & Other) & Ok);apply negb_true_iff in Off,Other.
inversion Edge;subst;[pose proof(Ybmh _ _ _ _ Next);congruence|].
eapply after_seq;[exact Off|eassumption|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;inversion Edge;subst.
eapply after_dec;[exact Off|eassumption|reflexivity|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;destruct U as(((Decl & _) & _) & _);inversion Edge;subst.
* match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yakc(path_mark rest origin)Yl2 Decl _ _ _ _ _ _ C E(Ybmh _ _ _ _ Next))as Bad;discriminate Bad end.
* eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IH;eassumption].
Qed.
End Qd5.

Module QLm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Definition YbAt:=match Yah9 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yddw:=spine_route YNC YbAt.
Definition YffV:=before_mark Yov YbAt.
Definition Yfgf:=YbBU(fold_left Yp4(Yet7++Yff4)Yc7A) (strlit "compute_contract_address").
Lemma Yhk6 {F}:@YMP F Yfgf.
Proof. apply YfWu;exact(YbeR _ _(@YdT8 F)). Qed.
Example priced_heap_prefix:
arena_check Yfgf YffV=true /\arena_check Ycc5 YffV=true /\
spine_check Yddw YNC Yov YbAt=true /\slot_route(strlit "m")Yddw YbAt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YffZ:unique_route Yddw YNC YbAt Ydd.
Proof. exact(proj2 transaction_constructor_route). Qed.
End QLm.

Module QKQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2 Qbl QLm.






Lemma YhBd {F}(s t:state 64 F)msg:Yx t=Yx s ->YapZ s msg ->YapZ t msg.
Proof.
intros E(hp & fp & sp & Ptr & Ord & End & Gas);unfold Yx in E;injection E as M G.
exists hp,fp,sp;split;[unfold YaL;rewrite G;exact Ptr|split;[exact Ord|split;[exact End|unfold Ybh,Yj in *;rewrite M;exact Gas]]].
Qed.
Local Opaque Yi Yjo Ycl Yg0 Ydd YeY.
End QKQ.

Module QJX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Definition YFH:=match create_branch with DecCall _ _ _ _(Seq(If g _ _)_)=>g|_=>Const(n2w 0)end.
Definition creation_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_create_message")[Var Local(strlit "msg")].
Definition YI9:=[panLang.Load One(increment(strlit "msg")(n2w 32))].
Example creation_shape:create_branch=DecCall(strlit "dep")One(strlit "account_deployable")YI9
(Seq(If YFH Yua Skip)creation_call).
Proof. reflexivity. Qed.
Local Opaque YFH creation_call Yua.
End QJX.

Module QLB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Definition Yidt:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"htab_item";"trap_with";"alloc";"htab_del";"jdel";"sk_make";"destroy_storage";"mark_account_created";"acct_copy";"u256_is_zero";"acct_is_empty";"jset";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"state_snapshot"].
Definition Yekz:=fold_left Yp4 Yidt Yfgf.
Lemma YfIT {F}:@YMP F Yekz.
Proof. exact(YbeR _ _(@Yhk6 F)). Qed.
Definition before_child:=before_mark YbPx creation_body.
Example child_prefix_plan:spine_check YdcK YbPx YbPx creation_body=true /\
slot_route(strlit "msg")YdcK creation_body=true /\arena_check Yekz before_child=true /\YoO before_child=true /\
Yekz(strlit "account_deployable")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque Yi guestAst evaluate before_child creation_body YeY.
End QLB.

Module QbH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Lemma Yd3 {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->reached p s q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[<- <-];apply reached_root|].
destruct R as(b & u & _ & Edge & Tail);eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact(IH _ _ Tail)].
Qed.
Lemma YbWp {F}(s t:state 64 F):evaluate(If YFH Yua panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s YFH)as[[[w]| | ]|];try discriminate.
destruct(negb _);[intro E;exact(False_rect _(YdSJ Yua eq_refl s t E))|rewrite evaluate_eqn;intro E;injection E;auto].
Qed.
Definition YacA:=Seq(If YFH Yua panLang.Skip)creation_call.
Lemma YbXF:unique_route[binding_tail;seq_second](Ye5Z(strlit "process_create_message"))create_branch creation_call.
Proof. exact(proj2(proj2(proj2(proj2(proj2(proj2 create_route_checked)))))). Qed.


Local Opaque Yi guestAst evaluate Yjo creation_call YdI.
End QbH.

Module QMs.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea Qd0.
Import Qid.
Lemma YiRz {F} (s t:state 64 F)tab free ret :
Ya s(strlit "t")tab -> Ya s(strlit "f")free ->
evaluate(YavR,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Fv E;destruct(returned_decl _ _ _ _ _ _ _ E)as(nodes & u & _ & Run & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(nf & v & Read & Writes & ->).
destruct(YPI _ _ _ Read)as(x & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Te:Ya entry(strlit "t")tab /\ Ya entry(strlit "f")free).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Te as(Te & Fe).
assert(N:eval entry(Var Local(strlit "nf"))=Some(Val x))by(unfold entry;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcM _ _ _ _ _ _ Writes)as(z & Put & End).
pose proof(YaeB _ _ _ _ _ _(Ybc _ _ _(n2w 72)Te)N Put)as Other.
destruct(Ybi _ _ _ _ Put)as[L _].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Fe in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|exact Other].
Qed.
Lemma YbB6 {F} (s t:state 64 F)tab free ret :
Ya s(strlit "t")tab -> memaddrs s(tab+n2w 72)%w -> Yj s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Dom Cell Nonzero Run;rewrite YagK in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Dom Cell)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord free)s)in *.
assert(Fv:Ya one(strlit "f")free)by apply YaS.
assert(G:eval one YG8=Some(ValWord(n2w 1))).
{ cbn[YG8 eval];rewrite Fv;cbn[ValWord word_cmp].
destruct(bool_decide(free=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
destruct(evaluate(YavR,one))as[[r|]endst]eqn:E;[injection Body as -> <-|exact(False_ind _(Ycnw _ _ E))].
eapply(YiRz one endst tab free ret);[apply Yav;[discriminate|exact T]|exact Fv|exact E].
Qed.
End QMs.

Module QHY.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Lemma grow_call_arrays {F} (s t:state 64 F)tab heap cap stride:
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
evaluate(Yt0,s)=(None,t) -> Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24.
Proof.
intros C T(Hp & D & Cap & Ds & S)Low Lim Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(Yewz entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Import Qc9.
Import QMs.
End QHY.

Module QLC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QaX QN Qak QU QY Qea QaI Qad QaC Qgn.
Open Scope N_scope.
Local Opaque evaluate.


Fixpoint initialize_node(fields:list(N*bool)) : prog 64 :=
match fields with
| [] => panLang.Return(Var Local(strlit "n"))
| (off,use_bit)::rest =>
Seq(Store(YGC(strlit "n") (n2w off))
(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))) (initialize_node rest)
end.

Definition Yade : list(N*bool) := [(0,false);(8,false);(16,false);(24,true)].



Lemma YjbC {F} fields(s t:state 64 F)tab nodes order cap idx bit ret :
forallb(fun f => fst f <? 32)fields=true ->
YlR tab nodes order cap -> w2n idx<=cap ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx -> Ya s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> Yj t tab off=Yj s tab off.
Proof.
revert s;induction fields as[|[off use_bit]rest IH];intros s Checked R Id Nodes Ix Bit Run.
- cbn[initialize_node]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;
rewrite Ix in Run;destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn[forallb fst]in Checked;apply andb_true_iff in Checked as[Small Checked];apply N.ltb_lt in Small.
cbn[initialize_node]in Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Tail).
assert(Off:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]).
assert(Fr:header_frame s u tab).
{ destruct use_bit.
- exact(YanJ s u tab nodes order idx cap _(Var Local(strlit "bit")) (panSem.Word bit)R Id Off Nodes Ix Bit Write).
- exact(YanJ s u tab nodes order idx cap _(panLang.Const(n2w 0)) (panSem.Word(n2w 0))R Id Off Nodes Ix eq_refl Write). }
destruct Fr as(L & D & Header).
destruct(IH u Checked R Id ltac:(unfold Ya;rewrite L;exact Nodes)
ltac:(unfold Ya;rewrite L;exact Ix)ltac:(unfold Ya;rewrite L;exact Bit)Tail)as(Val & Dt & H).
split;[exact Val|split;[congruence|intros j B;rewrite H,Header by exact B;reflexivity]].
Qed.

Definition Y71 := match Yh guestFn_htab_new_internal with
| DecCall _ _ _ _ p => p | _ => panLang.Skip end.

Theorem YdBr {F} (s t:state 64 F)tab nodes order cap idx bit ret :
YlR tab nodes order cap -> w2n idx<=cap -> eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "n")idx -> Ya s(strlit "bit")bit ->
evaluate(Y71,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> Yj t tab off=Yj s tab off.
Proof.
intros R I Nodes Ix Bit Run.
change(evaluate(Dec(strlit "nodes")One(YeB 40) (initialize_node Yade),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Body & ->).
rewrite Nodes in Read;injection Read as <-.
eapply(YjbC Yade(set_var(strlit "nodes") (ValWord nodes)s)u tab nodes order cap idx bit ret eq_refl R I);[| | |exact Body].
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QLC.

Module Q7t.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Section ReturnsLocal.
Context {F:Type} (key:decname).
Definition Yabu p:=forall(s t:state 64 F)w ret,Ya s key w ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Lemma YkNf : Yabu(panLang.Return(Var Local key)).
Proof.
intros s t w ret I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite I in Run;
destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma Yimd k sh e p : k<>key -> Yabu p -> Yabu(Dec k sh e p).
Proof.
intros Other Tail s t w ret I Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & _ & E & _).
eapply(Tail(set_var k v s)u);[apply Yav;[congruence|exact I]|exact E].
Qed.
Lemma YloO a e p : Yabu p -> Yabu(Seq(Store a e)p).
Proof.
intros Tail s t w ret I Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Put & E).
eapply(Tail u t);[unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact I|exact E].
Qed.
Lemma Yiu7 f args p : Yabu p -> Yabu(Seq(Call(Some(None,None))f args)p).
Proof.
intros Tail s t w ret I Run.
destruct(Ydl _ _ _ _ _(YlT(Call(Some(None,None))f args)eq_refl)Run)as(u & C & E).
eapply(Tail u t);[unfold Ya;rewrite(Yhv _ _ _ _ C);exact I|exact E].
Qed.
End ReturnsLocal.
Lemma Yghf {F}: @Yabu F(strlit "n")YZH.
Proof.
let p:=eval cbv[YZH Y5R copy_call Ya5O Yh guestFn_htab_new_leaf panLang.body]in YZH in change(@Yabu F(strlit "n")p).
repeat first[apply Yimd;[discriminate|] |apply YloO|apply Yiu7|apply YkNf].
Qed.
End Q7t.

Module Qaar.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QLC.
Fixpoint initialized_word(fields:list(N*bool))(nodes idx bit cell:word 64)(old:word_lab 64):word_lab 64:=
match fields with[]=>old |(off,use_bit)::tl=>
initialized_word tl nodes idx bit cell
(if decide(cell=YbJ nodes idx(n2w off))then Word(if use_bit then bit else n2w 0)else old)end.
Theorem YeAo {F} fields(s t:state 64 F)nodes idx bit ret:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\forall cell,memory t cell=initialized_word fields nodes idx bit cell(memory s cell).
Proof.
revert s;induction fields as[|[off use_bit]tl IH];intros s Nodes Id Bit Run.
- cbn[initialize_node]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Id in Run;destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn[initialize_node]in Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Body).
pose proof(proj1(Ybi _ _ _ _ Put))as Lu.
assert(V:eval s(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0)))by(destruct use_bit;[exact Bit|reflexivity]).
destruct(YbE _ _ _ _ _ _(YBj s _ _ _(n2w off)Nodes Id)V Put)as(_ & Written & Other).
destruct(IH u ltac:(unfold Ya;rewrite Lu;exact Nodes)ltac:(unfold Ya;rewrite Lu;exact Id)ltac:(unfold Ya;rewrite Lu;exact Bit)Body)as(Result & Mem).
split;[exact Result|intros cell;rewrite Mem;cbn[initialized_word];destruct(decide _)as[->|D];[rewrite Written|rewrite Other by exact D];reflexivity].
Qed.
Lemma Yb4n nodes idx a b:a<32 ->b<32 ->a<>b ->
YbJ nodes idx(n2w a)<>YbJ nodes idx(n2w b).
Proof.
intros A B Diff Eq;unfold YbJ in Eq;apply(proj1(WORD_EQ_ADD_LCANCEL _ _ _))in Eq;apply(proj1(WORD_EQ_ADD_LCANCEL _ _ _))in Eq.
apply(f_equal w2n)in Eq;rewrite !w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;contradiction.
Qed.
Lemma Yehk nodes idx bit old off:
off=0 \/off=8 \/off=16 \/off=24 ->
initialized_word Yade nodes idx bit(YbJ nodes idx(n2w off))old=Word(if off=?24 then bit else n2w 0).
Proof.
intros[O|[O|[O|O]]];subst off;cbn[initialized_word Yade];
repeat match goal with |-context[decide(?a = ?b)]=>let E:=fresh "Eq" in destruct(decide(a=b))as[E|E];
first[reflexivity|contradiction|exfalso;eapply Yb4n in E;[exact E|lia|lia|lia]|idtac]end;reflexivity.
Qed.
End Qaar.

Module Qvx.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Definition YbJl := map strlit["ni";"nl";"n";"p"].
Definition YdDY {F} (s:state 64 F)tab nodes cap :=
Ya s(strlit "t")tab /\ Ya s(strlit "nodes")nodes /\
forall k,List.In k YbJl -> exists i,Ya s k i /\ w2n i<=cap.

Lemma Yyl tab nodes cap i off field :
YuJ tab nodes cap -> w2n i<=cap -> w2n off<32 -> field<88 ->
(tab+n2w field)%w<>YbJ nodes i off.
Proof.
intros(T & N & D)I O Hfield Eq;apply(f_equal w2n)in Eq;rewrite(YqO _ _ _ _ N I O)in Eq.
unfold word_add in Eq;rewrite !w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
Section LinkEffects.
Variable field:N.
Hypothesis inside:field<88.
Hypothesis keep:field<>56.
Context {F:Type} (tab nodes:word 64) (cap:N) (layout:YuJ tab nodes cap).
Definition YaWH(p:prog 64) := forall(s t:state 64 F)r,
YdDY s tab nodes cap -> evaluate(p,s)=(r,t) ->
(r=None \/ exists v,r=Some(panSem.Return v)) ->
Yj t tab field=Yj s tab field /\ (r=None -> locals t=locals s).

Lemma Yjta p q : YaWH p -> YaWH q -> YaWH(Seq p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[result|]u]eqn:E.
- injection Run as <- <-;exact(P _ _ _ B E Ok).
- destruct(P _ _ _ B E(or_introl eq_refl))as[Cell L];specialize(L eq_refl).
assert(Bu:YdDY u tab nodes cap)by(unfold YdDY,Ya in *;rewrite L;exact B).
destruct(Q _ _ _ Bu Run Ok)as[Cell' L'];split;[congruence|intros H;rewrite(L' H);exact L].
Qed.
Lemma Yjs4 g p q : YaWH p -> YaWH q -> YaWH(If g p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try solve[injection Run as <- <-;split;[reflexivity|discriminate]].
destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Yjs8 e : YaWH(panLang.Return e).
Proof.
intros s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];injection Run as <- <-;split;[reflexivity|discriminate|reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma Yjs6 key off val :
List.In key YbJl -> List.In val YbJl -> w2n off<32 ->
YaWH(Store(YGC key off) (Var Local val)).
Proof.
intros Key Val Off s t r[Tab[Base B]]Run Ok.
destruct(B _ Key)as(i & I & Bound);destruct(B _ Val)as(w & W & _).
destruct Ok as[->|(v & ->)].
- split;[|intros _;exact(proj1(Ybi _ _ _ _ Run))].
unfold Yj;eapply(YaeB s t _(Var Local val)_(panSem.Word w));[exact(YBj s key nodes i off Base I)|exact W|exact Run|].
pose proof(Yyl _ _ _ _ _ _ layout Bound Off inside);congruence.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YBj _ _ _ _ _ Base I)in Run;cbn[eval]in Run;rewrite W in Run;
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
Qed.
Lemma Yjs9 : YaWH(Store(QU.increment(strlit "t") (n2w 56)) (Var Local(strlit "ni"))).
Proof.
intros s t r[T[Base B]]Run Ok;destruct(B(strlit "ni")ltac:(cbn;auto))as(w & W & _).
destruct Ok as[->|(v & ->)].
- split;[|intros _;exact(proj1(Ybi _ _ _ _ Run))].
unfold Yj;eapply(YaeB s t _(Var Local(strlit "ni"))_(panSem.Word w));
[exact(Ybc s _ tab(n2w 56)T)|exact W|exact Run|].
intro E;apply Ydg in E;[congruence|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybc s _ tab(n2w 56)T)in Run;cbn[eval]in Run;rewrite W in Run;
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
Qed.
Definition YYw := match Yus with Seq _ p=>p|_=>panLang.Skip end.
Lemma YkF4 : YaWH YYw.
Proof.
let p:=eval cbv[YYw Yus Yo7 Yka site Yh guestFn_htab_set panLang.body]in YYw in change(YaWH p).
repeat first[apply Yjta |apply Yjs4 |apply Yjs8 |exact Yjs9 |
lazymatch goal with |- YaWH(Store(Op Add[_;Panop Mul[Var Local ?k;_];panLang.Const ?o]) (Var Local ?v)) =>
exact(Yjs6 k o v ltac:(cbn;intuition)ltac:(cbn;intuition)ltac:(reflexivity))end].
Qed.
End LinkEffects.

Theorem YdRl {F} (s t:state 64 F)tab nodes order cap pos field ret :
field<88 -> field<>56 ->
YlR tab nodes order cap -> Ya s(strlit "t")tab ->
eval s(YeB 40)=Some(ValWord nodes) -> Yaj s tab field pos ->
(forall k,List.In k YbJl -> exists i,Ya s k i /\ w2n i<=cap) ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) -> Yaj t tab field pos.
Proof.
intros Inside Keep[Low[Room Limit]]T Read[D P]Ind Run.
change(evaluate(Seq(Assign Local(strlit "nodes") (YeB 40))YYw,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;try discriminate Run.
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in * end.
assert(B:YdDY mid tab nodes cap).
{ split;[apply Yav;[discriminate|exact T]|split;[apply YaS|]].
intros k InK;destruct(Ind k InK)as(i & I & Bound);exists i;split;[|exact Bound].
apply Yav;[intro Eq;subst k;cbn in InK;intuition discriminate|exact I]. }
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
destruct(YkF4 field Inside Keep tab nodes cap Sep mid t _ B Run(or_intror(ex_intro _ ret eq_refl)))as[Same _].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|rewrite Same;exact P].
Qed.
End Qvx.

Module QbFq.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP.
Import Qaar Qvx.
Theorem YeEM {F} (s t:state 64 F)tab nodes idx bytes pos order ret :
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes -> Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w -> Yj s tab 48=panSem.Word order ->
let tag:=YbJ nodes idx(n2w 24)in let ordinal:=Ye8 order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
forall q,q<>tag ->q<>ordinal ->q<>(tab+n2w 24)%w ->memory t q=memory s q.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YcV0 in E.
destruct(YcM _ _ _ _ _ _ E)as(u & Mark & Tail).
assert(Bits:eval s Ybtx=Some(ValWord(bytes*n2w 8)%w))by(cbn[Ybtx eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbE _ _ _ _ _ _(YBj s _ _ _(n2w 24)B I)Bits Mark)as(Mapped & Tag & Other).
destruct(Ybi _ _ _ _ Mark)as(Lu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(YeB 48)=Some(ValWord order)).
{ apply(Ydn _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Index & Tail2).
destruct(YbE _ _ _(Var Local(strlit "n"))_ _(YdIT _ _ _ Ord Pu)Iu Index)as(_ & At & NotAt).
destruct(Ybi _ _ _ _ Index)as(Lv & _).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcM _ _ _ _ _ _ Tail2)as(z & Count & End).
destruct(YbE _ _ _ _ _ _(Ybc v _ _(n2w 24)Tv) (Ybc v _ _(n2w 1)Pv)Count)as(_ & New & NotCount).
destruct(Ybi _ _ _ _ Count)as(Lz & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
intros q A B' C;change(memory z q=memory s q);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma YjC5 {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:
YlR tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yaj s tab 48 order ->
Yfa s nodes idx 16 pos -> evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
Yfa t nodes idx 16 pos.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YcqZ _ _ _ _ _ _ R Ix P)as(A & B' & C & E & _).
pose proof(YeEM s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
unfold Yfa;rewrite Mem;[exact Pos|apply Yb4n;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low & NR & OR);change(w2n Yy)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(YqO nodes idx(n2w 16)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Ye8,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(w2n(n2w 16:word 64))with 16 in Eq;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YcMy tab nodes cap idx(n2w 16));[destruct R as(Lo & NR & OR);unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
End QbFq.

Module QOV.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Theorem Yjrg {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "n")idx -> Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes -> Yaj s tab 24 pos -> Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes idx 24(bytes*n2w 8)%w /\ memory t(Ye8 order pos)=panSem.Word idx /\ Yfa t nodes idx 16 pos.
Proof.
intros Layout Ix Bound T I K V(Dn & Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn Mn)in Read;injection Read as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yav;[discriminate|exact I]).
destruct(YcM _ _ _ _ _ _ Body)as(u & S0 & Tail).
pose proof(YanJ one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu & Du & Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcM _ _ _ _ _ _ Tail)as(z & S8 & More).
destruct(YanJ u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz & Dz & Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v & fin & Read & Writes & ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yaj z tab 24 pos).
{ destruct Count as(D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydn _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as <-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in *.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcM _ _ _ _ _ _ Writes)as(endst & S16 & Mark).
destruct(YanJ pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le & De & He).
assert(OrdE:Yaj endst tab 48 order).
{ destruct Ord as(D & C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Fields:ret=ValWord idx /\ Ykm fin nodes idx 24(bytes*n2w 8)%w /\
memory fin(Ye8 order pos)=panSem.Word idx /\ Yj fin tab 24=panSem.Word(pos+n2w 1)%w).
{ eapply(YjCZ endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;
first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]. }
split;[exact(proj1(proj2 Fields))|split;[exact(proj1(proj2(proj2 Fields)))|]].
change(Yfa fin nodes idx 16 pos).
eapply(YjC5 endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]).
exact(proj1(proj2(YbE pre endst _(Var Local(strlit "pos"))_ _(YBj pre _ _ _(n2w 16)Bp Ip)P S16))).
Qed.
Theorem YfGr {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes idx 24((n2w size)*n2w 8)%w /\ memory t(Ye8 order pos)=panSem.Word idx /\ Yfa t nodes idx 16 pos.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Yjrg u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
Import QMs Qds.
End QOV.

Module Q9h.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.

Definition Ydza:N:=(w2n Yy-88)/40-1.
Example reflected_heap_node_limit:Ydza=73819747.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhgd tab nodes order cap:YlR tab nodes order cap ->cap<=Ydza.
Proof.
intros(Header & Nodes & Order);change(w2n order+(cap+1)*8<=2952790016)in Order;rewrite reflected_heap_node_limit;lia.
Qed.
End Q9h.

Module QPv.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP.
Import QOV Q9h.
Definition YlcI {F} (t:state 64 F)tab pos size cap(idx:word 64) :=
exists nodes order capacity,cap<=capacity /\ capacity<=Ydza /\ w2n idx<=capacity /\
YlR tab nodes order capacity /\ Yaj t tab 24(pos+n2w 1)%w /\
Yaj t tab 40 nodes /\ Yaj t tab 48 order /\ Yaj t tab 56 idx /\
memory t(Ye8 order pos)=panSem.Word idx /\
Yqv t nodes(n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)).

Lemma YgHS {F} (s t:state 64 F)tab idx nodes order pos size cap capacity ret:
cap<=capacity -> YlR tab nodes order capacity -> w2n idx<=capacity -> w2n pos<=capacity ->
Ya s(strlit "t")tab -> Ya s(strlit "nl")idx ->
Yaj s tab 24(pos+n2w 1)%w -> Yaj s tab 40 nodes -> Yaj s tab 48 order ->
Ykm s nodes idx 24(n2w(size*8)) -> memory s(Ye8 order pos)=panSem.Word idx ->
evaluate(Ybwx,s)=(Some(panSem.Return ret),t) -> YlcI t tab pos size cap idx.
Proof.
intros Mon R Bound P T I Count Nodes Ord Tag Entry Run.
pose proof(YcqZ _ _ _ _ _ _ R Bound P)as(_ & _ & _ & _ & Apart).
pose proof(Ykkr _ _ _ _ _ _ _ T I Tag Apart Run)as(_ & Root & Tree).
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nl"))_ _(Ybc _ _ _(n2w 56)T)I Put)as(Valid & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off val,off<56 -> Yaj s tab off val ->Yaj u tab off val).
{ intros off val Small[D Cell];split;[rewrite Dom;exact D|unfold Yj;rewrite Other;[exact Cell|]].
intro Eq;apply Ydg in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
exists nodes,order,capacity;split;[exact Mon|split;[exact(Yhgd _ _ _ _ R)|split;[exact Bound|split;[exact R|]]]].
split;[exact(Keep 24 _ ltac:(reflexivity)Count)|split;[exact(Keep 40 _ ltac:(reflexivity)Nodes)|split;[exact(Keep 48 _ ltac:(reflexivity)Ord)|]]].
split;[split;[change(memaddrs u(tab+n2w 56)%w);rewrite Dom;exact Valid|exact Root]|split;[|exact Tree]].
change(memory u(Ye8 order pos)=panSem.Word idx);rewrite Other;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
destruct R as(Lo & NodeRoom & OrderRoom);change(w2n Yy)with 2952790016 in OrderRoom.
unfold Ye8,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;
change(w2n(n2w 8:word 64))with 8 in Eq;
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
End QPv.

Module QbMO.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Lemma Yex1 {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi -> Yo s p -> w2n p<=w2n Yy -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,next=Yaa p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=Yi /\ Yo entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n Yy /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C ltac:(reflexivity)Alloc)
as(base & Start & Room & Lim & -> & Mem & G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yaa p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
End QbMO.

Module QcfJ.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Fixpoint Ybsq(fs:list(N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(Ybsq tail q)end.
Fixpoint header_values {F} (s:state 64 F) (fs:list(N*exp 64)) (ws:YavD):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Import Qtc QbMO.
End QcfJ.

Module QxJ.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import Qtc Qgk QaX.
Import QcfJ QbMO.
Definition table_stride(len:word 64):=word_and(len+(n2w 7+n2w 0))%w(n2w 0-n2w 8)%w.
Definition initial_node_array tab len(raw:word 64):=Yaa(Yaa tab(n2w 88))(n2w(N.max 2(w2n raw)+1)*table_stride len)%w.
End QxJ.

Module QPJ.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import Qtc Qgk QaX.
Import QcfJ QbMO.
Import QxJ.
Theorem Ygba {F} (s t:state 64 F)tab keys len stride raw cap ret:
code s=Yi -> Yo s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n Yy ->
Ya s(strlit "t")tab -> Ya s(strlit "key_len")len -> Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw -> Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YdAw,s)=(Some(panSem.Return ret),t) -> Yj t tab 8=panSem.Word stride.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert(Values:Qtc.header_values s YbnO(YbCF len stride raw)).
{ unfold YbnO,YbCF;cbn[Qtc.header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption || reflexivity. }
destruct(YdyV s tab _ _ _ Values s t ret eq_refl T Run)as(u & Lu & Gu & Cu & Init & KeyRun).
assert(bytes:eval u Ybtw=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[Ybtw eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(Yb0t _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert(Tv:Ya v(strlit "t")tab /\ Ya v(strlit "keys")keys /\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv & Key & Kv);destruct(YcM _ _ _ _ _ _ Stores)as(z & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "keys"))_ _(Ybc v _ _(n2w 32)Tv)Key Put)as(_ & KeySlot & Old).
destruct(Ybi _ _ _ _ Put)as(Lz & Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
destruct(Yeaa z last tab nodes cap ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)Tz Kz Nz ltac:(lia)NodeFit Small Tail)
as(order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
unfold Yj in *;rewrite <-End,Lower by reflexivity;rewrite Old,Mv,Init,YSp;try reflexivity;try solve[repeat constructor];
intro Eq;apply Ydg in Eq;try reflexivity;discriminate.
Qed.
Theorem Yh8p {F} (s t:state 64 F)tab len raw ret :
code s=Yi -> Yo s tab -> w2n tab<=w2n Yy ->
Ya s(strlit "key_len")len -> Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
Yj t tab 8=Word(table_stride len).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(Yex1 _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & V & T & ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v & z & Vc & Guard & ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:Yj z tab 8=Word(table_stride len)).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(Ygba _ _ tab keys len(table_stride len)raw(N.max 2(w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(Ygba before _ tab keys len(table_stride len)raw(N.max 2(w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yj in *;rewrite <-End;exact Result.
Qed.
End QPJ.

Module Qf4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Theorem YiSd {F} (s:state 64 F)tab size stride cap :
mapped s -> sourceBase<=w2n tab -> w2n tab mod 8=0 ->
YdwS s tab(n2w size)cap -> Yj s tab 8=panSem.Word(n2w stride) ->
size<=stride -> (cap+1)*stride<dimword 64 -> cap+1<dimword 64 ->
exists keys nodes order,YdP s tab keys nodes order(n2w 0)size stride cap /\
Ydj s tab(n2w 0) (n2w 1)cap stride /\Yd5 s tab.
Proof.
intros[_ Dom]Low Al(ns & ord & R & Len & Count & Nodes & Ord & Root & Next & Free & Cap & ks & st & Str & Keys & KL & KR)S Width Fit Small.
rewrite S in Str;injection Str as <-.
assert(StrideSmall:stride<dimword 64)by nia.
unfold word_mul in KR;rewrite !w2n_n2w in KR;rewrite(N.mod_small _ _ Small),(N.mod_small _ _ StrideSmall),(N.mod_small _ _ Fit)in KR.
destruct R as(NL & NR & OR).
assert(D:forall off,off<88 -> off mod 8=0 -> memaddrs s(tab+n2w off)%w).
{ intros;rewrite Dom;apply Yi3j;try assumption;lia. }
exists ks,ns,ord;split.
- unfold YdP,Yaj,YlR;repeat first[assumption|solve[change(0<=cap);lia]|solve[apply D;reflexivity]|split].
- split;[|exact Root];intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;split;try assumption;apply D;reflexivity.
Qed.
Theorem YfGx {F} (s t:state 64 F)tab size stride cap ret :
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy -> w2n tab mod 8=0 ->
Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->
2<=cap -> (cap+1)*32<dimword 64 -> table_stride(n2w size)=n2w stride ->
size<=stride -> (cap+1)*stride<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ exists keys nodes order,YdP t tab keys nodes order(n2w 0)size stride cap /\
Ydj t tab(n2w 0) (n2w 1)cap stride /\ Yd5 t tab.
Proof.
intros M Hp Low Hi Al K C Min Fit Str Width Space Run.
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
assert(Small:(N.max 2(w2n(n2w cap:word 64))+1)*32<dimword 64)by(rewrite Cap;exact Fit).
destruct(Yevk s t tab(n2w size) (n2w cap)ret(proj1 M)Hp Hi K C Small Run)as[R Fresh].
rewrite Cap in Fresh;split;[exact R|].
pose proof(Yh8p s t tab _ _ ret(proj1 M)Hp Hi K C Small Run)as S;rewrite Str in S.
exact(YiSd t tab size stride cap(YP _ _ _ _ Run M)Low Al Fresh S Width Space ltac:(lia)).
Qed.
End Qf4.

Module QwX.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Lemma Ycpb {F} (s t:state 64 F)tab next cap ret :
code s=Yi -> Ya s(strlit "t")tab -> YC0 s tab next cap -> w2n next<=w2n cap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) -> globals t=globals s.
Proof.
intros C T Fields Bound Run.
destruct(Fields _ _(or_introl eq_refl))as(Df & Mf).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn & Mn).
destruct(Fields _ _(or_intror(or_intror eq_refl)))as(Dc & Mc).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
change(eval s(YeB 72)=Some f)in Read.
rewrite(Ydn s tab 72 _ T Df Mf)in Read;injection Read as <-.
set(u:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(Tu:Ya u(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Fz:eval u YG8=Some(ValWord(n2w 0))).
{ cbn[YG8 eval];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply(YabB _ _ _ _ _ _ Fz)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last2 & Read & Tail & ->).
change(eval u(YeB 64)=Some v)in Read.
rewrite(Ydn u tab 64 next Tu Dn Mn)in Read;injection Read as <-.
set(v:=set_var(strlit "next") (ValWord next)u)in *.
assert(Tv:Ya v(strlit "t")tab)by(apply Yav;[discriminate|exact Tu]).
assert(NoGrow:eval v Yza=Some(ValWord(n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn v tab 80 cap Tv Dc Mc);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "next"=strlit "next"))as[_|Bad];[|contradiction];cbn[ValWord word_cmp]. rewrite word_lo_w2n;destruct(N.ltb_spec(w2n cap) (w2n next));[lia|reflexivity]. }
apply(YabB _ _ _ _ _ _ NoGrow)in Tail.
exact(globals_check_sound _ YzT Yan2 eq_refl v _ _ C Tail).
Qed.
Lemma YetD {F} (s t:state 64 F)tab leaf free next size stride keys nodes order pos cap value ret :
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> Ydj s tab free next cap stride ->
YdP s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
ret=ValWord leaf /\ globals t=globals s /\ Ydj t tab free next cap stride /\
YdP t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(Lp:Yzb s tab leaf size stride keys nodes order pos cap).
{ assert(Times:w2n leaf*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzb;repeat first[assumption|split|lia]. }
destruct(YdDj s t tab leaf size stride keys nodes order pos cap value ret C T I V Lp Run)as(New & Frame).
assert(Keep:forall off w,off+8<=88 -> off<>24 -> Yaj s tab off w -> Yaj t tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|rewrite Frame by assumption];assumption. }
split;[exact(Yghf s t leaf ret I Run)|split;[exact(globals_check_sound _ YzT YZH eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- assert(Succ:w2n(pos+n2w 1)%w=w2n pos+1)by(unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n pos+1<dimword 64);lia]).
unfold YdP;repeat first[assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem Y7U {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ globals t=globals s /\ Ydj t tab(n2w 0) (next+n2w 1)%w cap stride /\
YdP t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(Ycpb entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YetD pre fin tab next(n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End QwX.

Module Qbji.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Theorem Ya08 {F} (s t:state 64 F)tab nodes next cap bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YC0 s tab next cap ->w2n next<=w2n cap ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\forall a,memory t a=initialized_word Yade nodes next bit a
(if decide(a=(tab+n2w 64)%w)then Word(next+n2w 1)%w else memory s a).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaiE entry z tab next cap id eq_refl Head Bound Call)as(-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydn _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w)by(intro Eq;pose proof(proj1(Ydg tab 40 64 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & Get & Init & ->);change(eval pre(YeB 40)=Some v)in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
destruct(YeAo Yade stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact Np])ltac:(apply Yav;[discriminate|exact Bp])Init)as(-> & Mem).
split;[reflexivity|intros a];change(memory(last)a=initialized_word Yade nodes next bit a(if decide(a=(tab+n2w 64)%w)then Word(next+n2w 1)%w else memory s a));rewrite Mem;change(memory stores a)with(memory z a).
destruct(decide(a=(tab+n2w 64)%w))as[->|Ne];[unfold Yj in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End Qbji.

Module QbMP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Fixpoint Yao2(p:prog 64):option(list(exp 64*mlstring)) :=
match p with
|Seq a b|If _ a b=>match Yao2 a,Yao2 b with
|Some l,Some h=>Some(l++h)%list|_,_=>None end
|panLang.Store addr(Var Local k)=>Some[(addr,k)]
|panLang.Return _|panLang.Skip=>Some[]|_=>None end.

Theorem YdU6 {F} p:
forall writes,Yao2 p=Some writes ->forall(s t:state 64 F)r(P:word 64->word 64->Prop),
(forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)writes ->
exists dest w,eval u a=Some(ValWord dest) /\Ya u k w /\P dest w) ->
evaluate(p,s)=(r,t) ->
(forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w /\ P cell w) /\
(r=None ->locals t=locals s).
Proof.
induction p;cbn[Yao2];intros writes Q st fin out P Facts Run;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;split;[intro;left;reflexivity|auto].
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Facts st e _ eq_refl(or_introl eq_refl))as(addr & w & A & W & Allowed).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite A,W in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);injection Run as <- <-;split;try(intro;reflexivity).
+ intro cell;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Diff];[subst;right;exists w;auto|left;reflexivity].
+ intro;left;reflexivity.
- destruct(Yao2 p1)as[l|]eqn:A;[|discriminate Q];destruct(Yao2 p2)as[h|]eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[rr u]eqn:L.
destruct(IHp1 l eq_refl st u rr P ltac:(intros;apply Facts;[assumption|apply List.in_or_app;auto])L)as(First & Loc).
destruct rr as[v|];[injection Run as <- <-;auto|specialize(Loc eq_refl)].
destruct(IHp2 h eq_refl u fin out P ltac:(intros;apply Facts;[congruence|apply List.in_or_app;auto])Run)as(Last & More).
split;[intro cell;destruct(Last cell)as[E|W];[rewrite E;apply First|right;exact W]|intro E;rewrite(More E);exact Loc].
- destruct(Yao2 p1)as[l|]eqn:A;[|discriminate Q];destruct(Yao2 p2)as[h|]eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| | ]|];try(injection Run as <- <-;split;[intro;left;reflexivity|auto]).
destruct(negb _);[apply(IHp1 l eq_refl st fin out P)|apply(IHp2 h eq_refl st fin out P)];try exact Run;
intros;apply Facts;[assumption|apply List.in_or_app;auto|assumption|apply List.in_or_app;auto].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;split;[intro;left;reflexivity|auto|intro;left;reflexivity|auto|intro;left;reflexivity|auto].
all:discriminate.
Qed.
End QbMP.

Module QZa.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QbMP Qvx.
Definition Yas9:list(exp 64*mlstring):=[
(YGC(strlit "ni")(n2w 0),strlit "p");
(YGC(strlit "nl")(n2w 0),strlit "ni");
(YGC(strlit "n")(n2w 0),strlit "ni");
(YGC(strlit "ni")(n2w 8),strlit "nl");
(YGC(strlit "ni")(n2w 16),strlit "n");
(YGC(strlit "ni")(n2w 8),strlit "n");
(YGC(strlit "ni")(n2w 16),strlit "nl");
(QU.increment(strlit "t")(n2w 56),strlit "ni");
(YGC(strlit "p")(n2w 8),strlit "ni");
(YGC(strlit "p")(n2w 16),strlit "ni")].
Example checked_relink_terms:Yao2 YYw=Some Yas9.
Proof. vm_compute;reflexivity. Qed.

Definition YOz(tab nodes ni nl n p:word 64):list(word 64*word 64):=[
(YbJ nodes ni(n2w 0),p);
(YbJ nodes nl(n2w 0),ni);
(YbJ nodes n(n2w 0),ni);
(YbJ nodes ni(n2w 8),nl);
(YbJ nodes ni(n2w 16),n);
(YbJ nodes ni(n2w 8),n);
(YbJ nodes ni(n2w 16),nl);
((tab+n2w 56)%w,ni);
(YbJ nodes p(n2w 8),ni);
(YbJ nodes p(n2w 16),ni)].
Theorem YkF9 {F} (s t:state 64 F)tab nodes ni nl n p r:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YYw,s)=(r,t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(YOz tab nodes ni nl n p).
Proof.
intros T Nodes I Leaf Sub Parent Run.
refine(proj1(YdU6 YYw _ checked_relink_terms s t r _ _ Run)).
intros u a k Loc In;unfold Yas9 in In;cbn[List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply YBj;apply B;eassumption|apply Ybc;apply B;exact T]|split;[apply B;eassumption|unfold YOz;cbn[List.In];tauto]].
Qed.
End QZa.

Module Q6L.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QOV QwX QgP.
Theorem YbsC {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes next 24(n2w(size*8)) /\ memory t(Ye8 order pos)=panSem.Word next /\ Yfa t nodes next 16 pos.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(Ycpb entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:Yzb pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzb;repeat first[assumption|split|lia]. }
pose proof(YfGr pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
rewrite word_mul_n2w in Result;exact Result.
Qed.
End Q6L.

Module Qr4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP.
Import QOV Q9h.
Import QPv Q6L QwX Qvx.
Definition YcxW {F} (t:state 64 F)tab keys nodes order pos idx size stride cap :=
YdP t tab keys nodes order(pos+n2w 1)%w size stride cap /\
Ydj t tab(n2w 0) (idx+n2w 1)%w cap stride /\ Yaj t tab 56 idx /\
Yqv t nodes(n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)) /\
memory t(Ye8 order pos)=panSem.Word idx /\ Yfa t nodes idx 16 pos.
Lemma Ykkk {F} (s t:state 64 F)tab keys nodes order pos idx size stride cap ret :
Ya s(strlit "t")tab -> Ya s(strlit "nl")idx -> w2n idx<=cap -> w2n pos<=cap ->
YdP s tab keys nodes order(pos+n2w 1)%w size stride cap ->
Ydj s tab(n2w 0) (idx+n2w 1)%w cap stride ->
Ykm s nodes idx 24(n2w(size*8)) ->memory s(Ye8 order pos)=panSem.Word idx -> Yfa s nodes idx 16 pos ->
evaluate(Ybwx,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ YcxW t tab keys nodes order pos idx size stride cap.
Proof.
intros T I Ix P Layout Head Tag Entry Back Run.
destruct Layout as(R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(YgHS s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)
as(ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nl"))_ _(Ybc _ _ _(n2w 56)T)I Put)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yaj s tab off w ->Yaj u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yj;rewrite Other;[exact Old|]].
intro Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yaj u tab 40 ns)in NewN;change(Yaj u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(Ybi _ _ _ _ Put))|].
split;[unfold YdP;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
assert(Apart:(tab+n2w 56)%w<>YbJ nodes idx(n2w 16)).
{ apply(Yyl tab nodes cap idx(n2w 16)56);[destruct R as(Lo & NR & OR);unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity]. }
assert(BackU:Yfa u nodes idx 16 pos)by(unfold Yfa;rewrite Other by congruence;exact Back).
split;[|exact(conj Root(conj Tree(conj Order BackU)))].
intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
Qed.
Lemma YiMQ {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ YcxW t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
destruct(YbsC entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag & Order & Back).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(Ykkk pre u tab keys nodes order pos idx size stride cap ret ltac:(apply Yav;[discriminate|exact T]) (YaS _ _ _)Ix ltac:(lia)Lay H Tag Order Back Tail)as(Out & All).
split;[change(globals u=globals s);rewrite Out;exact G|exact All].
Qed.
End Qr4.

Module QeQ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Theorem YaGW {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ YcxW t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
destruct(YiMQ st0 fin tab idx size stride keys nodes order pos cap value ret
(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Globals & Result).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|exact Result].
Qed.
End QeQ.

Module Qasd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Definition Yca5(tab nodes i:word 64)off:=(tab+n2w 24)%w<>YbJ nodes i(n2w off).
Lemma YgrZ {F} (entry:state 64 F)tab nodes key i off src v:
Yca5 tab nodes i off ->Ya entry(strlit "nodes")nodes ->Ya entry key i ->Ya entry src v ->
Ya5D entry tab(panLang.Store(YGC key(n2w off))(Var Local src)).
Proof.
intros Diff Nodes Index Value s t Loc Put;split;[exact(eq_trans(proj1(Ybi _ _ _ _ Put))Loc)|].
assert(N:Ya s(strlit "nodes")nodes)by(unfold Ya;rewrite Loc;exact Nodes).
assert(K:Ya s key i)by(unfold Ya;rewrite Loc;exact Index).
assert(V:eval s(Var Local src)=Some(ValWord v))by(cbn[eval];rewrite Loc;exact Value).
destruct(YbE _ _ _ _ _ _(YBj s _ _ _ _ N K)V Put)as(_ & _ & Other).
apply Other;exact Diff.
Qed.
Lemma YjNh {F} (entry:state 64 F)tab nodes key i off p:
Yca5 tab nodes i off ->Ya entry(strlit "nodes")nodes ->Ya entry key i ->
Ya5D entry tab(panLang.Store(YGC key(n2w off))(panLang.Load One p)).
Proof.
intros Diff Nodes Index s t Loc Put;split;[exact(eq_trans(proj1(Ybi _ _ _ _ Put))Loc)|].
unfold Yj;eapply YbpH;[apply(YBj s key nodes i);unfold Ya;rewrite Loc;assumption|exact Put|exact Diff].
Qed.
Definition YdXN tab nodes p g sibling:=
Yca5 tab nodes sibling 0 /\Yca5 tab nodes g 8 /\Yca5 tab nodes g 16 /\Yca5 tab nodes p 0.
Lemma YgSx {F} (entry:state 64 F)tab nodes p g sibling:
YdXN tab nodes p g sibling ->
Ya entry(strlit "nodes")nodes ->Ya entry(strlit "t")tab ->
Ya entry(strlit "p")p ->Ya entry(strlit "g")g ->Ya entry(strlit "s")sibling ->
Ya5D entry tab Yc5q.
Proof.
intros(S & G8 & G16 & P)Nodes T Parent Grand Sibling.
apply YeDi;[eapply YgrZ;[exact S|exact Nodes|exact Sibling|exact Grand]|].
apply YeDi;[apply Yge2|].
- eapply Yge1;[frame_offsets|exact T|exact Sibling].
- apply Yge2;eapply YgrZ;[exact G8|exact Nodes|exact Grand|exact Sibling|exact G16|exact Nodes|exact Grand|exact Sibling].
- apply YeDi;[eapply YjNh;[exact P|exact Nodes|exact Parent]|].
eapply Yge1;[frame_offsets|exact T|exact Parent].
Qed.
End Qasd.

Module QbFr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Theorem YkGR {F} (s t:state 64 F)tab nodes leaf p g left right :
YdXN tab nodes p g(if bool_decide(left=leaf)then right else left) ->
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "leaf")leaf ->
Yfa s nodes leaf 0 p -> Yfa s nodes p 0 g -> Yfa s nodes p 8 left -> Yfa s nodes p 16 right ->
evaluate(YaaQ,s)=(None,t) -> Yj t tab 24=Yj s tab 24.
Proof.
intros Safe T B L Mp Mg Ml Mr E.
destruct(YgSv _ _ _ _ _ _ _ B L Mp Mg Ml E)as(z & R & Mz).
set(pre:=YaRN s p g left)in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(Ydm9,pre))as[[r|]u]eqn:U in R;[discriminate R|].
assert(B0:Ya pre(strlit "nodes")nodes)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);exact B).
assert(T0:Ya pre(strlit "t")tab)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);exact T).
assert(L0:Ya pre(strlit "leaf")leaf)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);exact L).
assert(P0:Ya pre(strlit "p")p)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);apply YaS).
assert(G0:Ya pre(strlit "g")g)by(unfold pre,YaRN;apply Yav;[discriminate|apply YaS]).
assert(S0:Ya pre(strlit "s")left)by apply YaS.
pose proof(Yg65 _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U)as ->.
destruct(bool_decide(left=leaf)).
- set(new:=set_var(strlit "s") (ValWord right)pre)in R.
assert(C:Ya5D new tab Yc5q).
{ apply(YgSx _ _ _ _ _ _ Safe);try(apply Yav;[discriminate|assumption]);apply YaS. }
destruct(C _ _ eq_refl R)as[_ Z];unfold Yj in *;rewrite <-Mz;exact Z.
- destruct(YgSx _ _ _ _ _ _ Safe B0 T0 P0 G0 S0 _ _ eq_refl R)as[_ Z].
unfold Yj in *;rewrite <-Mz;exact Z.
Qed.
Theorem YkFX {F} (s t:state 64 F)tab nodes leaf p g left right test val :
Yca5 tab nodes leaf 0 ->YdXN tab nodes p g(if bool_decide(left=leaf)then right else left) ->
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "leaf")leaf ->
Yfa s nodes leaf 0 p -> Yfa s nodes p 0 g -> Yfa s nodes p 8 left -> Yfa s nodes p 16 right ->
eval s Yahx=Some(ValWord test) -> negb(bool_decide(test=n2w 0))=false ->
evaluate(YafE,s)=(Some(panSem.Return val),t) -> Yj t tab 24=Yj s tab 24.
Proof.
intros Leaf Safe T B L Mp Mg Ml Mr Guard No E.
change(evaluate(Seq(If Yahx(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaaQ)Ybxt,s)=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Guard in E;cbn[ValWord]in E;rewrite No in E.
destruct(evaluate(YaaQ,s))as[[r|]u]eqn:Rep in E.
{ injection E as -> ->;exact(False_ind _(Yih YaaQ eq_refl _ _ _ Rep)). }
pose proof(YkGR _ _ _ _ _ _ _ _ _ Safe T B L Mp Mg Ml Mr Rep)as Count.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Ybl(strlit "t")YaaQ eq_refl _ _ _ Rep Logic.I);exact T).
assert(Lu:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite(Ybl(strlit "leaf")YaaQ eq_refl _ _ _ Rep Logic.I);exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite(Ybl(strlit "nodes")YaaQ eq_refl _ _ _ Rep Logic.I);exact B).
unfold Yj;rewrite(YeZv _ _ _ _ _ _ Tu Lu(YBj u _ _ _(n2w 0)Bu Lu)E).
- exact Count.
- exact Leaf.
- frame_offsets.
Qed.
End QbFr.

Module QbMQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Lemma Yhhx {F} (s:state 64 F)tab idx:
Ya s(strlit "t")tab -> Ya s(strlit "leaf")idx ->Yaj s tab 56 idx ->
eval s Yahx=Some(ValWord(n2w 1)).
Proof.
intros T I[D R];change(eval s(Cmp Equal(Var Local(strlit "leaf")) (YeB 56))=Some(ValWord(n2w 1))).
cbn[eval];rewrite I,(Ydn s tab 56 idx T D R);cbn[ValWord word_cmp].
assert(Same:bool_decide(idx=idx)=true)by(apply bool_decide_spec;reflexivity);rewrite Same;reflexivity.
Qed.

Theorem YkFN {F} (s t:state 64 F)tab nodes idx free cap ret:
YuJ tab nodes cap ->w2n idx<=cap -> Ya s(strlit "t")tab ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")idx ->
Yaj s tab 56 idx ->Yaj s tab 72 free ->
evaluate(YafE,s)=(Some(panSem.Return ret),t) ->
Yaj t tab 56(n2w 0) /\ Yaj t tab 72 idx /\
Yfa t nodes idx 0 free /\
(forall addr,addr<>(tab+n2w 56)%w -> addr<>(tab+n2w 72)%w ->addr<>YbJ nodes idx(n2w 0) ->
memory t addr=memory s addr).
Proof.
intros Sep Ix T B I Root Free Run.
pose proof(Yhhx s tab idx T I Root)as Test.
change(evaluate(Seq(If Yahx(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaaQ)Ybxt,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Test in Run.
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)),s))as[[r|]u]eqn:Clear in Run.
{ injection Run as -> ->;exfalso;exact(Yih(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))eq_refl _ _ _ Clear). }
destruct(YbE s u _(panLang.Const(n2w 0))_(n2w 0) (Ybc s _ _(n2w 56)T)eq_refl Clear)as(_ & RootU & OtherU).
destruct(YcM _ _ _ _ _ _ Run)as(v & Chain & Tail).
pose proof(proj1(Ybi _ _ _ _ Clear))as Lu.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "leaf")idx)by(unfold Ya;rewrite Lu;exact I).
assert(Du:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Clear)).
assert(Fu:eval u(YeB 72)=Some(ValWord free)).
{ apply(Ydn u tab 72 free Tu);[rewrite Du;exact(proj1 Free)|unfold Yj;rewrite OtherU;[exact(proj2 Free)|frame_offsets]]. }
destruct(YbE _ _ _ _ _ _(YBj u _ _ _(n2w 0)Bu Iu)Fu Chain)as(_ & Link & OtherV).
pose proof(proj1(Ybi _ _ _ _ Chain))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Iv:Ya v(strlit "leaf")idx)by(unfold Ya;rewrite Lv;exact Iu).
destruct(YcM _ _ _ _ _ _ Tail)as(z & Head & End).
destruct(YbE v z _(Var Local(strlit "leaf"))_ _(Ybc v _ _(n2w 72)Tv)Iv Head)as(_ & New & OtherZ).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
assert(Dom:memaddrs z=memaddrs u)by(rewrite(proj1(evaluate_invariants _ _ _ _ Head)),(proj1(evaluate_invariants _ _ _ _ Chain));reflexivity).
assert(F56:(tab+n2w 56)%w<>YbJ nodes idx(n2w 0))by exact(Yyl tab nodes cap idx(n2w 0)56 Sep Ix ltac:(reflexivity)ltac:(reflexivity)).
assert(F72:(tab+n2w 72)%w<>YbJ nodes idx(n2w 0))by exact(Yyl tab nodes cap idx(n2w 0)72 Sep Ix ltac:(reflexivity)ltac:(reflexivity)).
split;[split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dom,Du;exact(proj1 Root)|change(memory z(tab+n2w 56)%w=panSem.Word(n2w 0));rewrite OtherZ,OtherV;[exact RootU|exact F56|frame_offsets]]|].
split;[split;[change(memaddrs z(tab+n2w 72)%w);rewrite Dom,Du;exact(proj1 Free)|exact New]|].
split;[change(memory z(YbJ nodes idx(n2w 0))=panSem.Word free);rewrite OtherZ by congruence;exact Link|].
intros addr A B' C;change(memory z addr=memory s addr);rewrite OtherZ,OtherV,OtherU by assumption;reflexivity.
Qed.
End QbMQ.

Module Qav1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Lemma YdCL {F} (s:state 64 F)pos :
Ya s(strlit "pos")pos ->Ya s(strlit "count")pos ->
evaluate(Y0U,s)=(None,s).
Proof.
intros P C;rewrite evaluate_eqn;cbn[Y0U YaGk site Yh guestFn_htab_del panLang.body evaluate_body eval].
rewrite P,C;cbn[ValWord word_cmp].
assert(Same:bool_decide(pos=pos)=true)by(apply bool_decide_spec;reflexivity);rewrite Same.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem YkGJ {F} (s t:state 64 F)tab nodes idx free cap ret :
YuJ tab nodes cap -> w2n idx<=cap ->Ya s(strlit "t")tab ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")idx ->Ya s(strlit "pos")(n2w 0) ->
Yaj s tab 24(n2w 1) ->Yaj s tab 56 idx ->Yaj s tab 72 free ->
evaluate(YaGk,s)=(Some(panSem.Return ret),t) ->
Yaj t tab 24(n2w 0) /\ Yaj t tab 56(n2w 0) /\
Yaj t tab 72 idx /\ Yfa t nodes idx 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w -> a<>YbJ nodes idx(n2w 0) -> memory t a=memory s a).
Proof.
intros Sep Ix T B I P Count Root Free Run.
pose proof(Ydn s tab 24(n2w 1)T(proj1 Count) (proj2 Count))as Read.
rewrite YdoQ in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & V & Rest & ->).
cbn[YcMz eval extra.OPT_MMAP]in V;rewrite Read in V;change(Some(ValWord(n2w 0))=Some v)in V;injection V as <-.
set(start:=set_var(strlit "count")(ValWord(n2w 0))s)in *.
assert(C:Ya start(strlit "count")(n2w 0))by apply YaS.
assert(Ts:Ya start(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(YdCL start(n2w 0)ltac:(apply Yav;[discriminate|exact P])C)in Rest.
destruct(YcM _ _ _ _ _ _ Rest)as(u & Put & Repair).
destruct(YbE start u _(Var Local(strlit "count"))_ _(Ybc _ _ _(n2w 24)Ts)C Put)as(_ & New & Frame).
pose proof(proj1(Ybi _ _ _ _ Put))as L.
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as D.
assert(R:Yaj u tab 56 idx)by(split;[rewrite D;exact(proj1 Root)|unfold Yj;rewrite Frame by frame_offsets;exact(proj2 Root)]).
assert(F0:Yaj u tab 72 free)by(split;[rewrite D;exact(proj1 Free)|unfold Yj;rewrite Frame by frame_offsets;exact(proj2 Free)]).
destruct(YkFN u last tab nodes idx free cap ret Sep Ix ltac:(unfold Ya;rewrite L;exact Ts)
ltac:(unfold Ya;rewrite L;apply Yav;[discriminate|exact B])
ltac:(unfold Ya;rewrite L;apply Yav;[discriminate|exact I])R F0 Repair)
as(Zero & Head & Link & Other).
split;[split;[change(memaddrs last(tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),D;exact(proj1 Count)|]|split;[exact Zero|split;[exact Head|split;[exact Link|]]]].
- change(memory last(tab+n2w 24)%w=panSem.Word(n2w 0));rewrite Other;[exact New|frame_offsets|frame_offsets|exact(YcMy tab nodes cap idx(n2w 0)Sep Ix ltac:(reflexivity))].
- intros a A B' C' N;change(memory last a=memory s a);rewrite Other,Frame by assumption;reflexivity.
Qed.
End Qav1.

Module QbRF.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Lemma YcVY {F} (s t:state 64 F)key :
key<>strlit "b" -> evaluate(leaf_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Diff E.
let p:=eval cbv[leaf_body Yh guestFn_htab_find_leaf panLang.body]in leaf_body in change leaf_body with p in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e)as[v|]end;try discriminate E.
destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in *;destruct(evaluate(Seq p q,inner))as[r u]eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g)as[[[w]| | ]|]in R end;try discriminate R.
destruct(negb _)in R.
- rewrite(evaluate_eqn panLang.Break)in R;injection R as <-.
change(FLOOKUP(res_var(locals inner) (strlit "b",FLOOKUP(locals s) (strlit "b")))key=FLOOKUP(locals s)key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(Yih q eq_refl _ _ _ R)end.
Qed.

Lemma YjrX {F} (s t:state 64 F)nodes bits live tag i :
Yqv s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits -> Ya s(strlit "n")i -> live i ->
evaluate(Yzz,s)=(None,t) -> exists leaf,Ya t(strlit "n")leaf /\ live leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change Yzz with(While(YAG(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YAG(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as <-;exists i;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YmW res=true -> exists child,live child /\ Ya u(strlit "n")child /\
Yqv u nodes bits live tag /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag & _ & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(Ya5P(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff & _);contradiction.
- destruct(Edges Ne)as(l & h & L & H & VL & VH & _).
destruct(Ya5P(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_ & [->| ->]).
all:lazymatch goal with |-context[set_var _(ValWord ?child)_]=>exists child end;
split;[assumption|split;[apply YaS|split;[exact O|split;apply Yav;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold Ya;rewrite(YcVY _ _(strlit "n")ltac:(discriminate)E);exact I|exact Live].
Qed.

Import Qgn QX4 QcD Qav QaX QaI.
Theorem YjyJ {F} (s t:state 64 F)tab bytes nodes root live tag ret :
Ya s(strlit "t")tab -> Yaj s tab 0 bytes -> Yaj s tab 40 nodes ->
Yaj s tab 56 root -> Yqv s nodes(bytes*n2w 8)%w live tag -> live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i.
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & last & Read & Body & ->).
change(eval s YaDs=Some bits)in Read;unfold YaDs in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydn s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & mid & Read & Tail & ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydn one tab 40 nodes ltac:(apply Yav;[discriminate|exact T])D40 H40)in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & fin & Read & Run & ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydn two tab 56 root ltac:(repeat(apply Yav;[discriminate|]);exact T)D56 H56)in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root)two)in *.
destruct(Ydl Yzz(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y6X(strlit "t")Yzz eq_refl a b _ R)))Run)as(u & Loop & End).
destruct(YjrX entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf & L & Valid).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End QbRF.

Module QcBL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qav1 QbRF QgP Qac.
Lemma Ycvj {F} g p(s t:state 64 F):
evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;
cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E;destruct(negb _)in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.

Theorem YlcA {F} (s t:state 64 F)tab nodes root bytes pos:
code s=Yi ->Ya s(strlit "t")tab ->Yaj s tab 0 bytes ->
Yaj s tab 40 nodes ->Yaj s tab 56 root ->
Yqv s nodes(bytes*n2w 8)%w(fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
Yfa s nodes root 16 pos ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(entry fin:state 64 F),Yl entry=Yl s /\ Yl fin=Yl t /\
Ya entry(strlit "t")tab /\Ya entry(strlit "leaf")root /\Ya entry(strlit "nodes")nodes /\
Ya entry(strlit "pos")pos /\evaluate(YaGk,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Pos Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in * end.
destruct(YjyJ findst z tab bytes nodes root(fun i=>i=root) (fun _=>(bytes*n2w 8)%w)val eq_refl Len Ns Root Tree eq_refl Call)as(i & -> & ->).
pose proof(YzV findst z _ Code Call)as F1.
apply Ycvj in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in * end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")root)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ K)as(args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in * end.
pose proof(YZc cmpentry cmp _ Ck Compare)as F2.
apply Ycvj in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in * end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yav;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")root)by(apply Yav;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & last & Read & More & ->).
change(eval compared(YeB 40)=Some ptr)in Read.
assert(Ptr:Yaj compared tab 40 nodes)by(unfold Yaj,Yj;rewrite Mem,Dom;exact Ns).
rewrite(Ydn _ _ _ _ Tc(proj1 Ptr) (proj2 Ptr))in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared)in *.
destruct(returned_decl _ _ _ _ _ _ _ More)as(p & fin & ReadPosition & Final & ->).
assert(Ip:Ya pre(strlit "leaf")root)by(apply Yav;[discriminate|exact Ic]).
assert(P:Yfa pre nodes root 16 pos)by(unfold Yfa;change(memory pre)with(memory compared);rewrite Mem;exact Pos).
destruct p as[[w]| | ];[| |];pose proof(Yb2V pre(strlit "leaf")nodes root 16 pos _(YaS _ _ _)Ip P ReadPosition)as Eq;try discriminate Eq.
injection Eq as ->.
exists(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Fr|split;[reflexivity|]].
split;[apply Yav;[discriminate|apply Yav;[discriminate|exact Tc]]|split;[apply Yav;[discriminate|exact Ip]|split;[apply Yav;[discriminate|apply YaS]|split;[apply YaS|exact Final]]]].
Qed.
End QcBL.

Module QPp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qav1 QbRF QgP Qac.
Import QcBL.
Theorem YeT2 {F} (s t:state 64 F)tab nodes root bytes free cap:
code s=Yi ->Ya s(strlit "t")tab ->YuJ tab nodes cap ->w2n root<=cap ->
Yaj s tab 0 bytes ->Yaj s tab 40 nodes ->Yaj s tab 56 root ->
Yaj s tab 24(n2w 1) ->Yaj s tab 72 free ->
Yqv s nodes(bytes*n2w 8)%w(fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
Yfa s nodes root 16(n2w 0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yaj t tab 24(n2w 0) /\Yaj t tab 56(n2w 0) /\Yaj t tab 72 root /\
Yfa t nodes root 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>YbJ nodes root(n2w 0) ->memory t a=memory s a).
Proof.
intros Code T Sep Ix Len Ns Root Count Free O Pos Run.
destruct(YlcA s t tab nodes root bytes(n2w 0)Code T Len Ns Root O Pos Run)
as(entry & fin & FE & FT & Te & Le & Ne & Pe & Stage).
pose proof(f_equal(@memory 64 F)FE:memory entry=memory s)as ME.
pose proof(f_equal(@memaddrs 64 F)FE:memaddrs entry=memaddrs s)as DE.
pose proof(f_equal(@memory 64 F)FT:memory fin=memory t)as MT.
pose proof(f_equal(@memaddrs 64 F)FT:memaddrs fin=memaddrs t)as DT.
assert(At:forall off w,Yaj s tab off w -> Yaj entry tab off w)
by(unfold Yaj,Yj;intros;rewrite ME,DE;assumption).
pose proof(YkGJ entry fin tab nodes root free cap _ Sep Ix Te Ne Le Pe
(At _ _ Count) (At _ _ Root) (At _ _ Free)Stage)as Removed.
unfold Yaj,Yfa,Yj in *;rewrite MT,DT,ME in Removed;exact Removed.
Qed.
End QPp.

Module QawE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qd0 Qav1.
Definition YcZS key:exp 64:=Op Add[Var Local(strlit "order");Panop Mul[Var Local key;panLang.Const(n2w 8)]].
Lemma YdIV {F} (s:state 64 F)order key i:
Ya s(strlit "order")order ->Ya s key i ->
eval s(YcZS key)=Some(ValWord(Ye8 order i)).
Proof.
intros O I;cbn[YcZS eval extra.OPT_MMAP];rewrite O,I;
change(Some(ValWord(order+((i*n2w 8)+n2w 0))%w)=Some(ValWord(Ye8 order i)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Ye7X:=match Y0U with If _(Dec _ _ _(Dec _ _ _ p))_=>p|_=>panLang.Skip end.
Definition Ylb1:=Dec(strlit "moved")One(panLang.Load One(YcZS(strlit "count")))Ye7X.
Definition YdXi:=Dec(strlit "order")One(YeB 48)Ylb1.
Lemma Ye7V:Y0U=If(Cmp NotEqual(Var Local(strlit "pos"))(Var Local(strlit "count")))YdXi panLang.Skip.
Proof. reflexivity. Qed.

Lemma Ye7W {F} (s t:state 64 F)tab nodes order pos last moved:
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "pos")pos ->
Ya s(strlit "count")last ->Yaj s tab 48 order ->
memory s(Ye8 order last)=panSem.Word moved ->
evaluate(Y0U,s)=(None,t) ->
forall addr,(addr<>Ye8 order pos ->addr<>YbJ nodes moved(n2w 16) ->memory t addr=memory s addr) /\
(memory t addr=memory s addr \/memory t addr=panSem.Word pos \/memory t addr=panSem.Word moved).
Proof.
intros T B P C[D Ord]Old Run cell.
destruct(decide(pos=last))as[->|Ne].
{ rewrite(YdCL s last P C)in Run;injection Run as <-;auto. }
rewrite Ye7V,evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite P,C in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(YdXi,s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(ptr & fin & Read & Next & ->).
change(eval s(YeB 48)=Some ptr)in Read;rewrite(Ydn _ _ _ _ T D Ord)in Read;injection Read as <-.
set(one:=set_var(strlit "order")(ValWord order)s)in *.
destruct(YdH _ _ _ _ _ _ Next)as(v & out & Read & Stores & ->).
assert(Co:Ya one(strlit "count")last)by(apply Yav;[discriminate|exact C]).
change(eval one(panLang.Load One(YcZS(strlit "count")))=Some v)in Read.
cbn[eval]in Read;rewrite(YdIV one order _ last(YaS _ _ _)Co)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
change(memory one)with(memory s)in Read;rewrite Old in Read;injection Read as <-.
set(two:=set_var(strlit "moved")(ValWord moved)one)in *.
assert(O:Ya two(strlit "order")order)by(apply Yav;[discriminate|apply YaS]).
assert(P2:Ya two(strlit "pos")pos)by(repeat(apply Yav;[discriminate|]);exact P).
assert(B2:Ya two(strlit "nodes")nodes)by(repeat(apply Yav;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn[Ye7X Y0U YaGk site Yh guestFn_htab_del panLang.body evaluate_body]in Stores;rewrite fix_clock_evaluate in Stores.
change(set_var(strlit "moved")(Val(Word moved))one)with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two))as[[rr|]u]eqn:First in Stores end;try discriminate Stores.
destruct(YbE two u _(Var Local(strlit "moved"))_ _(YdIV two order _ pos O P2) (YaS _ _ _)First)as(_ & Written & Rest).
pose proof(proj1(Ybi _ _ _ _ First))as L.
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite L;exact B2).
assert(Mu:Ya u(strlit "moved")moved)by(unfold Ya;rewrite L;exact(YaS one _ _)).
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite L;exact P2).
destruct(YbE u out _(Var Local(strlit "pos"))_ _(YBj u _ _ _(n2w 16)Bu Mu)Pu Stores)as(_ & Second & Frame).
split;[intros A B';change(memory out cell=memory s cell);rewrite Frame,Rest by assumption;reflexivity|].
change(memory out cell=memory s cell \/memory out cell=Word pos \/memory out cell=Word moved).
destruct(decide(cell=YbJ nodes moved(n2w 16)))as[->|Other];[auto|rewrite Frame by exact Other].
destruct(decide(cell=Ye8 order pos))as[->|Diff];[auto|rewrite Rest by exact Diff;left;reflexivity].
Qed.
End QawE.

Module QiL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Definition YjY {F} (s:state 64 F)nodes i off:word 64:=
match memory s(YbJ nodes i(n2w off))with Word w=>w end.
Lemma YbhC {F} (s:state 64 F)nodes i off:
Yfa s nodes i off(YjY s nodes i off).
Proof. unfold Yfa,YjY;destruct(memory s _);reflexivity. Qed.
Definition YboX(tab nodes i:word 64)off:=bool_decide((tab+n2w 24)%w<>YbJ nodes i(n2w off)).
Definition YcK9 {F} (s:state 64 F)tab nodes leaf(test:word 64):bool:=
YboX tab nodes leaf 0 &&
(negb(bool_decide(test=n2w 0)) ||
let p:=YjY s nodes leaf 0 in let g:=YjY s nodes p 0 in
let l:=YjY s nodes p 8 in let sib:=if bool_decide(l=leaf)then YjY s nodes p 16 else l in
YboX tab nodes sib 0 && YboX tab nodes g 8 && YboX tab nodes g 16 && YboX tab nodes p 0).
Lemma YhZh {F} (s t:state 64 F)tab nodes leaf test v:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
eval s Yahx=Some(ValWord test) ->YcK9 s tab nodes leaf test=true ->
evaluate(YafE,s)=(Some(panSem.Return v),t) ->Yj t tab 24=Yj s tab 24.
Proof.
intros T B L G Safe Run;unfold YcK9 in Safe;apply Bool.andb_true_iff in Safe as[Leaf Other].
unfold YboX in Leaf;apply bool_decide_spec in Leaf.
destruct(negb(bool_decide(test=n2w 0)))eqn:D.
- exact(YgYD s t tab leaf _ test v T L(YBj s _ _ _(n2w 0)B L)Leaf G D Run).
- cbn[orb]in Other.
eapply YkFX;[exact Leaf| |exact T|exact B|exact L|apply YbhC|apply YbhC|apply YbhC|apply YbhC|exact G|exact D|exact Run].
repeat rewrite Bool.andb_true_iff in Other;unfold YboX in Other;repeat rewrite bool_decide_spec in Other.
unfold YdXN;tauto.
Qed.
End QiL.

Module QaXC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QiL Qasd.
Lemma Yeep tab nodes cap i off:YuJ tab nodes cap ->w2n i<=cap ->off<32 ->
YboX tab nodes i off=true.
Proof.
intros Sep I O;apply bool_decide_spec;apply(YcMy tab nodes cap);[exact Sep|exact I|].
rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia].
Qed.
Theorem YhOu {F} (s:state 64 F)tab nodes leaf test cap:
YuJ tab nodes cap ->w2n leaf<=cap ->
(test=n2w 0 ->let p:=YjY s nodes leaf 0 in let g:=YjY s nodes p 0 in
let l:=YjY s nodes p 8 in let sib:=if bool_decide(l=leaf)then YjY s nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap) ->YcK9 s tab nodes leaf test=true.
Proof.
intros Sep Leaf Bounds;unfold YcK9;apply Bool.andb_true_iff;split;[apply(Yeep _ _ cap);[exact Sep|exact Leaf|lia]|].
destruct(bool_decide(test=n2w 0))eqn:E;[apply bool_decide_spec in E|reflexivity].
cbn[negb orb];destruct(Bounds E)as(P & G & S).
repeat rewrite Bool.andb_true_iff;repeat split;apply(Yeep _ _ cap);assumption || lia.
Qed.
End QaXC.

Module Qapk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QiL.
Definition Yc5p:=match YafE with Seq p _=>p|_=>panLang.Skip end.
Lemma Yd0B {F} (s t:state 64 F)v:evaluate(YafE,s)=(Some(panSem.Return v),t) ->
exists nodes leaf test,Ya s(strlit "nodes")nodes /\Ya s(strlit "leaf")leaf /\eval s Yahx=Some(ValWord test).
Proof.
intros Run;change(evaluate(Seq Yc5p Ybxt,s)=(Some(panSem.Return v),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yc5p,s))as[[out|]u]eqn:C in Run.
{ injection Run as -> <-;exfalso;exact(Yih Yc5p eq_refl _ _ _ C). }
assert(G:exists w,eval s Yahx=Some(ValWord w)).
{ change(evaluate(If Yahx(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))YaaQ,s)=(None,u))in C.
rewrite(evaluate_eqn(If _ _ _))in C;cbn[evaluate_body]in C.
destruct(eval s Yahx)as[[[w]| | ]|]eqn:G;try discriminate C;exists w;reflexivity. }
destruct G as[test G];destruct(YcM _ _ _ _ _ _ Run)as(x & Store & _).
assert(Inputs:exists nodes leaf,Ya u(strlit "nodes")nodes /\Ya u(strlit "leaf")leaf).
{ change(evaluate(panLang.Store(YGC(strlit "leaf")(n2w 0))(YeB 72),u)=(None,x))in Store.
rewrite evaluate_eqn in Store;cbn[evaluate_body YGC eval extra.OPT_MMAP]in Store.
destruct(FLOOKUP(locals u)(strlit "nodes"))as[[[nodes]| | ]|]eqn:N;
destruct(FLOOKUP(locals u)(strlit "leaf"))as[[[leaf]| | ]|]eqn:L;try discriminate Store.
exists nodes,leaf;auto. }
destruct Inputs as(nodes & leaf & N & L);exists nodes,leaf,test;split;[|split;[|exact G]];
unfold Ya in *;[rewrite <-(Ybl(strlit "nodes")Yc5p eq_refl s u None C I)|rewrite <-(Ybl(strlit "leaf")Yc5p eq_refl s u None C I)];assumption.
Qed.
End Qapk.

Module Qki.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qd0 Qav1.
Import Qae QawE QaXC QiL.
Lemma YMs(order pos:word 64)cap:
w2n order+(cap+1)*8<=w2n Yy ->w2n pos<=cap ->
w2n(Ye8 order pos)=w2n order+w2n pos*8.
Proof.
intros Room Ix;change(w2n order+(cap+1)*8<=2952790016)in Room.
unfold Ye8,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YaNa tab nodes order cap i moved pos off:
YlR tab nodes order cap ->w2n i<=cap ->w2n moved<=cap ->w2n pos<=cap ->off<32 ->
YbJ nodes i(n2w off)<>Ye8 order pos /\
(off<>16 ->YbJ nodes i(n2w off)<>YbJ nodes moved(n2w 16)).
Proof.
intros(Lo & NR & OR)Ix M P O.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(YbJ nodes i(n2w off))=w2n nodes+w2n i*32+off)by(rewrite(YqO nodes i(n2w off)cap Fit Ix ltac:(lia)),Of;reflexivity).
split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite A,(YMs order pos cap OR P)in Eq;lia.
- intros Ne Eq;apply(f_equal w2n)in Eq;rewrite A,(YqO nodes moved(n2w 16)cap Fit M ltac:(reflexivity))in Eq.
change(w2n(n2w 16:word 64))with 16 in Eq;destruct(N.lt_trichotomy(w2n i) (w2n moved))as[Less|[Same|More]];lia.
Qed.
Definition Yao8 {F} (s:state 64 F)nodes leaf cap :=
let p:=YjY s nodes leaf 0 in let g:=YjY s nodes p 0 in let l:=YjY s nodes p 8 in
let sib:=if bool_decide(l=leaf)then YjY s nodes p 16 else l in
w2n p<=cap /\ w2n g<=cap /\ w2n sib<=cap.
Theorem YfFY {F} (s t:state 64 F)tab nodes order pos last moved leaf cap:
YlR tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "count")last ->
Yaj s tab 48 order ->memory s(Ye8 order last)=panSem.Word moved ->
Yao8 s nodes leaf cap -> evaluate(Y0U,s)=(None,t) ->
Yao8 t nodes leaf cap.
Proof.
intros R P M I T B L C Ord Last Old Run.
pose proof(Ye7W s t tab nodes order pos last moved T B L C Ord Last Run)as Changed.
assert(Same:forall i off,w2n i<=cap ->off<32 ->off<>16 ->YjY t nodes i off=YjY s nodes i off).
{ intros i off Ix Small Ne;destruct(YaNa _ _ _ _ _ _ _ _ R Ix M P Small)as(A & D).
unfold YjY;rewrite(proj1(Changed _)A(D Ne));reflexivity. }
unfold Yao8 in *;cbv zeta in *.
rewrite(Same leaf 0 I ltac:(reflexivity)ltac:(discriminate)).
set(p:=YjY s nodes leaf 0)in *;destruct Old as(Parent & Grand & Sibling).
rewrite(Same p 0 Parent ltac:(reflexivity)ltac:(discriminate)),(Same p 8 Parent ltac:(reflexivity)ltac:(discriminate)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(YjY s nodes p 8=leaf));[|exact Sibling].
destruct(proj2(Changed(YbJ nodes p(n2w 16))))as[Eq|[Eq|Eq]];unfold YjY in *;rewrite Eq;assumption.
Qed.
End Qki.

Module QcpD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.




Fixpoint bounded_write_block(keys:list mlstring)(p:prog 64):bool:=
match p with Seq a b|If _ a b=>bounded_write_block keys a && bounded_write_block keys b
|panLang.Store _(Var Local k)=>List.existsb(fun x=>bool_decide(k=x))keys
|panLang.Return _|panLang.Skip=>true|_=>false end.
End QcpD.

Module QcBM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qd0 Qav1.
Import Qae QawE QaXC QiL.
Import Qapk Qki QcpD Qasd.
Theorem YjKJ {F} (s t:state 64 F)tab nodes order pos current moved leaf root cap ret:
YlR tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->Ya s(strlit "pos")pos ->
Yaj s tab 48 order ->Yaj s tab 56 root ->Yaj s tab 24 current ->
memory s(Ye8 order(current-n2w 1)%w)=panSem.Word moved ->
(leaf<>root ->Yao8 s nodes leaf cap) ->
evaluate(YaGk,s)=(Some(panSem.Return ret),t) ->
Yaj t tab 24(current-n2w 1)%w.
Proof.
intros R P M I T B L Pos Ord Root Count Last Bounds Run.
pose proof R as(Lo & NR & OR).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
pose proof(Ydn s tab 24 current T(proj1 Count) (proj2 Count))as Read.
rewrite YdoQ in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & V & Rest & ->).
cbn[YcMz eval extra.OPT_MMAP]in V;rewrite Read in V;injection V as <-.
set(last:=(current-n2w 1)%w)in *;set(start:=set_var(strlit "count")(ValWord last)s)in *.
assert(Ts:Ya start(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bs:Ya start(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B]).
assert(Ps:Ya start(strlit "pos")pos)by(apply Yav;[discriminate|exact Pos]).
assert(Cs:Ya start(strlit "count")last)by apply YaS.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y0U,start))as[[r|]u]eqn:Sh in Rest.
{ injection Rest as -> ->;exfalso;exact(Yih Y0U eq_refl _ _ _ Sh). }
assert(Kept:forall k w,Ya start k w -> framed k Y0U=true ->Ya u k w).
{ intros k w H Safe;unfold Ya;rewrite(Ybl k Y0U Safe _ _ _ Sh Logic.I);exact H. }
assert(Tu:Ya u(strlit "t")tab)by exact(Kept _ _ Ts eq_refl).
destruct(YcM _ _ _ _ _ _ Rest)as(z & Put & Repair).
destruct(YbE u z _(Var Local(strlit "count"))_ _(Ybc u _ _(n2w 24)Tu) (Kept _ _ Cs eq_refl)Put)as(_ & Written & Other).
pose proof(proj1(Ybi _ _ _ _ Put))as Loc.
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Loc;exact Tu).
assert(Bz:Ya z(strlit "nodes")nodes)by(unfold Ya;rewrite Loc;exact(Kept _ _ Bs eq_refl)).
assert(Lz:Ya z(strlit "leaf")leaf)by(unfold Ya;rewrite Loc;exact(Kept(strlit "leaf")leaf ltac:(apply Yav;[discriminate|exact L])eq_refl)).
assert(Dz:memaddrs z=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Sh));reflexivity).
assert(Rz:Yaj z tab 56 root).
{ split;[rewrite Dz;exact(proj1 Root)|unfold Yj;rewrite Other by frame_offsets].
rewrite(proj1(Ye7W start u tab nodes order pos last moved Ts Bs Ps Cs Ord Last Sh _)).
- exact(proj2 Root).
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs order pos cap OR P)in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64))with 56 in Eq;
change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt order);rewrite N.mod_small in Eq by lia;lia.
- exact(Yyl tab nodes cap moved(n2w 16)56 Sep M ltac:(reflexivity)ltac:(reflexivity)). }
destruct(Yd0B z fin ret Repair)as(bn & id & test & BB & LL & G).
unfold Ya in BB,LL;rewrite Bz in BB;rewrite Lz in LL;injection BB as <-;injection LL as <-.
assert(Safe:YcK9 z tab nodes leaf test=true).
{ apply(YhOu z tab nodes leaf test cap Sep I);intro Zero.
assert(Ne:leaf<>root)by(intros <-;rewrite(Yhhx z tab leaf Tz Lz Rz)in G;rewrite Zero in G;discriminate).
pose proof(YfFY start u tab nodes order pos last moved leaf cap R P M I Ts Bs Ps Cs Ord Last(Bounds Ne)Sh)as Old.
assert(K:forall i off,w2n i<=cap ->off<32 ->YjY z nodes i off=YjY u nodes i off).
{ intros i off Ix Small;unfold YjY;rewrite Other;[reflexivity|intro Eq;pose proof(Yeep tab nodes cap i off Sep Ix Small)as H;unfold YboX in H;apply bool_decide_spec in H;congruence]. }
change(Yao8 z nodes leaf cap);unfold Yao8 in *;cbv zeta in *.
rewrite(K leaf 0 I ltac:(reflexivity));set(p:=YjY u nodes leaf 0)in *.
destruct Old as(Bound & GBound & SBound);rewrite(K p 0 Bound ltac:(reflexivity)),(K p 8 Bound ltac:(reflexivity)),(K p 16 Bound ltac:(reflexivity));auto. }
split;[change(memaddrs fin(tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),Dz;exact(proj1 Count)|].
change(Yj fin tab 24=Word last);rewrite(YhZh z fin tab nodes leaf test ret Tz Bz Lz G Safe Repair);exact Written.
Qed.
End QcBM.

Module QOt.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QbRF.
Lemma YdkI {F} (s t:state 64 F)nodes i bits b :
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")i -> Ya s(strlit "keybits")bits ->
Ykm s nodes i 24 b ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->b=bits.
Proof.
intros B I Bits(Val & Dom)E.
pose proof(Yar9 s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|discriminate E].
set(u:=set_var(strlit "b") (ValWord b)s)in *.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yav;[discriminate|exact Bits]).
change(set_locals(locals s |+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- now apply bool_decide_spec in Same.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(Yih q eq_refl _ _ _ Body)end.
Qed.
Lemma YjrY {F} (s t:state 64 F)nodes bits live tag i :
Yqv s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits -> Ya s(strlit "n")i -> live i ->
evaluate(Yzz,s)=(None,t) -> exists leaf,Ya t(strlit "n")leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change Yzz with(While(YAG(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YmW res=true -> exists child,live child /\ Ya u(strlit "n")child /\
Yqv u nodes bits live tag /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag & _ & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(Ya5P(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff & _);contradiction.
- destruct(Edges Ne)as(l & h & L & H & VL & VH & _).
destruct(Ya5P(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_ & [->| ->]).
all:lazymatch goal with |-context[set_var _(ValWord ?child)_]=>exists child end;
split;[assumption|split;[apply YaS|split;[exact O|split;apply Yav;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold Ya;rewrite(YcVY _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YdkI(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.

Import Qgn QX4 QcD Qav QaX QaI.
Theorem Yakb {F} (s t:state 64 F)tab bytes nodes root live tag ret :
Ya s(strlit "t")tab -> Yaj s tab 0 bytes -> Yaj s tab 40 nodes ->
Yaj s tab 56 root -> Yqv s nodes(bytes*n2w 8)%w live tag -> live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & last & Read & Body & ->).
change(eval s YaDs=Some bits)in Read;unfold YaDs in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydn s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & mid & Read & Tail & ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydn one tab 40 nodes ltac:(apply Yav;[discriminate|exact T])D40 H40)in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & fin & Read & Run & ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydn two tab 56 root ltac:(repeat(apply Yav;[discriminate|]);exact T)D56 H56)in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root)two)in *.
destruct(Ydl Yzz(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y6X(strlit "t")Yzz eq_refl a b _ R)))Run)as(u & Loop & End).
destruct(YjrY entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End QOt.

Module QcBN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qav1 QbRF QgP Qac.
Import QcBL QOt QiL.
Theorem YjTM {F} (s t:state 64 F)tab nodes root bytes live tag:
code s=Yi ->Ya s(strlit "t")tab ->Yaj s tab 0 bytes ->
Yaj s tab 40 nodes ->Yaj s tab 56 root ->
Yqv s nodes(bytes*n2w 8)%w live tag -> live root ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf(entry fin:state 64 F),live leaf /\ leaf<>n2w 0 /\ tag leaf=(bytes*n2w 8)%w /\ Yl entry=Yl s /\ Yl fin=Yl t /\
Ya entry(strlit "t")tab /\Ya entry(strlit "leaf")leaf /\Ya entry(strlit "nodes")nodes /\
Ya entry(strlit "pos")(YjY s nodes leaf 16) /\evaluate(YaGk,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Live Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in * end.
destruct(Yakb findst z tab bytes nodes root live tag val eq_refl Len Ns Root Tree Live Call)as(i & -> & Valid & Terminal).
pose proof(YzV findst z _ Code Call)as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st)in Tail end.
assert(ReadZero:Ya checked(strlit "leaf")(n2w 0))by apply YaS.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval]in Tail;rewrite ReadZero in Tail;cbn[ValWord word_cmp]in Tail.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;destruct(_<=?_)in Tail;discriminate Tail. }
destruct Terminal as[Z|Terminal];[contradiction|].
apply Ycvj in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in * end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")i)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ K)as(args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in * end.
pose proof(YZc cmpentry cmp _ Ck Compare)as F2.
apply Ycvj in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in * end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yav;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")i)by(apply Yav;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & last & Read & More & ->).
change(eval compared(YeB 40)=Some ptr)in Read.
assert(Ptr:Yaj compared tab 40 nodes)by(unfold Yaj,Yj;rewrite Mem,Dom;exact Ns).
rewrite(Ydn _ _ _ _ Tc(proj1 Ptr) (proj2 Ptr))in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared)in *.
destruct(returned_decl _ _ _ _ _ _ _ More)as(p & fin & ReadPosition & Final & ->).
assert(Ip:Ya pre(strlit "leaf")i)by(apply Yav;[discriminate|exact Ic]).
set(pos:=YjY s nodes i 16).
assert(P:Yfa pre nodes i 16 pos)by(unfold Yfa;change(memory pre)with(memory compared);rewrite Mem;apply YbhC).
destruct p as[[w]| | ];[| |];pose proof(Yb2V pre(strlit "leaf")nodes i 16 pos _(YaS _ _ _)Ip P ReadPosition)as Eq;try discriminate Eq.
injection Eq as ->.
exists i,(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Valid|split;[exact Nonzero|split;[exact Terminal|]]];split;[exact Fr|split;[reflexivity|]].
split;[apply Yav;[discriminate|apply Yav;[discriminate|exact Tc]]|split;[apply Yav;[discriminate|exact Ip]|split;[apply Yav;[discriminate|apply YaS]|split;[apply YaS|exact Final]]]].
Qed.
End QcBN.

Module QbRG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbFr.
Import Qad QaI QmG Qvx.
Import QbMQ.
Import Qd0 Qav1.
Import Qae QawE QaXC QiL.
Import Qapk Qki QcpD Qasd.
Import QcBM QcBN QgP.
Definition YbXD {F} (s:state 64 F)tab current:Prop:=
exists nodes order root bytes cap live tag moved,
YlR tab nodes order cap /\ Yaj s tab 0 bytes /\Yaj s tab 40 nodes /\
Yaj s tab 48 order /\Yaj s tab 56 root /\
memory s(Ye8 order(current-n2w 1)%w)=panSem.Word moved /\w2n moved<=cap /\
live root /\Yqv s nodes(bytes*n2w 8)%w live tag /\
forall leaf,live leaf ->leaf<>n2w 0 ->tag leaf=(bytes*n2w 8)%w ->
w2n leaf<=cap /\ w2n(YjY s nodes leaf 16)<=cap /\ (leaf<>root ->Yao8 s nodes leaf cap).

Lemma YipX {F} (s t:state 64 F)tab current :
memory t=memory s ->memaddrs t=memaddrs s ->YbXD s tab current ->YbXD t tab current.
Proof.
intros M D;unfold YbXD,Yaj,Yj,Yqv,Ykm,Yfa,Yao8,YjY;rewrite M,D;auto.
Qed.
Theorem YlqF {F} (s t:state 64 F)tab current :
code s=Yi ->Ya s(strlit "t")tab ->Yaj s tab 24 current ->
YbXD s tab current ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yaj t tab 24(current-n2w 1)%w.
Proof.
intros Code T Count(nodes & order & root & bytes & cap & live & tag & moved & R & Len & Ns & Ord & Root & Last & M & Live & O & Indices)Run.
destruct(YjTM s t tab nodes root bytes live tag Code T Len Ns Root O Live Run)
as(leaf & entry & fin & Valid & NZ & Terminal & Fe & Ft & Te & Le & Ne & Pe & Stage).
destruct(Indices leaf Valid NZ Terminal)as(I & P & Links).
pose proof(f_equal(@memory 64 F)Fe:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fe:memaddrs entry=memaddrs s)as Dom.
assert(Slot:forall off value,Yaj s tab off value ->Yaj entry tab off value)
by(unfold Yaj,Yj;intros;rewrite Mem,Dom;assumption).
pose proof(YjKJ entry fin tab nodes order(YjY s nodes leaf 16)current moved leaf root cap _
R P M I Te Ne Le Pe(Slot _ _ Ord) (Slot _ _ Root) (Slot _ _ Count)ltac:(rewrite Mem;exact Last)
ltac:(unfold Yao8,YjY in *;rewrite Mem;exact Links)Stage)as Result.
unfold Yaj,Yj in Result;
rewrite(f_equal(@memory 64 F)Ft:memory fin=memory t),(f_equal(@memaddrs 64 F)Ft:memaddrs fin=memaddrs t)in Result;exact Result.
Qed.
End QbRG.

Module Qja.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Definition YIN {F} (s:state 64 F)nodes root bits cap live tag :=
Yqv s nodes bits live tag /\live root /\(forall i,live i ->w2n i<=cap) /\
forall i,live i ->tag i=bits ->w2n(YjY s nodes i 16)<=cap /\
(i<>root ->let p:=YjY s nodes i 0 in live p /\tag p<>bits /\w2n(YjY s nodes p 0)<=cap).

Lemma Yc6Z {F} (s:state 64 F)nodes root bits cap live tag leaf :
YIN s nodes root bits cap live tag ->live leaf ->tag leaf=bits ->leaf<>root ->
Yao8 s nodes leaf cap.
Proof.
intros(O & _ & B & Parents)L Leaf Diff;destruct(Parents leaf L Leaf)as(_ & P).
destruct(P Diff)as(V & Internal & Grand).
set(p:=YjY s nodes leaf 0)in *;destruct(O p V)as(_ & _ & Edges).
destruct(Edges Internal)as(l & h & (Left & _) & (Right & _) & VL & VH & _).
unfold Yao8;fold p;split;[exact(B _ V)|split;[exact Grand|]].
unfold YjY,Yfa in *;rewrite Left;destruct(bool_decide(l=leaf));[rewrite Right;exact(B _ VH)|exact(B _ VL)].
Qed.

Definition YFk {F} (s:state 64 F)tab nodes order root bytes current cap live tag :=
YlR tab nodes order cap /\w2n current<=cap /\
Yaj s tab 0 bytes /\Yaj s tab 24 current /\Yaj s tab 40 nodes /\
Yaj s tab 48 order /\Yaj s tab 56 root /\
YIN s nodes root(bytes*n2w 8)%w cap live tag /\
forall j,w2n j<w2n current ->exists i,memory s(Ye8 order j)=Word i /\ live i.

Theorem YjaG {F} (s:state 64 F)tab nodes order root bytes current cap live tag :
0<w2n current ->YFk s tab nodes order root bytes current cap live tag ->
YbXD s tab current.
Proof.
intros Pos(R & C & Len & Count & N & Ord & Root & Tree & Index).
pose proof Tree as(O & V & B & Leaf).
destruct(Index(current-n2w 1)%w ltac:(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1<w2n current);lia))as(moved & Last & Valid).
exists nodes,order,root,bytes,cap,live,tag,moved.
split;[exact R|split;[exact Len|split;[exact N|split;[exact Ord|split;[exact Root|]]]]].
split;[exact Last|split;[exact(B _ Valid)|split;[exact V|split;[exact O|]]]].
intros i Li NZ Tag;split;[exact(B _ Li)|split;[exact(proj1(Leaf _ Li Tag))|apply(Yc6Z _ _ _ _ _ _ _ _ Tree Li Tag)]].
Qed.
End Qja.

Module Q1D.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Import Qja.
Inductive indexed_cell(tab nodes order:word 64) (cap:N):word 64->Prop :=
| indexed_header off: off<88 ->indexed_cell tab nodes order cap(tab+n2w off)%w
| indexed_node i off: w2n i<=cap ->off<32 ->indexed_cell tab nodes order cap(YbJ nodes i(n2w off))
| indexed_order j: w2n j<=cap ->indexed_cell tab nodes order cap(Ye8 order j).

Theorem YjaH {F} (s t:state 64 F)tab nodes order root bytes current cap live tag:
YFk s tab nodes order root bytes current cap live tag ->
(forall a,indexed_cell tab nodes order cap a ->
memory t a=memory s a /\ (memaddrs s a -> memaddrs t a)) ->
YFk t tab nodes order root bytes current cap live tag.
Proof.
intros(Ranges & Count & Len & C & N & Ord & Top & (Tree & Root & B & Parents) & Index)Frame.
assert(Header:forall off w,off<88 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Small(D & V);destruct(Frame _(indexed_header _ _ _ _ off Small))as(E & Dom).
split;[auto|unfold Yj in *;rewrite E;exact V]. }
assert(Field:forall i off w,live i ->off<32 ->Ykm s nodes i off w ->Ykm t nodes i off w).
{ intros i off w L Small(V & D);destruct(Frame _(indexed_node _ _ _ _ i off(B i L)Small))as(E & Dom).
split;[unfold Yfa in *;rewrite E;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->YjY t nodes i off=YjY s nodes i off).
{ intros i off L Small;unfold YjY;rewrite(proj1(Frame _(indexed_node _ _ _ _ i off(B i L)Small)));reflexivity. }
split;[exact Ranges|split;[exact Count|]].
split;[apply Header;[reflexivity|exact Len]|split;[apply Header;[reflexivity|exact C]|]].
split;[apply Header;[reflexivity|exact N]|split;[apply Header;[reflexivity|exact Ord]|]].
split;[apply Header;[reflexivity|exact Top]|split].
- split.
+ intros i L;destruct(Tree i L)as(Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff)as(l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
+ split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf)as(Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff)as(P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
- intros j Small;destruct(Index j Small)as(i & E & L);exists i;split;[|exact L].
rewrite(proj1(Frame _(indexed_order _ _ _ _ j(N.le_trans _ _ _(N.lt_le_incl _ _ Small)Count))));exact E.
Qed.
End Q1D.

Module QbIP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbMP QaF.
Definition Yd0l:Type:=(exp 64*mlstring)%type.
Definition write_path:Type:=(bool*list Yd0l)%type.
Definition Yjkf(left right:list write_path):list write_path :=
flat_map(fun(row:write_path)=>let '(stops,terms):=row in if stops then[(true,terms)]else
map(fun tail=>(fst tail,(terms++snd tail)%list))right)left.
Fixpoint scalar_paths(p:prog 64):list write_path :=
match p with
|panLang.Return _=>[(true,[])]|panLang.Skip=>[(false,[])]
|panLang.Store addr(Var Local k)=>[(false,[(addr,k)])]
|Seq a b=>Yjkf(scalar_paths a)(scalar_paths b)
|If _ a b=>(scalar_paths a++scalar_paths b)%list|_=>[]end.
Definition returned {A:Type} (r:option A):=match r with None=>false|Some _=>true end.
Definition YaFn(dst v:word 64) (m:word 64->word_lab 64)cell:=
if decide(cell=dst)then Word v else m cell.
Fixpoint replay_words(decode:Yd0l->word 64*word 64) (path:list Yd0l)
(m:word 64->word_lab 64):word 64->word_lab 64 :=
match path with[]=>m|step::tl=>let '(addr,w):=decode step in replay_words decode tl(YaFn addr w m)end.
Lemma YkIa decode a b m:replay_words decode(a++b)m=replay_words decode b(replay_words decode a m).
Proof. revert m;induction a as[|step tl IH];intros m;cbn;[reflexivity|destruct(decode step);apply IH]. Qed.

Theorem YkOM {F} p terms:
Yao2 p=Some terms ->forall(s t:state 64 F)r decode,
(forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)terms ->
eval u a=Some(ValWord(fst(decode(a,k)))) /\Ya u k(snd(decode(a,k)))) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->
exists path,List.In(returned r,path)(scalar_paths p) /\
memory t=replay_words decode path(memory s) /\(r=None ->locals t=locals s).
Proof.
revert terms;induction p;intros terms Q st fin out decode Read Run Ok;cbn[Yao2]in Q;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;exists[];cbn;auto.
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Read st e _ eq_refl(or_introl eq_refl))as(Addr & V).
destruct(decode(e,_))as[dst w]eqn:DE;cbn in Addr,V.
destruct Ok as[->|(v & ->)].
+ destruct(YbE st fin e(Var Local m)dst w Addr V Run)as(_ & Hit & Miss).
eexists[(e,_)];split;[left;reflexivity|split;[|intros _;exact(proj1(Ybi _ _ _ _ Run))]].
apply functional_extensionality;intros cell;cbn[replay_words];rewrite DE;unfold YaFn;destruct(decide _)as[->|D];auto.
+ rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Addr,V in Run;cbn[ValWord flatten mem_stores]in Run;
unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
- destruct(Yao2 p1)as[l|]eqn:A;[|discriminate Q];destruct(Yao2 p2)as[h|]eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[v|]u]eqn:L.
+ injection Run as <- <-;destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])L Ok)as(path & In & M & Loc).
exists path;split;[apply List.in_flat_map;exists(true,path);split;[exact In|left;reflexivity]|auto].
+ destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])L(or_introl eq_refl))as(first & In & M & Loc).
specialize(Loc eq_refl);destruct(IHp2 h eq_refl u fin out decode ltac:(intros;apply Read;[congruence|apply List.in_or_app;auto])Run Ok)as(last & In' & M' & Loc').
exists(first++last)%list;split;[apply List.in_flat_map;exists(false,first);split;[exact In|apply List.in_map_iff;exists(returned out,last);auto]|].
rewrite YkIa,<-M;split;[exact M'|intro E;rewrite(Loc' E);exact Loc].
- destruct(Yao2 p1)as[l|]eqn:A;[|discriminate Q];destruct(Yao2 p2)as[h|]eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[w]| | ]|];try solve[injection Run as <- <-;destruct Ok as[Bad|(v & Bad)];discriminate Bad].
destruct(negb _);
[destruct(IHp1 l eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])Run Ok)as(path & In & Rest)
|destruct(IHp2 h eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])Run Ok)as(path & In & Rest)];
exists path;split;[apply List.in_or_app;auto|exact Rest|apply List.in_or_app;auto|exact Rest].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;
try solve[destruct Ok as[Bad|(v & Bad)];discriminate Bad];exists[];cbn;auto.
all:try discriminate.
all:intuition discriminate.
Qed.
End QbIP.

Module Qb1F.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QbMP Qvx.
Import QbIP QZa.
Definition YdPt {F} (s:state 64 F)e:word 64 :=
match eval s e with Some(Val(Word w))=>w|_=>n2w 0 end.
Definition Yb7S {F} (s:state 64 F) (step:Yd0l):word 64*word 64:=
(YdPt s(fst step),YdPt s(Var Local(snd step))).
Definition YgR8 {A} (a b c d e f g h i j:A):list(list A):=
[[a;b;c;d;e;h];[a;b;c;d;e;i];[a;b;c;d;e;j];
[a;b;c;f;g;h];[a;b;c;f;g;i];[a;b;c;f;g;j]].
Definition YcE2 {A} (rows:list A):list(list A):=
match rows with
|[a;b;c;d;e;f;g;h;i;j]=>YgR8 a b c d e f g h i j|_=>[]end.
Definition YeZC(tab nodes ni nl n p:word 64):=YcE2(YOz tab nodes ni nl n p).
Lemma Ylsg:map snd(scalar_paths YYw)=YcE2 Yas9.
Proof. vm_compute;reflexivity. Qed.
Lemma YjBs {A B} (f:A->B)rows:map(map f)(YcE2 rows)=YcE2(map f rows).
Proof. do 10(destruct rows as[|? rows];[reflexivity|]);destruct rows;reflexivity. Qed.
Fixpoint replay_links(path:list(word 64*word 64))(m:word 64->word_lab 64) :=
match path with[]=>m|(dst,w)::tl=>replay_links tl(YaFn dst w m)end.
Lemma YkHI decode path m:
replay_words decode path m=replay_links(map decode path)m.
Proof. revert m;induction path;intros m;cbn;[reflexivity|destruct(decode a);apply IHpath]. Qed.

Theorem YkF5 {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YYw,s)=(Some(panSem.Return ret),t) ->
exists path,List.In path(YeZC tab nodes ni nl n p) /\
memory t=replay_links path(memory s).
Proof.
intros T Ns I Leaf Sub Parent Run.
assert(Stable:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)Yas9 ->
eval u a=Some(ValWord(fst(Yb7S s(a,k)))) /\Ya u k(snd(Yb7S s(a,k)))).
{ intros u a k Loc In;unfold Yas9 in In;cbn[List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-.
all:unfold Yb7S,YdPt;cbn[fst snd];rewrite ?(YBj s _ _ _ _ Ns I),?(YBj s _ _ _ _ Ns Leaf),?(YBj s _ _ _ _ Ns Sub),?(YBj s _ _ _ _ Ns Parent),?(Ybc s _ _ _ T);
cbn[eval];rewrite ?I,?Leaf,?Sub,?Parent;split;[first[apply YBj;apply B;eassumption|apply Ybc;apply B;exact T]|apply B;eassumption]. }
destruct(YkOM _ _ checked_relink_terms s t _(Yb7S s)Stable Run(or_intror(ex_intro _ ret eq_refl)))as(terms & In & Mem & _).
exists(map(Yb7S s)terms);split;[|rewrite <-YkHI;exact Mem].
assert(Symbolic:List.In terms(YcE2 Yas9)).
{ rewrite <-Ylsg;apply List.in_map_iff;exists(true,terms);auto. }
assert(Concrete:map(Yb7S s)Yas9=YOz tab nodes ni nl n p).
{ unfold Yas9,YOz,Yb7S,YdPt;cbn[map fst snd].
rewrite !(YBj s _ _ _ _ Ns I),!(YBj s _ _ _ _ Ns Leaf),!(YBj s _ _ _ _ Ns Sub),!(YBj s _ _ _ _ Ns Parent),(Ybc s _ _ _ T).
cbn[eval];rewrite I,Leaf,Sub,Parent;reflexivity. }
unfold YeZC;rewrite <-Concrete,<-YjBs;apply List.in_map;exact Symbolic.
Qed.
End Qb1F.

Module Qb8a.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import Qb1F QbIP.
Theorem YeZB {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
exists left right addr,
((left=nl /\ right=n) \/ (left=n /\ right=nl)) /\
(addr=(tab+n2w 56)%w \/ addr=YbJ nodes p(n2w 8) \/ addr=YbJ nodes p(n2w 16)) /\
memory t=replay_links[(YbJ nodes ni(n2w 0),p);(YbJ nodes nl(n2w 0),ni);
(YbJ nodes n(n2w 0),ni);(YbJ nodes ni(n2w 8),left);
(YbJ nodes ni(n2w 16),right);(addr,ni)](memory s).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))YYw,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
destruct(YkF5 mid t tab nodes ni nl n p _ ltac:(apply Yav;[discriminate|exact T])
ltac:(apply YaS)ltac:(apply Yav;[discriminate|exact I])ltac:(apply Yav;[discriminate|exact Leaf])
ltac:(apply Yav;[discriminate|exact Sub])ltac:(apply Yav;[discriminate|exact Parent])Run)as(path & In & Mem).
unfold YeZC,YcE2,YgR8,YOz in In;cbn[List.In]in In.
repeat destruct In as[Eq|In];try contradiction;subst path.
all:do 3 eexists;split;[|split;[|exact Mem]];auto.
Qed.
End Qb8a.

Module QHa.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import Qb8a Qb1F QbIP.
Lemma YagN nodes(order:word 64)cap i j x y:
w2n nodes+(cap+1)*32<=w2n order ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
YbJ nodes i(n2w x)=YbJ nodes j(n2w y) ->i=j /\ x=y.
Proof.
intros Room I J X Y E;pose proof(w2n_lt order)as Lim;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YqO nodes i(n2w x)cap),(YqO nodes j(n2w y)cap)in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.

Theorem YeBC {F} (s t:state 64 F)tab nodes order cap ni nl n p ret :
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
Yfa t nodes ni 0 p /\Yfa t nodes nl 0 ni /\Yfa t nodes n 0 ni /\
((Yfa t nodes ni 8 nl /\Yfa t nodes ni 16 n) \/
(Yfa t nodes ni 8 n /\Yfa t nodes ni 16 nl)) /\
(Yj t tab 56=Word ni \/Yfa t nodes p 8 ni \/Yfa t nodes p 16 ni).
Proof.
intros(Low & Room & Limit)BI BL BN BP D1 D2 D3 D4 T R I L S P Run.
destruct(YeZB _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo & hi & dst & Pair & Target & Mem).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/ x<>y) ->
YbJ nodes i(n2w x)<>YbJ nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(YagN _ _ _ _ _ _ _ Room Bi Bj Bx By Eq);tauto. }
assert(Away:forall i x,w2n i<=cap ->x<32 ->(i<>p \/ (x<>8 /\ x<>16)) ->YbJ nodes i(n2w x)<>dst).
{ intros i x B X D;destruct Target as[->|[->| ->]].
- intro Eq;apply(Yyl tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|reflexivity|symmetry;exact Eq].
- apply NoAlias;try assumption;try reflexivity;tauto.
- apply NoAlias;try assumption;try reflexivity;tauto. }
assert(Hit:memory t dst=Word ni)by(rewrite Mem;cbn[replay_links];unfold YaFn at 1;destruct(decide _);congruence).
assert(Fields:Yfa t nodes ni 0 p /\Yfa t nodes nl 0 ni /\Yfa t nodes n 0 ni /\
Yfa t nodes ni 8 lo /\Yfa t nodes ni 16 hi).
{ unfold Yfa;rewrite Mem;cbn[replay_links];unfold YaFn;repeat split;
repeat match goal with |-context[if decide(?a = ?b)then _ else _]=>
first[is_var b;let D:=fresh in assert(D:a<>b)by(apply Away;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]
|constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(apply NoAlias;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
destruct Fields as(F1 & F2 & F3 & F4 & F5);repeat split;try assumption.
- destruct Pair as[(-> & ->)|(-> & ->)];auto.
- unfold Yfa,Yj;destruct Target as[->|[->| ->]];auto.
Qed.
End QHa.

Module QwH.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Import Qbji QHa Qki Qvx.
Definition YTo(nodes idx cell:word 64):=exists off,List.In off[0;8;16;24] /\cell=YbJ nodes idx(n2w off).
Lemma YUG nodes idx bit cell old:
~YTo nodes idx cell ->initialized_word Yade nodes idx bit cell old=old.
Proof.
intro Outside;assert(D:forall k,List.In k[0;8;16;24] ->cell<>YbJ nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
cbn[Yade initialized_word];
destruct(decide(cell=YbJ nodes idx(n2w 24)));[exfalso;eapply D;[right;right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbJ nodes idx(n2w 16)));[exfalso;eapply D;[right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbJ nodes idx(n2w 8)));[exfalso;eapply D;[right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbJ nodes idx(n2w 0)));[exfalso;eapply D;[left;reflexivity|eassumption]|reflexivity].
Qed.
Theorem Ycdj {F} (s t:state 64 F)tab nodes order next cap bit ret:
YlR tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YC0 s tab next(n2w cap) ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Yfa t nodes next 24 bit /\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Ye8 order j)=memory s(Ye8 order j)).
Proof.
intros Layout Next Code T Bit Head Ns Run;pose proof Layout as(Lo & NR & OR).
assert(Small:cap<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by exact Small;exact Next).
destruct(Ya08 _ _ _ _ _ _ _ _ Code T Bit Head Bound Ns Run)as(Id & Mem).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~YTo nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YUG by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold Yfa;rewrite Mem,Yehk by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(Ydg tab off 64 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yyl tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply(Yyl tab nodes cap i(n2w off)64 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(YagN nodes order cap i next off k NR I Next O ltac:(cbn[List.In]in In;lia)Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64))with 64 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(YaNa tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End QwH.

Module Qak1.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import QwH.
Lemma Yghy {F} (s t:state 64 F)tab nodes idx bytes pos order ret :
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes -> Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w -> Yj s tab 48=panSem.Word order ->
let tag:=YbJ nodes idx(n2w 24)in let ordinal:=Ye8 order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
forall a,a<>tag ->a<>ordinal ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YcV0 in E.
destruct(YcM _ _ _ _ _ _ E)as(u & Mark & Tail).
assert(Bits:eval s Ybtx=Some(ValWord(bytes*n2w 8)%w))by(cbn[Ybtx eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbE _ _ _ _ _ _(YBj s _ _ _(n2w 24)B I)Bits Mark)as(Mapped & Tag & Other).
destruct(Ybi _ _ _ _ Mark)as(Lu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(YeB 48)=Some(ValWord order)).
{ apply(Ydn _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Index & Tail2).
destruct(YbE _ _ _(Var Local(strlit "n"))_ _(YdIT _ _ _ Ord Pu)Iu Index)as(_ & At & NotAt).
destruct(Ybi _ _ _ _ Index)as(Lv & _).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcM _ _ _ _ _ _ Tail2)as(z & Count & End).
destruct(YbE _ _ _ _ _ _(Ybc v _ _(n2w 24)Tv) (Ybc v _ _(n2w 1)Pv)Count)as(_ & New & NotCount).
destruct(Ybi _ _ _ _ Count)as(Lz & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
intros a Dt Do Dc;change(memory z a=memory s a);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.

Lemma YcqY {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "n")idx -> Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes -> Yaj s tab 24 pos -> Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
forall a,~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a.
Proof.
intros Layout Ix Bound T I K V(Dn & Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn Mn)in Read;injection Read as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yav;[discriminate|exact I]).
destruct(YcM _ _ _ _ _ _ Body)as(u & S0 & Tail).
pose proof(YanJ one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu & Du & Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcM _ _ _ _ _ _ Tail)as(z & S8 & More).
destruct(YanJ u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz & Dz & Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v & fin & Read & Writes & ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yaj z tab 24 pos).
{ destruct Count as(D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydn _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as <-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in *.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcM _ _ _ _ _ _ Writes)as(endst & S16 & Mark).
destruct(YanJ pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le & De & He).
assert(OrdE:Yaj endst tab 48 order).
{ destruct Ord as(D & C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k[0;8;16;24] ->a<>YbJ nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
destruct(YcqZ tab nodes order cap idx pos Layout Ix Bound)as(Sep & Sep1 & Sep2 & Sep3 & _).
assert(O:memory fin a=memory endst a).
{ apply(Yghy endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold Ya;rewrite Le;
first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(YaeB pre endst _(Var Local(strlit "pos"))_(Word pos) (YBj pre _ _ _(n2w 16)Bp Ip)P S16 a(D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(YaeB u z _(Var Local(strlit "value"))_ value(YBj u _ _ _(n2w 8)Bu Iu)Vu S8 a(D 8 ltac:(cbn;auto))).
exact(YaeB one u _(panLang.Const(n2w 0))_(Word(n2w 0)) (YBj one _ _ _(n2w 0)B I1)eq_refl S0 a(D 0 ltac:(cbn;auto))).
Qed.
End Qak1.

Module QajA.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qak1 QwH.
Theorem YfGt {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & Upper & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YcqY u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
End QajA.

Module Q2i.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Lemma YZS {F} (s:state 64 F)tab keys nodes order pos size stride cap idx:
YdP s tab keys nodes order pos size stride cap ->w2n idx<=cap ->
Yzb s tab idx size stride keys nodes order pos cap.
Proof.
intros(Ranges & Low & Room & P & Width & Len & Str & Key & Ns & Count & Ord)I.
pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(Times:w2n idx*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
unfold Yzb;repeat first[assumption|split|solve[change(dimword 64)with 18446744073709551616;nia]|lia].
Qed.
Theorem YlGn {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~YTo nodes next a ->a<>Ye8 order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YfGt pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp
(YZS pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
End Q2i.

Module Q1g.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Theorem YaOL {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(YOz tab nodes ni nl n p).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))YYw,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(YkF9 mid t tab nodes ni nl n p _ ltac:(apply Yav;[discriminate|exact T])
ltac:(apply YaS)ltac:(apply Yav;[discriminate|exact I])ltac:(apply Yav;[discriminate|exact Leaf])
ltac:(apply Yav;[discriminate|exact Sub])ltac:(apply Yav;[discriminate|exact Parent])Run).
Qed.
End Q1g.

Module QaXD.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QayG.
Import asm.
Definition Ydlf(x j:exp 64):exp 64:=
Cmp NotEqual(Op And[panLang.Shift ast.Lsr x(Op Sub[panLang.Const(n2w 7);j]);panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition YaFZ(x j:N):word 64:=
let shift:=w2n((n2w 7:word 64)-n2w j)%w in
if bool_decide(word_and(word_lsr(n2w x:word 64)shift)(n2w 1)=n2w 0)then n2w 0 else n2w 1.
Lemma Yfyp {F} (s:state 64 F)x j:
j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
eval s(Ydlf(Var Local(strlit "x"))(Var Local(strlit "j")))=Some(ValWord(YaFZ x j)).
Proof.
intros Bound X J;cbn[Ydlf eval extra.OPT_MMAP];rewrite X,J.
assert(Cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
unfold YaFZ;set(z:=bool_decide(word_and(word_lsr(n2w x:word 64)(w2n((n2w 7:word 64)-n2w j)%w))(n2w 1)=n2w 0)).
transitivity(Some(ValWord(if negb z then(n2w 1:word 64)else n2w 0)));[|destruct z;reflexivity].
unfold z;repeat destruct Cases as[->|Cases];try subst j;reflexivity.
Qed.

Definition Y7n x j:=bool_decide(YaFZ x j<>n2w 0).
Definition YdjG:list N:=[0;1;2;3;4;5;6;7].
Example all_nonzero_bytes_hit:
forallb(fun k=>existsb(Y7n(N.of_nat k))YdjG)(seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjOj x:0<x<256 ->exists j,j<8 /\YaFZ x j<>n2w 0.
Proof.
intros Range;pose proof all_nonzero_bytes_hit as All;apply List.forallb_forall with(x:=N.to_nat x)in All.
- rewrite N2Nat.id in All;apply List.existsb_exists in All as(j & In & Hit).
exists j;split;[unfold YdjG in In;cbn[List.In]in In;lia|unfold Y7n in Hit;apply bool_decide_spec in Hit;exact Hit].
- apply List.in_seq;lia.
Qed.
End QaXD.

Module Qa44.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Lemma Yfva {F} (s t:state 64 F)x j r:
j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(r,t) ->match r with None=>YaFZ x j=n2w 0
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Bound X J Run.
let term:=eval cbv[bit_body first_loop YFh scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
fold(Ydlf(Var Local(strlit "x"))(Var Local(strlit "j")))in Run;rewrite(Yfyp s x j Bound X J)in Run.
cbn[ValWord]in Run;destruct(bool_decide(YaFZ x j=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;cbn[negb]in Run;rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;auto.
- cbn[negb]in Run;rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;
destruct(eval _ _);[destruct(_<=?_)|];injection Run as <- <-;exact Logic.I.
Qed.

Lemma YhKq {F} (s t:state 64 F)x j hit:
j<=hit ->hit<8 ->YaFZ x hit<>n2w 0 ->
Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
evaluate(While YaTu bit_body,s)<>(None,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> j Before End Hit X J Run.
assert(Go:j<8)by lia.
assert(G:eval s YaTu=Some(ValWord(n2w 1))).
{ cbn[YaTu local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false;assert(K:(Z.of_N j <? Z.of_N 8)%Z=true)by(apply Z.ltb_lt;lia);change(Some(ValWord(if(Z.of_N j <? Z.of_N 8)%Z then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1)));rewrite K;reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
pose proof(Yor(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
pose proof(Ybnb(strlit "x")bit_body eq_refl(dec_clock s)_ X)as Keep.
destruct(evaluate(bit_body,dec_clock s))as[rr u]eqn:B;pose proof(Yfva(dec_clock s)u x j rr Go X J B)as Fall.
destruct rr as[[]|];try discriminate Run;try contradiction.
cbn[Yuo]in Keep,Step;rewrite word_add_n2w in Step;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(j<>hit)by(intros ->;contradiction).
exact(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)End Hit Keep Step Run).
Qed.
Corollary YjOi {F} (s t:state 64 F)x:
0<x<256 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w 0) ->
evaluate(While YaTu bit_body,s)<>(None,t).
Proof. intros Range X J;destruct(YjOj x Range)as(h & End & Hit);exact(YhKq s t x 0 h(N.le_0_l h)End Hit X J). Qed.
End Qa44.

Module Qa6t.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Lemma Yeov {F} (s t:state 64 F)x:
0<x<256 ->eval s Yboq=Some(ValWord(n2w x)) ->evaluate(YFh,s)<>(None,t).
Proof.
intros Range Diff Run;rewrite diff_structure in Run;destruct(YdH _ _ _ _ _ _ Run)as(v & fin & V & SeqRun & _).
rewrite Diff in V;injection V as <-;set(mid:=set_var(strlit "x")(ValWord(n2w x))s)in *.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(If branch_guard YbbJ panLang.Skip,mid))as[[rr|]u]eqn:IfRun;[discriminate SeqRun|].
assert(X:Ya mid(strlit "x")(n2w x))by apply YaS.
assert(Nz:(n2w x:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq;[change(x=0)in Eq;lia|change(x<18446744073709551616);lia]).
rewrite evaluate_eqn in IfRun;cbn[evaluate_body branch_guard local_arg eval]in IfRun;rewrite X in IfRun;cbn[ValWord word_cmp]in IfRun.
destruct(bool_decide((n2w x:word 64)=n2w 0))eqn:Test;[apply bool_decide_spec in Test;contradiction|].
change(evaluate(YbbJ,mid)=(None,u))in IfRun.
destruct(YdH _ _ _ _ _ _ IfRun)as(z & last & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>exact(YjOi st last x Range ltac:(apply Yav;[discriminate|exact X]) (YaS _ _ _)Loop)end.
Qed.

Definition Ydli {F} (base:state 64 F)a b index :=
forall(u:state 64 F),Yl u=Yl base ->Ya u(strlit "a")a ->Ya u(strlit "b")b ->
Ya u(strlit "i")(n2w index) ->exists x,0<x<256 /\eval u Yboq=Some(ValWord(n2w x)).
Lemma YfPI {F} (base s t:state 64 F)a b i hit size:
code s=Yi ->Yl s=Yl base ->
Ydli base a b hit ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=hit ->hit<size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len")i size ->
evaluate(While Y7F YFh,s)<>(None,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame Witness A B Before End Fit(I & L)Run.
assert(G:eval s Y7F=Some(ValWord(n2w 1))).
{ cbn[Y7F local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;
destruct(N.ltb_spec i size);[reflexivity|lia]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(YbFD(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ybna(strlit "i")YazA 1 eq_refl) (dec_clock s)_ I)as Inc.
destruct(evaluate(YFh,dec_clock s))as[[rr|]u]eqn:Body;[destruct rr|];try discriminate Run;try contradiction;
try solve[exact(YfPF _ _ Body)].
assert(Dist:i<>hit).
{ intros ->;destruct(Witness(dec_clock s)Frame A B I)as(x & Range & Eval);exact(Yeov _ _ _ Range Eval Body). }
pose proof(@YBX F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)YFh eq_refl(dec_clock s)u _ Code Body)as Fu.
pose proof(evaluate_clock _ _ _ _ Body)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Inc.
apply(IH(clock u)ltac:(lia)u eq_refl(i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body)Code) (eq_trans Fu Frame)Witness);
try lia;try exact Run;unfold cursor,Ya in *;try split;try exact Inc;
first[rewrite(Ybl(strlit "a")YFh eq_refl _ _ _ Body Logic.I);exact A
|rewrite(Ybl(strlit "b")YFh eq_refl _ _ _ Body Logic.I);exact B
|rewrite(Ybl(strlit "key_len")YFh eq_refl _ _ _ Body Logic.I);exact L].
Qed.
End Qa6t.

Module Qjd.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Definition Yg7 {F} (s:state 64 F)a:=mem_load_byte(memory s)(memaddrs s)(be s)a.
Lemma Ydlj(x y:word 8):x<>y ->0<N.lxor(w2n x)(w2n y)<256.
Proof.
intro D;assert(Pos:N.lxor(w2n x)(w2n y)<>0)by
(intro Zero;apply(proj1(N.lxor_eq_0_iff _ _))in Zero;apply D;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Zero;reflexivity).
pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y.
pose proof(N.log2_lxor(w2n x)(w2n y))as Bound.
pose proof(N.log2_le_mono(w2n x)255 ltac:(lia))as LX;pose proof(N.log2_le_mono(w2n y)255 ltac:(lia))as LY.
change(N.log2 255)with 7 in LX,LY.
set(v:=N.lxor(w2n x)(w2n y))in *;assert(G:0<v)by lia;pose proof(N.log2_spec v G)as Spec.
pose proof(N.pow_le_mono_r 2(N.succ(N.log2 v))8 ltac:(lia)ltac:(lia));change(2^8)with 256 in H;lia.
Qed.
Lemma YgpE {F} (s:state 64 F)a b index x y:
Yg7 s(a+n2w index)%w=Some x ->Yg7 s(b+n2w index)%w=Some y ->x<>y ->
Ydli s a b index.
Proof.
intros AX BY Dist u Fr A B I;exists(N.lxor(w2n x)(w2n y));split;[apply Ydlj,Dist|].
assert(M:memory u=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Endian:be u=be s)by exact(f_equal(@be 64 F)Fr).
assert(Probe:forall key addr w,Ya u key addr ->Yg7 s(addr+n2w index)%w=Some w ->
eval u(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=Some(ValWord(w2w w))).
{ intros key addr w V R;cbn[eval extra.OPT_MMAP];rewrite V,I.
change(match mem_load_byte(memory u)(memaddrs u)(be u)(addr+(n2w index+n2w 0))%w with
|Some z=>Some(ValWord(w2w z:word 64))|None=>None end=Some(ValWord(w2w w))).
rewrite(proj1 WORD_ADD_0),M,Dom,Endian;unfold Yg7 in R;rewrite R;reflexivity. }
unfold Yboq,probe,YasO,local_arg;cbn[eval extra.OPT_MMAP]in Probe |- *.
rewrite(Probe _ _ _ A AX),(Probe _ _ _ B BY).
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some(ValWord(n2w(N.lxor(w2n x)(w2n y)))):Prop).
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
End Qjd.

Module QagC.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Import Qbji QHa Qki Qvx.
Import alignment.
Import QwH QZa Q1g Qjd.
Definition YaiJ tab nodes cap(cell:word 64):=
(forall off,off<=64 ->cell<>(tab+n2w off)%w) /\
(forall idx off,w2n idx<=cap ->off<32 ->cell<>YbJ nodes idx(n2w off)).
Lemma Ybty tab nodes order cap a:YlR tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->YaiJ tab nodes cap(byte_align a).
Proof.
intros(_ & Room & _)Lo Hi;assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
split.
- intros off Fit E;apply(f_equal w2n)in E;rewrite(Yq tab off ltac:(pose proof(w2n_lt a);lia))in E;lia.
- intros idx off B O E;apply(f_equal w2n)in E;
assert(Small:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YqO nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)B ltac:(lia))in E;lia.
Qed.
Lemma YaN1 {F} prog(s t:state 64 F)r a:evaluate(prog,s)=(r,t) ->
memory t(byte_align a)=memory s(byte_align a) ->Yg7 t a=Yg7 s a.
Proof. intros Run Keep;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _);unfold Yg7,mem_load_byte;rewrite Keep,D,E;reflexivity. Qed.
Theorem YfgM {F} (s t:state 64 F)tab nodes order next cap bit ret:
YlR tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YC0 s tab next(n2w cap) ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,YaiJ tab nodes cap(byte_align a) ->Yg7 t a=Yg7 s a.
Proof.
intros(_ & _ & OR)Next Code T Bit Head Ns Run a(Header & Nodes).
assert(Small:cap<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya08 _ _ _ _ _ _ _ _ Code T Bit Head ltac:(rewrite w2n_n2w,N.mod_small by exact Small;exact Next)Ns Run)as(_ & Mem).
apply(YaN1 _ _ _ _ _ Run);rewrite Mem,YUG.
- destruct(decide _)as[Eq|];[exfalso;apply(Header 64 ltac:(lia));exact Eq|reflexivity].
- intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
Theorem YkF1 {F} (s t:state 64 F)tab nodes cap ni nl n p ret:
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
forall a,YaiJ tab nodes cap(byte_align a) ->Yg7 t a=Yg7 s a.
Proof.
intros BI BL BN BP T B I L N P Run a(Header & Nodes);apply(YaN1 _ _ _ _ _ Run).
destruct(YaOL _ _ _ _ _ _ _ _ _ T B I L N P Run(byte_align a))as[Same|(w & V & In)];[exact Same|exfalso].
unfold YOz in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:first[match type of Eq with YbJ _ ?idx(n2w ?off)=_=>apply(Nodes idx off ltac:(assumption)ltac:(lia));symmetry;exact Eq end|apply(Header 56 ltac:(lia));symmetry;exact Eq].
Qed.
End QagC.

Module QbIQ.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Definition YgnS(x j:N) :=
Bool.eqb(Y7n x j) (N.testbit x(7-j)).
Example reflected_byte_bits:
forallb(fun x=>forallb(YgnS(N.of_nat x))YdjG)(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhRT x j:x<256 -> j<8 ->
Y7n x j=N.testbit x(7-j).
Proof.
intros X J;pose proof reflected_byte_bits as All.
apply List.forallb_forall with(x:=N.to_nat x)in All;[|apply List.in_seq;lia].
apply List.forallb_forall with(x:=j)in All.
- unfold YgnS in All;rewrite N2Nat.id in All;apply Bool.eqb_prop;exact All.
- unfold YdjG;cbn[List.In];lia.
Qed.
Theorem YhsN(x y:word 8)j:
j<8 -> (YaFZ(N.lxor(w2n x)(w2n y))j<>n2w 0 <->
Y7n(w2n x)j<>Y7n(w2n y)j).
Proof.
intro J;pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y.
assert(Small:N.lxor(w2n x)(w2n y)<256).
{ destruct(decide(x=y))as[->|D];[rewrite N.lxor_nilpotent;reflexivity|exact(proj2(Ydlj x y D))]. }
rewrite <-(bool_decide_spec(YaFZ(N.lxor(w2n x)(w2n y))j<>n2w 0));fold(Y7n(N.lxor(w2n x)(w2n y))j).
rewrite !YhRT by assumption;rewrite N.lxor_spec.
destruct(N.testbit(w2n x)(7-j)),(N.testbit(w2n y)(7-j));cbn;intuition congruence.
Qed.
End QbIQ.

Module QbIR.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44.
Lemma YkPn {F} (s t:state 64 F)x j v:
j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) ->YaFZ x j<>n2w 0.
Proof.
intros Bound X J Run.
let term:=eval cbv[bit_body first_loop YFh scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
fold(Ydlf(Var Local(strlit "x"))(Var Local(strlit "j")))in Run;rewrite(Yfyp s x j Bound X J)in Run.
cbn[ValWord]in Run;destruct(bool_decide(YaFZ x j=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;cbn[negb]in Run;rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- intro Bad;rewrite Bad in Zero;discriminate Zero.
Qed.
Lemma YiNm {F} (s t:state 64 F)x i j v:
j<=8 ->Ya s(strlit "x")(n2w x) -> Ya s(strlit "i") (n2w i) -> Ya s(strlit "j") (n2w j) ->
evaluate(While YaTu bit_body,s)=(Some(panSem.Return v),t) -> exists b,j<=b<8 /\ v=ValWord(n2w(i*8+b)) /\ YaFZ x b<>n2w 0 /\ forall k,j<=k<b ->YaFZ x k=n2w 0.
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> j Bound X I J E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s YaTu=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn[YaTu local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false.
destruct(N.ltb_spec j 8), (Z.ltb_spec(Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec j 8)as[Go|];[|discriminate E].
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof(Yor(strlit "i")bit_body 0 eq_refl(dec_clock s)_ I)as Keep.
pose proof(Yor(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
pose proof(Ybnb(strlit "x")bit_body eq_refl(dec_clock s)_ X)as Xnext.
destruct(evaluate(bit_body,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;cbn[Yuo]in Keep,Step,Xnext;try contradiction.
- assert(v0=v)by congruence;subst v0;exists j;split;[lia|split;[exact(Yfvb(dec_clock s)u i j v I J B)|split;[exact(YkPn(dec_clock s)u x j v Go X J B)|intros;lia]]].
- pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite(proj1 WORD_ADD_0)in Keep;rewrite word_add_n2w in Step;
destruct(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)Xnext Keep Step E)as(b & Bounds & Ret & Hit & Before).
exists b;split;[lia|split;[exact Ret|split;[exact Hit|]]];intros k Range;destruct(N.eq_dec k j)as[->|Dif];[exact(Yfva(dec_clock s)u x j None Go X J B)|apply Before;lia].
Qed.
End QbIR.

Module QbMR.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Lemma YfPG {F} (s:state 64 F)a b i val:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i")(n2w i) ->
eval s Yboq=Some val ->exists x y,Yg7 s(a+n2w i)%w=Some x /\Yg7 s(b+n2w i)%w=Some y /\
val=ValWord(n2w(N.lxor(w2n x)(w2n y))).
Proof.
intros A B I V.
assert(Read:forall key addr,Ya s key addr ->
eval s(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=
match Yg7 s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
{ intros key addr K;cbn[eval extra.OPT_MMAP];rewrite K,I.
change(match Yg7 s(addr+(n2w i+n2w 0))%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end=match Yg7 s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold Yboq,probe,YasO,local_arg in V;cbn[eval extra.OPT_MMAP]in Read,V.
rewrite(Read _ _ A),(Read _ _ B)in V.
destruct(Yg7 s(a+n2w i)%w)as[x|]eqn:X;destruct(Yg7 s(b+n2w i)%w)as[y|]eqn:Y;try discriminate V.
exists x,y;split;[reflexivity|split;[reflexivity|]].
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some val)in V;injection V as <-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YkPu {F} (s t:state 64 F)a b i v :
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i") (n2w i) -> evaluate(YFh,s)=(Some(panSem.Return v),t) ->
exists x y j,Yg7 s(a+n2w i)%w=Some x /\Yg7 s(b+n2w i)%w=Some y /\j<8 /\
v=ValWord(n2w(i*8+j)) /\Y7n(w2n x)j<>Y7n(w2n y)j /\
forall k,k<j ->Y7n(w2n x)k=Y7n(w2n y)k.
Proof.
intros A Base I E;rewrite diff_structure in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & final & Read & Run & _).
destruct(YfPG _ _ _ _ _ A Base I Read)as(x & y & X & Y & ->).
set(pre:=set_var(strlit "x") (ValWord(n2w(N.lxor(w2n x)(w2n y))))s)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If branch_guard YbbJ panLang.Skip,pre))as[[r|]u]eqn:B;
[injection Run as -> _|unfold YazA in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval pre branch_guard)as[[[w]| | ]|]in B;try discriminate B.
destruct(negb _)in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct(returned_decl _ _ _ _ _ _ _ B)as(zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>destruct(YiNm st z(N.lxor(w2n x)(w2n y))i 0 v ltac:(lia)
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|exact I]])
(YaS _ _ _)Loop)as(j & Bounds & Ret & Hit & Earlier)end.
exists x,y,j;repeat split;try assumption;try lia.
- apply(proj1(YhsN x y j ltac:(lia)));exact Hit.
- intros k Small;destruct(decide(Y7n(w2n x)k=Y7n(w2n y)k))as[Same|Diff];[exact Same|].
exfalso;apply(proj2(YhsN x y k ltac:(lia))Diff);apply Earlier;lia.
Qed.
End QbMR.

Module QbkQ.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Theorem YlpA {F} (s t:state 64 F)a b hit size ret:
code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->hit<size ->Ydli s a b hit ->
Ya s(strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<size*8.
Proof.
intros Code A B Hit Witness L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & u & [= <-] & Body & _).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by
(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Y7F YFh) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Y7F YFh,entry))as[[o|]v]eqn:Loop.
- injection Body as -> _;destruct(Yeou entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as(index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- exfalso;eapply(YfPI s entry v a b 0 hit size Code eq_refl Witness);[apply Yav;[discriminate|exact A]|apply Yav;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
Corollary YiME {F} (s t:state 64 F)a b hit size x y ret:
code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "key_len")(n2w size) ->
hit<size ->size*8<dimword 64 ->Yg7 s(a+n2w hit)%w=Some x ->Yg7 s(b+n2w hit)%w=Some y ->x<>y ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\w2n d<size*8.
Proof. intros C A B L Hit Fit X Y Diff Run;exact(YlpA _ _ _ _ _ _ _ C A B Hit(YgpE _ _ _ _ _ _ X Y Diff)L Fit Run). Qed.
End QbkQ.

Module QbRH.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Lemma YfRf(a b:word 64):a<>b ->byte_align a=byte_align b ->w2n a mod 8<>w2n b mod 8.
Proof.
intros Diff Eq Off;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite !w2n_align in Eq.
change(w2n a/8*8=w2n b/8*8)in Eq;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));pose proof(N.div_mod(w2n b)8 ltac:(discriminate));lia.
Qed.
Theorem YhRS {F} (s t:state 64 F)dst src a b:
eval s dst=Some(ValWord a) ->eval s src=Some(ValWord b) ->
evaluate(StoreByte dst(LoadByte src),s)=(None,t) ->
exists w,Yg7 s b=Some w /\Yg7 t a=Some w /\
forall other,other<>a ->Yg7 t other=Yg7 s other.
Proof.
intros D S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite D,S in Run;
cbn[ValWord]in Run;fold(Yg7 s b)in Run;destruct(Yg7 s b)as[w|]eqn:Read;[|discriminate Run].
unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as <-;exists w;split;[reflexivity|].
assert(W:(w2w(w2w w:word 64):word 8)=w).
{ unfold w2w;rewrite w2n_n2w,N.mod_small;[apply n2w_w2n|pose proof(w2n_lt w)as W;change(dimword 8)with 256 in W;change(dimword 64)with 18446744073709551616;lia]. }
unfold Yg7,mem_load_byte;cbn[memory set_memory be memaddrs];rewrite W.
split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YfRf;congruence]]|reflexivity].
Qed.
End QbRH.

Module Q2w.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import QbRH.
Definition byte_offset(base:word 64)(j:N):=(base+n2w j)%w.
Definition copy_prefix {F} (initial now:state 64 F)dst src count:=
(forall j,j<count ->Yg7 now(byte_offset dst j)=Yg7 initial(byte_offset src j)) /\
(forall addr,(forall j,j<count ->addr<>byte_offset dst j) ->Yg7 now addr=Yg7 initial addr).
Lemma YfHk {F} (s:state 64 F)dst src:copy_prefix s s dst src 0.
Proof. split;intros;[lia|reflexivity]. Qed.
Lemma Yzo base j:w2n base+j<dimword 64 ->w2n(byte_offset base j)=w2n base+j.
Proof.
intro Fit;unfold byte_offset,word_add;rewrite !w2n_n2w;rewrite(N.mod_small j)by lia;apply N.mod_small;lia.
Qed.
Theorem YhyG {F} (initial s t:state 64 F)dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i<size ->copy_prefix initial s dst src i ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(StoreByte de(LoadByte se),s)=(None,t) ->copy_prefix initial t dst src(i+1).
Proof.
intros D S Sep Small(Copied & Other)DE SE Run.
destruct(YhRS s t de se _ _ DE SE Run)as(w & Read & Write & Kept).
assert(Original:Yg7 s(byte_offset src i)=Yg7 initial(byte_offset src i)).
{ apply Other;intros j J E;apply(f_equal w2n)in E;rewrite !Yzo in E by lia;lia. }
split.
- intros j J;destruct(N.eq_dec j i)as[->|Diff];[congruence|].
rewrite Kept;[apply Copied;lia|intro E;apply(f_equal w2n)in E;rewrite !Yzo in E by lia;lia].
- intros addr Away;rewrite Kept;[apply Other;intros j J;apply Away;lia|apply Away;lia].
Qed.
End Q2w.

Module QMh.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Lemma Ybs6 {F} (s t:state 64 F)key :
key<>strlit "b" -> evaluate(YHJ,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Diff E.
let p:=eval cbv[YHJ YrD Ybs7 site Yh guestFn_htab_set panLang.body]in YHJ in change YHJ with p in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e)as[v|]end;try discriminate E.
destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in *;destruct(evaluate(Seq p q,inner))as[r u]eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g)as[[[w]| | ]|]in R end;try discriminate R.
destruct(negb _)in R.
- rewrite(evaluate_eqn panLang.Break)in R;injection R as <-.
change(FLOOKUP(res_var(locals inner) (strlit "b",FLOOKUP(locals s) (strlit "b")))key=FLOOKUP(locals s)key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(Yih q eq_refl _ _ _ R)end.
Qed.

Definition YbaO {F} (s:state 64 F) (live:word 64->Prop) := exists i p,
Ya s(strlit "n")i /\ live i /\ Ya s(strlit "p")p /\ (p=n2w 0 \/ live p).

Theorem Yjgt {F} (s t:state 64 F)nodes bits live tag d :
Yqv s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d -> w2n d<=w2n bits -> YbaO s live ->
evaluate(YrD,s)=(None,t) -> YbaO t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> O B D Cut(i & p & I & Live & P & Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YAG(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YHJ,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YmW res=true -> YbaO u live /\ Yqv u nodes bits live tag /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag & Width & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YaWf(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l & h & L & H & VL & VH & _).
destruct(YaWf(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_ & [->| ->]).
all:split;[lazymatch goal with |-YbaO(set_var _(ValWord ?child)_)_ =>exists child,i end;
split;[apply YaS|split;[assumption|split;[apply Yav;[discriminate|apply YaS]|auto]]]|].
all:split;[exact O|split];repeat(apply Yav;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(Ybs6 _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(Ybs6 _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.

Import QX4 QvE QaX Qav Qac.
End QMh.

Module QaU1.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Lemma Ydy4 {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi -> Yo s p -> w2n p<=w2n Yy -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=Yi /\ Yo entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n Yy /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\ globals final=globals t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C ltac:(reflexivity)Alloc)
as(base & Start & Room & Lim & -> & Mem & G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yaa p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Lemma YcyF {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,YwB s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJc s tab heap cap stride ->
evaluate(YacV key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJc w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
Yj w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> Yj w tab field=Yj s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t /\ globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code & T & Loc & N & Hp & Below & Limit)E.
destruct(Ydy4 key _ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(Width _ Loc))E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:Ya u(strlit "t")tab /\ YwB u cap stride /\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old & Str);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (YeB off)_ heap((cap+1)*d)Cu Dest(YaVN _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local key)_ _(Ybc v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YwB w cap stride)by(unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJc;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold Yj;rewrite Other,Outside,Mu;[reflexivity|left;rewrite Yq by(pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply Ydg in Eq;[lia|change(field<18446744073709551616);lia|change(off<18446744073709551616);lia].
Qed.
Lemma YkGg {F} (s t:state 64 F)tab heap cap stride ret:
YJc s tab heap cap stride -> YjO cap stride -> YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
(Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy.
Proof.
intros Entry Fit Large E;unfold YN9 in E.
pose proof Entry as(_ & _ & _ & _ & _ & Low & _).
destruct(YcyF(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)
as(nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result & G1).
destruct(YcyF(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)
as(order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2 & G2).
destruct(YcyF(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)
as(stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3 & G3).
assert(Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(YcR4 cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Ybfj,Yj in *;rewrite <-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
assert(Heap:exists stop,Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy).
{ exists stop;split;[|auto]. unfold Yo in *;rewrite <-G1,<-G2,<-G3.
rewrite(globals_check_sound _ YzT Yarj eq_refl y last _ Cy Run3);exact Hp. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold YlR;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem YiXg {F} (s t:state 64 F)tab heap cap stride ret:
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YkGg st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaU1.

Module QbbG.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QaU1.
Lemma YdxK {F} (s t:state 64 F)tab heap cap stride:
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
evaluate(Yt0,s)=(None,t) -> (Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy.
Proof.
intros C T(Hp & D & Cap & Ds & S)Low Lim Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(YiXg entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma YiW0 {F} (s t:state 64 F)tab heap size stride pos cap :
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
YaHB s tab size pos -> w2n pos<=2*cap -> size<=stride ->
evaluate(Yt0,s)=(None,t) ->
exists nodes order stop,YdP t tab heap nodes order pos size stride(2*cap) /\
Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy.
Proof.
intros Code T Head Low Lim Fit Large((Dl & Len) & (Dp & Pos) & Dom)P Width Run.
destruct(YdxK s t tab heap cap stride Code T Head Low Lim Fit Large Run)as
(((nodes & order & Ranges & Start & Room & K & N & O) & Count) & stop & Hstop).
pose proof(Yewv _ _ _ _ _ _ Code T Head Low Lim Fit Large Run)as L.
pose proof(YbZ0 _ _ _ _ _ _ 8 ltac:(auto)Code T Head Low Lim Fit Large Run)as Str.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
destruct Head as(_ & _ & _ & Ds & S);change(Yj t tab 8=Yj s tab 8)in Str.
exists nodes,order,stop;split;[|exact Hstop].
unfold YdP,Yaj;repeat first[assumption|solve[rewrite Dt;apply Dom;auto]|solve[rewrite Dt;assumption]|solve[congruence]|split].
Qed.
Theorem YbHz {F} (s t:state 64 F)tab heap idx size stride pos cap ret:
code s=Yi -> Ya s(strlit "t")tab -> Ydj s tab(n2w 0)idx cap stride ->
Yo s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> cap<dimword 64 ->
YjO cap stride -> YjW cap stride -> YaHB s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order stop,YdP t tab heap nodes order pos size stride(2*cap) /\
Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots(Grow & Ix)P Width Size Run.
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord idx)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(H:YZu two tab heap cap stride)by(unfold YZu;auto).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(YiW0 two u tab heap size stride pos cap Code T2 H Low Lim Fit Large Slots P Width Guard)as
(nodes & order & stop & Layout & Hstop & Lstop & Limit).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard) (Code:code two=Yi)).
assert(Gl:globals finish=globals u)by exact(globals_check_sound _ YzT Yan2 eq_refl u finish _ Cu End).
exists nodes,order,stop;split;[|split;[change(Yo finish stop);unfold Yo;rewrite Gl;exact Hstop|auto]].
pose proof Layout as(Ranges & Start & Room & Bound & W & Len & Str & K & N & Pos & O).
assert(Keep:forall f w,f<64 -> Yaj u tab f w -> Yaj finish tab f w).
{ intros f w B[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Dom|rewrite(YeLv u finish tab ret f B Tu End);exact Old]. }
change(YdP finish tab heap nodes order pos size stride(2*cap)).
unfold YdP;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split].
Qed.
End QbbG.

Module QbvL.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QbbG.
Theorem YiXs {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> Yo s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
2<=cap -> cap<w2n next<=cap+1 -> YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists ns ord stop,ret=ValWord next /\ Yo t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n Yy /\
Ydj t tab(n2w 0) (next+n2w 1)%w(2*cap)stride /\
YdP t tab heap ns ord(pos+n2w 1)%w size stride(2*cap).
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.


assert(Fit:YjO cap stride /\ YjW cap stride).
{ unfold YjO,YjW;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YaHB entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbHz entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(YaSt entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> & Header).
unfold YaXi in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

destruct(YetD pre fin tab next(n2w 0) (next+n2w 1)%w size stride heap ns ord pos(2*cap)value ret
Cp Tp(YaS _ _ _)Vp Header Lz ltac:(lia)ltac:(lia)Tail)as(Id & Gl & Hf & Lf).
exists ns,ord,stop;split;[exact Id|split;[change(Yo fin stop);unfold Yo;rewrite Gl;exact Hz|auto]].
Qed.
End QbvL.

Module QaZF.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Definition Y5o {F} (s:state 64 F) (a b:word 64)size :=
exists i x y,i<size /\ Yg7 s(a+n2w i)%w=Some x /\Yg7 s(b+n2w i)%w=Some y /\x<>y.
Lemma Ycfk {F} (s:state 64 F)p w j:
aligned 3 p ->memaddrs s p ->memory s p=Word w ->j<8 ->
Yg7 s(p+n2w j)%w=Some(get_byte(n2w j)w(be s)).
Proof.
intros Align Dom Cell J.
assert(A:byte_align(p+n2w j)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact J|change(j<18446744073709551616);lia]]. }
apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
assert(L:w2n(p+n2w j)%w mod 8=j).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(w2n_lt p)as Fit;change(w2n p<18446744073709551616)in Fit.
rewrite(N.mod_small j)by lia;rewrite(N.mod_small(w2n p+j))by lia;rewrite N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
unfold Yg7,mem_load_byte;rewrite A,Cell;destruct(classical_dec _);[|contradiction].
f_equal;rewrite <-(get_byte_cycle(p+n2w j)%w _ _ ltac:(change(8<=64);lia));change(dimindex 64/8)with 8;rewrite L;reflexivity.
Qed.
Theorem Yit4 {F} (s:state 64 F)a b off size x y:
let p:=(a+n2w off)%w in let q:=(b+n2w off)%w in
off+8<=size ->aligned 3 p ->aligned 3 q ->memaddrs s p ->memaddrs s q ->
memory s p=Word x ->memory s q=Word y ->x<>y ->Y5o s a b size.
Proof.
intros p q Room AP AQ DP DQ X Y Diff.
assert(W:exists j,j<8 /\get_byte(n2w j)x(be s)<>get_byte(n2w j)y(be s)).
{ apply NNPP;intro None;apply Diff;apply(word_eq_of_get_byte _ _(be s));[split;[change(8<=64);lia|exists 8;reflexivity]|].
intros j B;apply NNPP;intros Neq;apply None;exists j;auto. }
destruct W as(j & Small & Ne);exists(off+j),(get_byte(n2w j)x(be s)),(get_byte(n2w j)y(be s));rewrite <-word_add_n2w,!WORD_ADD_ASSOC;fold p q.
split;[lia|split;[exact(Ycfk _ _ _ _ AP DP X Small)|split;[exact(Ycfk _ _ _ _ AQ DQ Y Small)|exact Ne]]].
Qed.
End QaZF.

Module QbkR.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Lemma Yb3p w:ordinaryDomain w ->aligned 3 w.
Proof.
unfold ordinaryDomain;intros D;apply pan_globalsProof.in_addresses in D as(i & E & Bound).
change(i<3888119741)in Bound;change(w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8))by lia;lia.
Qed.

Definition YcLS(single:bool)(a:exp 64):=if single then LoadByte a else panLang.Load One a.
Lemma Yei2 {F} (s:state 64 F)a b size off(single:bool)lhs rhs x y:
memaddrs s=ordinaryDomain ->off+(if single then 1 else 8)<=size ->
eval s lhs=Some(ValWord(a+n2w off)%w) ->eval s rhs=Some(ValWord(b+n2w off)%w) ->
eval s(YcLS single lhs)=Some(ValWord x) ->eval s(YcLS single rhs)=Some(ValWord y) ->
x<>y ->Y5o s a b size.
Proof.
intros Dom Room A B X Y Neq;destruct single;cbn[YcLS eval]in X,Y;rewrite A in X;rewrite B in Y.
- cbn[ValWord]in X,Y;fold(Yg7 s(a+n2w off)%w)in X;fold(Yg7 s(b+n2w off)%w)in Y.
destruct(Yg7 s(a+n2w off)%w)as[u|]eqn:U;[|discriminate X].
destruct(Yg7 s(b+n2w off)%w)as[v|]eqn:V;[|discriminate Y].
exists off,u,v;split;[lia|split;[exact U|split;[exact V|]]];intros ->;apply Neq;injection X as <-;injection Y as <-;reflexivity.
- cbn[ValWord mem_load mem_load_f is_wf_shape]in X,Y.
destruct(classical_dec _)as[DA|]in X;[|discriminate X];destruct(classical_dec _)as[DB|]in Y;[|discriminate Y].
assert(C:memory s(a+n2w off)%w=Word x)by(destruct(memory s(a+n2w off)%w);injection X as <-;reflexivity);assert(D:memory s(b+n2w off)%w=Word y)by(destruct(memory s(b+n2w off)%w);injection Y as <-;reflexivity).
exact(Yit4 _ _ _ _ _ _ _ Room(Yb3p _(eq_ind _(fun f=>f(a+n2w off)%w)DA _ Dom))
(Yb3p _(eq_ind _(fun f=>f(b+n2w off)%w)DB _ Dom))DA DB C D Neq).
Qed.
End QbkR.

Module QbMS.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Definition YbNX(x y:exp 64):prog 64:=
If(Cmp NotEqual x y)(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Lemma YeJU {F} x y q(s t:state 64 F):
evaluate(Seq(YbNX x y)q,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
(exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\a<>b) \/
evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(YbNX _ _))in Run;
cbn[YbNX evaluate_body eval]in Run.
destruct(eval s x)as[[[a]| | ]|]eqn:X, (eval s y)as[[[b]| | ]|]eqn:Y;try discriminate Run.
cbn[ValWord word_cmp]in Run;destruct(bool_decide(a=b))eqn:Eq.
- right;change(evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run;exact Run.
- left;exists a,b;repeat split;intro Same;apply(proj2(bool_decide_spec _))in Same;congruence.
Qed.
Definition YdvL k off:=if off=?0 then Var Local k else QU.increment k(n2w off).
Lemma YfZi {F} (s:state 64 F)k a off:Ya s k a ->
eval s(YdvL k off)=Some(ValWord(a+n2w off)%w).
Proof.
intros A;unfold YdvL;destruct(N.eqb_spec off 0)as[->|D];[rewrite(proj1 WORD_ADD_0);exact A|apply Ybc,A].
Qed.
Fixpoint fixed_comparisons(rows:list(bool*N)):prog 64:=
match rows with[]=>panLang.Return(panLang.Const(n2w 1))|(single,off)::tl=>
Seq(YbNX(YcLS single(YdvL(strlit "a")off))
(YcLS single(YdvL(strlit "b")off)))(fixed_comparisons tl)end.
Definition YkWE size rows:=forall(single:bool)off,List.In(single,off)rows ->off+(if single then 1 else 8)<=size.
Theorem Yet1 {F} rows(s t:state 64 F)a b size:
YkWE size rows ->memaddrs s=ordinaryDomain ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
evaluate(fixed_comparisons rows,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
induction rows as[|[single off]tl IH];intros Fit Dom A B Run.
- cbn[fixed_comparisons]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- destruct(YeJU _ _ _ _ _ Run)as[(x & y & X & Y & Ne)|Next].
+ exact(Yei2 _ _ _ _ _ _ _ _ _ _ Dom(Fit _ _(or_introl eq_refl))
(YfZi s _ a off A)(YfZi s _ b off B)X Y Ne).
+ apply IH;try assumption;intros k idx In;exact(Fit k idx(or_intror In)).
Qed.
End QbMS.

Module QaNg.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Definition YcGm:list(bool*N):=[(false,0);(false,8);(true,16);(true,17);(true,18);(true,19)].
Definition Yda2:list(bool*N):=[(false,0);(false,8);(false,16);(false,24);(false,32);(false,40);(true,48);(true,49);(true,50);(true,51)].
Definition size_guard size:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w size)):exp 64.
Example account_comparison_shape:cmp20=If(size_guard 20)(fixed_comparisons YcGm)panLang.Skip.
Proof. reflexivity. Qed.
Example storage_comparison_shape:cmp52=If(size_guard 52)(fixed_comparisons Yda2)panLang.Skip.
Proof. reflexivity. Qed.
Lemma Ycna {F} rows(s t:state 64 F):evaluate(fixed_comparisons rows,s)<>(None,t).
Proof.
induction rows as[|[single off]tl IH];cbn[fixed_comparisons];intro Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(YbNX _ _))in Run;cbn[evaluate_body YbNX]in Run.
destruct(eval s _)as[[[w]| | ]|];try discriminate Run;destruct(negb _).
+ rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
+ exact(IH Run).
Qed.
Lemma YiF9 {F} p q(s:state 64 F):
(forall t,evaluate(p,s)<>(None,t)) ->evaluate(Seq p q,s)=evaluate(p,s).
Proof.
intros Done;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate;
destruct(evaluate(p,s))as[[r|]u]eqn:E;[reflexivity|contradiction(Done u eq_refl)].
Qed.
Lemma if_one {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite E;reflexivity. Qed.
Lemma YTj {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite E;reflexivity. Qed.
Lemma Ye6o {F} p q(s:state 64 F)v:
evaluate(p,s)=v ->(forall t,v<>(None,t)) ->evaluate(Seq p q,s)=v.
Proof. intros E Exit;rewrite YiF9;[exact E|rewrite E;exact Exit]. Qed.
Lemma YahL {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->evaluate(Seq p q,s)=evaluate(q,s).
Proof. intros E;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,E;reflexivity. Qed.
Lemma Yca3 {F} (s:state 64 F)w k:Ya s(strlit "n")w ->
eval s(size_guard k)=Some(ValWord(if bool_decide(w=n2w k)then n2w 1 else n2w 0)).
Proof. intros N;cbn[size_guard eval];rewrite N;reflexivity. Qed.
Definition Ya10:=Seq cmp20(Seq cmp32(Seq cmp52
(Seq(chunk ci cn 32(wide_block YOZ))(chunk ci cn 8(word_block YOZ))))).
Lemma YhzI {F} (s:state 64 F):Ya s(strlit "n")(n2w 20) ->
evaluate(Ya10,s)=evaluate(fixed_comparisons YcGm,s).
Proof.
intro N;unfold Ya10;rewrite account_comparison_shape;apply Ye6o;[apply if_one;rewrite(Yca3 _ _ _ N);reflexivity|apply Ycna].
Qed.
Lemma YhzY {F} (s:state 64 F):Ya s(strlit "n")(n2w 52) ->
evaluate(Ya10,s)=evaluate(fixed_comparisons Yda2,s).
Proof.
intro N;unfold Ya10;rewrite account_comparison_shape;rewrite YahL by(rewrite YTj;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(Yca3 _ _ _ N);reflexivity]).
change cmp32 with(If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
rewrite YahL by(rewrite YTj;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(Yca3 _ _ _ N);reflexivity]).
rewrite storage_comparison_shape;apply Ye6o;[apply if_one;rewrite(Yca3 _ _ _ N);reflexivity|apply Ycna].
Qed.
End QaNg.

Module Qb1G.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Definition Ycpp k off:exp 64:=Op Add
(if off=?0 then[Var Local k;Var Local ci]else[Var Local k;Var Local ci;panLang.Const(n2w off)]).
Lemma YdAi {F} (s:state 64 F)k a i off:Ya s k a ->Ya s ci(n2w i) ->
eval s(Ycpp k off)=Some(ValWord(a+n2w(i+off))%w).
Proof.
intros A I;unfold Ycpp;destruct(N.eqb_spec off 0)as[->|NZ];cbn[eval extra.OPT_MMAP];rewrite A,I.
- change(Some(ValWord(a+(n2w i+n2w 0))%w)=Some(ValWord(a+n2w(i+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(a+(n2w i+(n2w off+n2w 0)))%w)=Some(ValWord(a+n2w(i+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint streaming_checks(offs:list N) (d:N):prog 64:=
match offs with[]=>Assign Local ci(QU.increment ci(n2w d))
|off::tl=>Seq(YbNX(LoadByte(Ycpp(strlit "a")off))
(LoadByte(Ycpp(strlit "b")off)))(streaming_checks tl d)end.
Definition Yfyf:list N:=[0;1;2;3;4;5;6;7].




Lemma Ylpp {F} offs(s t:state 64 F)a b d i size:
(forall off,List.In off offs ->off<d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s ci(n2w i) ->
evaluate(streaming_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
induction offs as[|off tl IH];intros Fit Room Dom A B I Run.
- cbn[streaming_checks]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(is_valid_value _ _ _ _)in Run|];discriminate Run.
- destruct(YeJU _ _ _ _ _ Run)as[(x & y & X & Y & Ne)|Next].
+ assert(O:off<d)by(apply Fit;left;reflexivity).
exact(Yei2 s a b size(i+off)true _ _ x y Dom ltac:(change(i+off+1<=size);lia)
(YdAi _ _ _ _ _ A I)(YdAi _ _ _ _ _ B I)X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
End Qb1G.

Module QbbH.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Lemma YaNz {F} (s t:state 64 F)a b size:Yl t=Yl s ->
Y5o t a b size ->Y5o s a b size.
Proof.
intros Fr;unfold Y5o,Yg7;rewrite(f_equal(@memory 64 F)Fr:memory t=memory s),
(f_equal(@memaddrs 64 F)Fr:memaddrs t=memaddrs s),(f_equal(@be 64 F)Fr:be t=be s);auto.
Qed.
Lemma YfF2 {F} (body:prog 64)offs d full(s t:state 64 F)a b i size:
body=streaming_checks offs d ->(forall off,List.In off offs ->off<d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->Ylk(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s)as fuel;revert s Heqfuel i.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
rewrite(YXf _ _ _ _ _ _ _ Cur Le Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Room|];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as(I & Len);pose proof(Yor _ _ _ Inc(dec_clock s)_ I)as Next.
pose proof(Yor _ _ _ Keep(dec_clock s)_ Len)as Same.
destruct(evaluate(body,dec_clock s))as[[rr|]u]eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(Ylpp _(dec_clock s)_ _ _ _ _ _ Fits Room(proj2 Map)A B I Step).
- pose proof(@YBX F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)body RO(dec_clock s)u _(proj1 Map)Step)as Frame.
apply(YaNz s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0)in Same.
eapply(IH(clock u)ltac:(lia)u eq_refl(i+d) (YP _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold Ya;rewrite(Ybl _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold Ya;rewrite(Ybl _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End QbbH.

Module QcfK.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Import QbbH.
Theorem YdF9 {F} (s t:state 64 F)a b i size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=size ->
size+8<dimword 64 ->cursor s ci cn i size ->
evaluate(scan_suffix ci cn YOZ,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
intros M A B Bound Fit Cur Run;destruct Yei5 as(_ & _ & Group & Last).
set(g:=chunk ci cn 8(byte_block YOZ)).
pose proof(YcLT i size 8 true _ Bound ltac:(lia)Fit ltac:(discriminate)Group s Cur)as Post.
change(evaluate(Seq g(Seq(While(chunk_guard ci cn 1 false)(last_byte YOZ)) (panLang.Return(panLang.Const(n2w 1)))),s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;fold g in Post.
destruct(evaluate(g,s))as[[r|]u]eqn:Loop.
- injection Run as R End;subst r u.
exact(YfF2(byte_block YOZ)Yfyf 8 true s t a b i size eq_refl
ltac:(intros off In;cbn[Yfyf List.In]in In;lia)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Fit M A B Bound Cur Loop).
- unfold g,chunk in Loop;rewrite Loop in Post;specialize(proj2 Post eq_refl)as Next.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While(chunk_guard ci cn 1 false)(last_byte YOZ),u))as[[r|]z]eqn:Tail.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run. }
injection Run as R End;subst r z.
pose proof(@YBX F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)g eq_refl s u _(proj1 M)Loop)as Frame.
apply(YaNz s u _ _ _ Frame).
refine(YfF2(last_byte YOZ) [0]1 false u t a b(YzR i size 8)size eq_refl
ltac:(intros off[Eq|Bad];[subst;reflexivity|contradiction])eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(auto)ltac:(lia)
(YP _ _ _ _ Loop M)_ _(YaM0 _ _ _ Bound)Next Tail).
+ unfold Ya;rewrite(Ybl(strlit "a")g eq_refl _ _ _ Loop Logic.I);exact A.
+ unfold Ya;rewrite(Ybl(strlit "b")g eq_refl _ _ _ Loop Logic.I);exact B.
Qed.
End QcfK.

Module QbmK.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Import QbbH.
Import QcfK QbkQ.
Theorem Ycyx {F} (s t:state 64 F)a b size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w size) ->
(size=20 \/size=52) ->evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
Y5o s a b size.
Proof.
intros M A B Len Width Run;rewrite <-Yeio in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s)in *.
assert(AS:Ya st(strlit "a")a)by(apply Yav;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yav;[discriminate|exact B]).
assert(LS:Ya st cn(n2w size))by(apply Yav;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YOZ)Ya10 panLang.Skip)(scan_suffix ci cn YOZ),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YaNz s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YOZ))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- destruct Width as[->| ->].
+ rewrite(YhzI st LS)in Body;destruct(evaluate(fixed_comparisons YcGm,st))as[[rr|]u]eqn:E;
[injection Body as -> _|contradiction(Ycna _ _ _ E)].
apply(Yet1 YcGm st u a b 20);[intros single off In;cbn[YcGm List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
+ rewrite(YhzY st LS)in Body;destruct(evaluate(fixed_comparisons Yda2,st))as[[rr|]u]eqn:E;
[injection Body as -> _|contradiction(Ycna _ _ _ E)].
apply(Yet1 Yda2 st u a b 52);[intros single off In;cbn[Yda2 List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body;
apply(YdF9 st fin a b 0 size M AS BS(N.le_0_l _)ltac:(destruct Width as[->| ->];reflexivity) (conj(YaS _ _ _)LS)Body).
Qed.
End QbmK.

Module Qk3.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QMh QX4 QgP.

Import QbvL.
Import QaJy QayG QGK QvE QaoU QmM QZn Qac QaP.
Import QbmK QaZF QbkQ QbbH.
Import QaXD Qa6t Qjd.
Definition Yc6 {F} (s:state 64 F)addr(d:word 64):=
option_map(fun byte=>Y7n(w2n byte)(w2n d mod 8))(Yg7 s(addr+n2w(w2n d / 8))%w).
End Qk3.

Module Q0N.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import alignment.
Import Qki Q2i QagC Q2w Qjd Qk3.
Definition YanC(order:word 64)cap key:=w2n order+(cap+1)*8<=w2n(key:word 64).
End Q0N.

Module Qfu.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import alignment.
Import Qki Q2i QagC Q2w Qjd Qk3.
Import Q0N Qak1 QxH Qdx QnG QnO QHY.
Lemma Yjrk {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size :
code s=Yi -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w -> Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) -> Ya s(strlit "stride") (n2w stride) -> Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(Y5R,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> Yj t tab off=Yj s tab off) /\
(forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab -> memory t a=memory s a) /\
Qdx.YbV s Y5R(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YXU=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof(Ycjk s YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
Lemma Yh8d {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(Yjrk two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & Upper & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YcqY u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Lemma YlGo {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~YTo nodes next a ->a<>Ye8 order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(Yh8d pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp
(YZS pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.

Definition YHk(tab order:word 64)cap(key:word 64)size :=
YanC order cap key \/ w2n key+size+7<=w2n tab.
Lemma YcaD tab nodes order cap key size:
YlR tab nodes order cap ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j)in(w2n nodes<=w2n a \/ w2n a+8<=w2n tab) /\YaiJ tab nodes cap a /\
forall pos,w2n pos<=cap ->a<>Ye8 order pos.
Proof.
intros(Header & Room & Lim)Above Fit j J a;unfold YHk,YanC in Above.
assert(Cell:w2n a=(w2n key+j)/8*8)by(unfold a,byte_align;rewrite w2n_align,Yzo by lia;reflexivity).
split;[lia|split;[split|]].
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite(Yq tab off ltac:(pose proof(w2n_lt nodes);lia))in Eq;lia.
- intros idx off B O Eq;apply(f_equal w2n)in Eq;assert(Small:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YqO nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)B ltac:(lia))in Eq;lia.
- intros pos Pos Eq;apply(f_equal w2n)in Eq;rewrite(YMs _ _ _ Lim Pos)in Eq;lia.
Qed.
Theorem YlGm {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->Yc6 t key d=Yc6 s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YcaD _ _ _ _ _ _(proj1 Layout)Above Fit j J)as(Lo & (Header & Nodes) & Ord).
pose proof(YlGo _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run)as Frame.
unfold Yc6;fold j;f_equal;apply(YaN1 _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End Qfu.

Module Q27.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Lemma YdYv {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j off:
YlR tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->off<32 ->
off<>0 ->(off<>8 /\off<>16 \/j<>ni /\j<>p) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes j(n2w off))=memory s(YbJ nodes j(n2w off)).
Proof.
intros(Low & Room & Limit)BI BL BN BP BJ Small NZ Kind T Read I L N P Run.
destruct(YaOL _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbJ nodes j(n2w off)))as[Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>YbJ nodes j(n2w off))by
(apply(Yyl tab nodes cap j(n2w off)56 Sep BJ);[rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]|reflexivity]).
unfold YOz in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbJ _ ?i(n2w ?k)=_=>pose proof(YagN nodes order cap i j k off Room ltac:(assumption)BJ ltac:(reflexivity)Small Eq)as[EI EO];intuition congruence end.
Qed.
End Q27.

Module QIC.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.




Lemma link_value {F} (s:state 64 F)nodes i off w:Yfa s nodes i off w ->YjY s nodes i off=w.
Proof. unfold Yfa,YjY;intros E;rewrite E;reflexivity. Qed.
End QIC.

Module Q2V.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import Qhj QaP.
Definition Yc63 {F} (s:state 64 F)tab ni:=
Ya s(strlit "t")tab /\Ya s(strlit "ni")ni /\Ya s(strlit "p")(n2w 0).
Definition Yc2Z {F} p tab ni:=forall(s t:state 64 F)ret,Yc63 s tab ni ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 56=Word ni.
Lemma YkUL {F} head tail tab ni:
all_returns(fun _=>false)head=true ->
framed(strlit "t")head=true ->framed(strlit "ni")head=true ->framed(strlit "p")head=true ->
@Yc2Z F tail tab ni ->@Yc2Z F(Seq head tail)tab ni.
Proof.
intros No FT FI FP Post s t ret(T & I & P)Run.
destruct(Ydl head tail s t ret(YK8(fun _=>false) (fun _=>False)ltac:(intros;discriminate)head No)Run)
as(u & H & E);apply(Post u t ret);[|exact E].
unfold Yc63,Ya in *;rewrite(Ybl _ _ FT s u None H Logic.I),
(Ybl _ _ FI s u None H Logic.I),(Ybl _ _ FP s u None H Logic.I);auto.
Qed.
Definition YaDc:=site[right_seq;right_seq;right_seq;right_seq]YYw.
Lemma Ykj9 {F} tab ni:@Yc2Z F YaDc tab ni.
Proof.
intros s t ret(T & I & P)Run.
change(evaluate(Seq(site[left_seq]YaDc) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydl _ _ _ _ _(YK8(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (site[left_seq]YaDc)eq_refl)Run)
as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If(Cmp Equal(Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site[left_seq]YaDc with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body eval]in Write;rewrite P in Write.
change(evaluate(Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")),s)=(None,u))in Write.
exact(proj1(proj2(YbE s u _(Var Local(strlit "ni"))_ _(Ybc _ _ _(n2w 56)T)I Write))).
Qed.
Lemma YkQW {F} tab ni:@Yc2Z F YYw tab ni.
Proof.
let p:=eval cbv[YYw Yus Yo7 Yka site Yh guestFn_htab_set panLang.body]in YYw in change(@Yc2Z F p tab ni).
do 4(apply YkUL;[reflexivity|reflexivity|reflexivity|reflexivity|]).
apply Ykj9.
Qed.
Theorem YkQ0 {F} (s t:state 64 F)tab nodes ni ret:
Yc63 s tab ni ->eval s(YeB 40)=Some(ValWord nodes) ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->Yj t tab 56=Word ni.
Proof.
intros(T & I & P)Read Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))YYw,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
eapply YkQW;[|exact Run];unfold Yc63;repeat split;apply Yav;[discriminate|exact T|discriminate|exact I|discriminate|exact P].
Qed.
End Q2V.

Module Q4p.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Qki Q1g.
Lemma YgR7 {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
memory t(Ye8 order j)=memory s(Ye8 order j).
Proof.
intros Layout BI BL BN BP BJ T Read I L N P Run.
destruct(YaOL _ _ _ _ _ _ _ _ _ T Read I L N P Run(Ye8 order j))as[Same|(w & Val & In)];[exact Same|exfalso].
pose proof Layout as(Low & Room & Limit).
assert(Hdr:(tab+n2w 56)%w<>Ye8 order j).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs _ _ _ Limit BJ)in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64))with 56 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia. }
unfold YOz in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:first[contradiction|match type of Eq with YbJ _ ?i(n2w ?k)=_=>exact(proj1(YaNa tab nodes order cap i i j k Layout ltac:(assumption)ltac:(assumption)BJ ltac:(reflexivity))Eq)end].
Qed.
End Q4p.

Module Q4q.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Lemma YeAp {F} fields(s t:state 64 F)nodes idx bit ret:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k(map fst fields) ->memaddrs s(YbJ nodes idx(n2w k)).
Proof.
revert s;induction fields as[|[off use_bit]tl IH];intros s Ns I Bit Run k In;[contradiction|].
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Body).
pose proof(proj1(Ybi _ _ _ _ Put))as Lu.
destruct In as[<-|In].
- assert(V:eval s(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0)))by(destruct use_bit;[exact Bit|reflexivity]).
exact(proj1(YbE _ _ _ _ _ _(YBj s _ _ _(n2w off)Ns I)V Put)).
- rewrite <-(proj1(evaluate_invariants _ _ _ _ Put)).
apply(IH u ltac:(unfold Ya;rewrite Lu;exact Ns)ltac:(unfold Ya;rewrite Lu;exact I)ltac:(unfold Ya;rewrite Lu;exact Bit)Body k In).
Qed.
Theorem Yd3I {F} (s t:state 64 F)tab nodes next cap bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YC0 s tab next cap ->w2n next<=w2n cap ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k[0;8;16;24] ->memaddrs s(YbJ nodes next(n2w k)).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaiE entry z tab next cap id eq_refl Head Bound Call)as(-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydn _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w)by(intro Eq;pose proof(proj1(Ydg tab 40 64 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & Get & Init & ->);change(eval pre(YeB 40)=Some v)in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
intros k In;change(memaddrs entry(YbJ nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(YbJ nodes next(n2w k))).
apply(YeAp Yade stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact Np])ltac:(apply Yav;[discriminate|exact Bp])Init k In).
Qed.
End Q4q.

Module Q54.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import Q2i QHa Qki Qvx.
Theorem YaSu {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(Ye8 order j)=memory s(Ye8 order j)).
Proof.
intros M T V H B P Lay Run;pose proof(YlGn _ _ _ _ _ _ _ _ _ _ _ _ _ M T V H B P Lay Run)as Keep.
pose proof(proj1 Lay)as R;pose proof R as(Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(YbJ nodes i(n2w off)))by(rewrite(YqO nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YaNa tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k & In & Eq);apply D;exact(proj1(YagN nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Ye8 order j)=w2n order+w2n j*8)by exact(YMs _ _ _ OR J).
assert(A:w2n nodes<=w2n(Ye8 order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(YaNa tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YMs _ pos _ OR ltac:(lia))in Eq;lia.
Qed.
End Q54.

Module Q8Y.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX Q2i.
Theorem YbR8 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall off w,off+8<=88 ->off<>24 ->off<>64 ->Yaj s tab off w ->Yaj t tab off w.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(Ycpb entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros off w Limit CountOff NextOff Slot.
pose proof(YZS pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
destruct(YdDj pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail)as(_ & Frame).
destruct(Post off w Limit NextOff Slot)as(Domain & Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Domain|change(Yj fin tab off=Word w);rewrite Frame by assumption;exact Cell].
Qed.
End Q8Y.

Module QcBO.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Lemma Ygtu {F} (s t:state 64 F)tab nodes order cap ni nl n p ret i off child:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n i<=cap ->
i<>ni ->(off=8 \/off=16) ->Ykm s nodes i off child ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes i off child \/(i=p /\Ykm t nodes i off ni).
Proof.
intros(Hdr & Room & Lim)BI BL BN BP Index Fresh O(V & D)T Read I L N P Run.
assert(D':memaddrs t(YbJ nodes i(n2w off)))by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
destruct(YaOL _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbJ nodes i(n2w off)))as[Same|(w & Hit & In)].
{ left;split;[unfold Yfa;rewrite Same;exact V|exact D']. }
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
unfold YOz in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as W;apply(f_equal fst)in Eq;cbn[snd]in W;cbn[fst]in Eq;subst w.
all:try match type of Eq with YbJ _ ?idx(n2w ?k)=_ =>
destruct(YagN nodes order cap idx i k off Room ltac:(assumption)Index ltac:(reflexivity)ltac:(lia)Eq)as(Same & Offset);
first[solve[exfalso;intuition congruence]|right;split;[symmetry;exact Same|split;assumption]]end.
exfalso;apply(Yyl tab nodes cap i(n2w off)56 Sep Index);[destruct O as[->| ->];reflexivity|reflexivity|exact Eq].
Qed.
End QcBO.

Module QJ1.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import QcBO.
Definition YkM(live:word 64->Prop)ni nl i:=live i \/i=ni \/i=nl.
Definition Ymu(tag:word 64->word 64)ni nl d bits i:=
if decide(i=ni)then d else if decide(i=nl)then bits else tag i.
Theorem YiVo {F} (s t:state 64 F)tab nodes order cap ni nl n p d bits live tag ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->Yqv s nodes bits live tag ->
Ykm s nodes ni 24 d ->Ykm s nodes nl 24 bits ->
memaddrs s(YbJ nodes ni(n2w 8)) ->memaddrs s(YbJ nodes ni(n2w 16)) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
Yqv t nodes bits(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP Fresh Free Sub Bound Parent Strict Tree NT LT D8 D16 T Read I L N P Run.
pose proof(Bound n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as End.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Tags:forall i v,w2n i<=cap ->Ykm s nodes i 24 v ->Ykm t nodes i 24 v).
{ intros i v B(Val & M);split;[unfold Yfa;rewrite(YdYv s t tab nodes order cap ni nl n p ret i 24 Range BI BL BN BP B eq_refl ltac:(discriminate)ltac:(left;split;discriminate)T Read I L N P Run);exact Val|rewrite Dom;exact M]. }
set(live':=YkM live ni nl);set(tag':=Ymu tag ni nl d bits).
assert(Old:forall i,live i ->tag' i=tag i)by(intros i V;unfold tag',Ymu;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d)by(unfold tag',Ymu;destruct(decide _);congruence).
assert(Leaf:tag' nl=bits)by(unfold tag',Ymu;repeat destruct(decide _);congruence).
assert(VI:live' ni)by(unfold live',YkM;auto).
assert(VL:live' nl)by(unfold live',YkM;auto).
assert(VN:live' n)by(unfold live',YkM;auto).
intros i[Live|[->| ->]].
- rewrite Old by exact Live;destruct(Tree i Live)as(Tag & Upper & Children).
split;[apply Tags;[apply Bound;exact Live|exact Tag]|split;[exact Upper|]].
intro Branch;destruct(Children Branch)as(l & h & EL & EH & LL & LH & LtL & LtH).
assert(Child:forall off c,off=8 \/off=16 ->Ykm s nodes i off c ->live c ->w2n(tag i)<w2n(tag c) ->
exists child,Ykm t nodes i off child /\ live' child /\w2n(tag i)<w2n(tag' child)).
{ intros off c Port Field LC Lt;destruct(Ygtu s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP(Bound i Live)
ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live)Port Field T Read I L N P Run)as[Same|(-> & Replacement)].
- exists c;rewrite Old by exact LC;unfold live',YkM;auto.
- exists ni;rewrite New;auto. }
destruct(Child 8 l(or_introl eq_refl)EL LL LtL)as(l' & Left & LLive & Lrank).
destruct(Child 16 h(or_intror eq_refl)EH LH LtH)as(h' & Right & HLive & Hrank).
exists l',h';auto 8.
- rewrite New;split;[exact(Tags _ _ BI NT)|split;[lia|intros _]].
destruct(YeBC s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist
ltac:(intro Eq;apply Fresh;rewrite Eq;exact Sub)ltac:(intro Eq;apply Free;rewrite Eq;exact Sub)NP T Read I L N P Run)as(_ & _ & _ & Branches & _).
destruct Branches as[(A & B)|(A & B)];[exists nl,n|exists n,nl];rewrite Leaf,(Old n Sub);unfold Ykm;rewrite Dom;intuition lia.
- rewrite Leaf;split;[exact(Tags _ _ BL LT)|split;[reflexivity|contradiction]].
Qed.
End QJ1.

Module QcTb.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import QHa Q1g.
Lemma Yg9h {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j:
YlR tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->j<>ni ->j<>nl ->j<>n ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes j(n2w 0))=memory s(YbJ nodes j(n2w 0)).
Proof.
intros(Low & Room & Limit)BI BL BN BP BJ DI DL DN T Read I L N P Run.
destruct(YaOL _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbJ nodes j(n2w 0)))as[Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>YbJ nodes j(n2w 0))by
(apply(Yyl tab nodes cap j(n2w 0)56 Sep BJ);reflexivity).
unfold YOz in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbJ _ ?i(n2w ?k)=_=>pose proof(YagN nodes order cap i j k 0 Room ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];intuition congruence end.
Qed.
End QcTb.

Module Q1h.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import QcBO.
Import QJ1 QcTb.
Definition Yr2(p ni root:word 64):=if decide(p=n2w 0)then ni else root.
Theorem YiVp {F} (s t:state 64 F)tab nodes order root cap ni nl n p d bits live tag ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->nl<>p ->~live ni ->~live nl ->live n ->
(p=n2w 0 ->n=root) ->(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->
YIN s nodes root bits cap live tag ->
Ykm s nodes ni 24 d ->Ykm s nodes nl 24 bits ->w2n(YjY s nodes nl 16)<=cap ->
memaddrs s(YbJ nodes ni(n2w 8)) ->memaddrs s(YbJ nodes ni(n2w 16)) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YIN t nodes(Yr2 p ni root)bits cap(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP LP Fresh Free Sub Top Parent Strict(Tree & Root & Bounds & Leaves)NT LT Ord D8 D16 T Read I L N P Run.
pose proof(Bounds n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as Width.
assert(DN:ni<>n)by(intro Eq;apply Fresh;rewrite Eq;exact Sub).
assert(LN:nl<>n)by(intro Eq;apply Free;rewrite Eq;exact Sub).
pose proof(YiVo s t tab nodes order cap ni nl n p d bits live tag ret Range BI BL BP Dist NP Fresh Free Sub Bounds Parent Strict Tree NT LT D8 D16 T Read I L N P Run)as NewOrder.
destruct(YeBC s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist DN LN NP T Read I L N P Run)as(Pi & Pl & Pc & _).
set(tag':=Ymu tag ni nl d bits);set(live':=YkM live ni nl).
assert(Original:forall i,live i ->tag' i=tag i)by(intros i V;unfold tag',Ymu;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d)by(unfold tag',Ymu;destruct(decide _);congruence).
assert(OldParent:forall i,live i ->i<>n ->YjY t nodes i 0=YjY s nodes i 0).
{ intros i V Diff;unfold YjY;rewrite(Yg9h s t tab nodes order cap ni nl n p ret i Range BI BL BN BP(Bounds i V)
ltac:(intro E;apply Fresh;rewrite <-E;exact V)ltac:(intro E;apply Free;rewrite <-E;exact V)Diff T Read I L N P Run);reflexivity. }
assert(Position:forall i,w2n i<=cap ->i<>ni ->i<>p ->YjY t nodes i 16=YjY s nodes i 16).
{ intros i B Fst Snd;unfold YjY;rewrite(YdYv s t tab nodes order cap ni nl n p ret i 16 Range BI BL BN BP B
eq_refl ltac:(discriminate) (or_intror(conj Fst Snd))T Read I L N P Run);reflexivity. }
assert(NewParent:live' ni /\tag' ni<>bits /\w2n(YjY t nodes ni 0)<=cap).
{ rewrite New,(link_value _ _ _ _ _ Pi);split;[unfold live',YkM;auto|split;[intros Eq;rewrite Eq in Strict;lia|exact BP]]. }
split;[exact NewOrder|split].
- unfold live',Yr2,YkM;destruct(decide(p=n2w 0));auto.
- split;[intros i[V|[->| ->]];auto|].
intros i[V|[->| ->]]isLeaf.
+ rewrite(Original i V)in isLeaf;destruct(Leaves i V isLeaf)as(OrderI & Par).
assert(NotP:i<>p)by(intro Eq;subst i;specialize(Parent V);rewrite isLeaf in Parent;lia).
rewrite(Position i(Bounds i V)ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact V)NotP);split;[exact OrderI|intro Different].
destruct(decide(i=n))as[->|Other].
* rewrite(link_value _ _ _ _ _ Pc);exact NewParent.
* assert(NotRoot:i<>root).
{ unfold Yr2 in Different;destruct(decide(p=n2w 0))as[Zero|];[rewrite <-(Top Zero);exact Other|exact Different]. }
destruct(Par NotRoot)as(VP & Branch & Grand).
rewrite(OldParent i V Other);set(pa:=YjY s nodes i 0)in *.
split;[unfold live',YkM;auto|split;[rewrite(Original pa VP);exact Branch|]].
destruct(decide(pa=n))as[->|Ne];[rewrite(link_value _ _ _ _ _ Pc);exact BI|rewrite(OldParent pa VP Ne);exact Grand].
+ rewrite New in isLeaf;rewrite isLeaf in Strict;lia.
+ rewrite(Position nl BL ltac:(congruence)LP);split;[exact Ord|intro Diff;rewrite(link_value _ _ _ _ _ Pl);exact NewParent].
Qed.
End Q1h.

Module QcfL.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh.
Lemma Yfxr {F} (s t:state 64 F)nodes i d b:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->Ykm s nodes i 24 b ->
evaluate(YHJ,s)=(Some panSem.Break,t) ->w2n d<=w2n b.
Proof.
intros B I D(V & Dom)E.
pose proof(Yar9 s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YHJ YrD Ybs7 site Yh guestFn_htab_set panLang.body]in YHJ in change YHJ with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in *;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaS.
assert(Di:Ya inner(strlit "d")d)by(apply Yav;[discriminate|exact D]).
fold YcIE in Body;rewrite(Yecy _ _ _ Bi Di)in Body.
destruct(N.ltb_spec(w2n b)(w2n d))as[Lower|Stop];[|exact Stop].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body;cbn[ValWord]in Body;
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(Yih q eq_refl _ _ _ Body)end.
Qed.
End QcfL.

Module QYM.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh.
Import QcfL.
Definition insertion_parent(live:word 64->Prop)(tag:word 64->word 64)(edge:word 64->word 64->Prop)(root d p i:word 64):=
(p=n2w 0 /\ i=root) \/ (live p /\ w2n(tag p)<w2n d /\edge p i).
Definition YjnA {F} (s:state 64 F)nodes(bits:word 64)(live:word 64->Prop)(tag:word 64->word 64) (edge:word 64->word 64->Prop):=
forall p i,live p ->tag p<>bits ->(Yfa s nodes p 8 i \/Yfa s nodes p 16 i) ->edge p i.
Theorem YhOO {F} (s t:state 64 F)nodes root d bits live tag edge:
(forall i,live i ->i<>n2w 0) ->Yqv s nodes bits live tag ->YjnA s nodes bits live tag edge ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->
(exists i p,Ya s(strlit "n")i /\live i /\Ya s(strlit "p")p /\insertion_parent live tag edge root d p i) ->
evaluate(YrD,s)=(None,t) ->exists i p,Ya t(strlit "n")i /\live i /\Ya t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i).
Proof.
intros NZ;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> Tree Edges B D Cut(i & p & I & Live & P & Parent)Run.
rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run;destruct(bool_decide(i=n2w 0))eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;destruct(clock s=?0)eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(YHJ,dec_clock s))as[rr u]eqn:E in Run.
destruct(Tree i Live)as(Tag & Width & Children).
assert(Repeat:YmW rr=true ->exists j,live j /\edge i j /\w2n(tag i)<w2n d /\
u=set_var(strlit "n")(ValWord j)(set_var(strlit "p")(ValWord i)(dec_clock s))).
{ intros Rep;destruct(decide(tag i=bits))as[Leaf|Branch].
- exfalso;destruct(YaWf(dec_clock s)u nodes i d(tag i)i i rr B I D Tag ltac:(rewrite Leaf;lia)E Rep)as(Lt & _);rewrite Leaf in Lt;lia.
- destruct(Children Branch)as(l & h & L & H & VL & VH & _).
destruct(YaWf(dec_clock s)u nodes i d(tag i)l h rr B I D Tag ltac:(auto)E Rep)as(Lt & [Left|Right]).
+ exists l;split;[exact VL|split;[apply Edges;[exact Live|exact Branch|left;exact(proj1 L)]|auto]].
+ exists h;split;[exact VH|split;[apply Edges;[exact Live|exact Branch|right;exact(proj1 H)]|auto]]. }
assert(Again:YmW rr=true ->evaluate(YrD,u)=(None,t) ->exists i p,Ya t(strlit "n")i /\live i /\Ya t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i)).
{ intros Rep Next;pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(Decrease:clock u<clock s)by lia.
destruct(Repeat Rep)as(j & V & Link & Lt & ->).
eapply(IH _ Decrease _ eq_refl Tree Edges);[apply Yav;[discriminate|apply Yav;[discriminate|exact B]]|apply Yav;[discriminate|apply Yav;[discriminate|exact D]]|exact Cut| |exact Next].
exists j,i;split;[apply YaS|split;[exact V|split;[apply Yav;[discriminate|apply YaS]|right;auto]]]. }
destruct rr as[[]|];try discriminate Run;try solve[apply Again;[reflexivity|exact Run]].
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|split;[exact Parent|exact(Yfxr(dec_clock s)u nodes i d(tag i)B I D Tag E)]]]].
- unfold Ya;rewrite(Ybs6 _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(Ybs6 _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
End QYM.

Module QYB.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QYM QMh QX4 QvE QaX Qav Qac.
Definition YlN {F}(s:state 64 F)nodes(p i:word 64):=Yfa s nodes p 8 i \/Yfa s nodes p 16 i.
End QYB.

Module QbV3.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import Qvx Qja Q1D.
Import Qhj QaP.
Import Q2V QbMP QZa.
Fixpoint sequence_prefix(k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq h t=>Seq h(sequence_prefix n t)|_,_=>panLang.Skip end.
Fixpoint sequence_rest(k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq _ t=>sequence_rest n t|_,_=>p end.
Lemma YfLX {F} k p(s:state 64 F):
evaluate(Seq(sequence_prefix k p)(sequence_rest k p),s)=evaluate(p,s).
Proof.
revert p s;induction k as[|k IH];intros p s.
- cbn[sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity.
- destruct p;try solve[cbn[sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity].
cbn[sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq(Seq _ _)_));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Seq p1 _)),(evaluate_eqn(Seq p1 p2));cbn[evaluate_body];rewrite !fix_clock_evaluate.
destruct(evaluate(p1,s))as[[r|]u];[reflexivity|pose proof(IH p2 u)as K;rewrite(evaluate_eqn(Seq _ _))in K;cbn[evaluate_body]in K;rewrite fix_clock_evaluate in K;exact K].
Qed.
Definition YcBY:=sequence_prefix 4 YYw.
Theorem YhI8 {F} (s t:state 64 F)ret:
evaluate(YYw,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(YcBY,s)=(None,u) /\evaluate(YaDc,u)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(YfLX 4 YYw s)in Run.
apply(Ydl YcBY YaDc s t ret(YK8(fun _=>false)(fun _=>False)ltac:(intros;discriminate)YcBY eq_refl)Run).
Qed.
Example reflected_prefix_writes:Yao2 YcBY=Some(firstn 7 Yas9).
Proof. vm_compute;reflexivity. Qed.
End QbV3.
