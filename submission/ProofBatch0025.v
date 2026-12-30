From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0011 ProofBatch0016 ProofBatch0014 ProofBatch0012 ProofBatch0008 ProofBatch0007 ProofBatch0003 ProofBatch0023 ProofBatch0009 ProofBatch0010 ProofBatch0024 ProofBatch0022 ProofBatch0006 ProofBatch0001 ProofBatch0018 ProofBatch0015 ProofBatch0020 ProofBatch0017 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.

Module QbqC.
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


Definition Ygp9 i:exp 64:=if i=?0 then Var Local(strlit "r0")else Op asm.Add[Var Local(strlit "r0");Const(n2w(32*i))].
Definition Ygqc a b c d:exp 64:=panLang.RStruct[Const(n2w a);Const(n2w b);Const(n2w c);Const(n2w d)].
Definition YdG3 i a b c d:prog 64:=Store(Ygp9 i)(Ygqc a b c d).
Definition YjJq: list(N*N*N*N*N):=[
(0,5544790254283102953,13698472384431417117,4628036095437277618,2762764518496934255);
(6,10102850021236865696,15026249742141879542,2169086236411634456,2710440286313254821);
(12,15230403791020821917,754611498739239741,7381016538464732716,1011752739694698287)].






Fixpoint write_modulus cs(tail:prog 64):=match cs with[]=>tail |(i,a,b,c,d)::rest=>Seq(YdG3 i a b c d)(write_modulus rest tail)end.
Definition Yhy9:=match YajV with Seq _(Seq _(Seq _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Definition YetT:=panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "r0");Const(n2w 416)]:prog 64.
Example actual_modulus_setup:YajV=Seq YetT(write_modulus YjJq Yhy9).
Proof. reflexivity. Qed.
End QbqC.

Module Qbjf.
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
Definition Yjq1:=panLang.Load YgM(indexed_address(strlit "r1")(strlit "d1")32).
Definition YeBT:=DecCall(strlit "linv")YgM(strlit "fq_inv") [Var Local(strlit "lead")]YJr.
Definition Ycxv:=Dec(strlit "lead")YgM Yjq1 YeBT.
Example inverse_data:arithmetic_body(arithmetic_function 9)(Yh guestFn_fq_inv)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ydjp {F} (s:state 64 F)n:=exists a b qb x y tmp lead v,
mapped s /\Ya s(strlit "r0")a /\Ya s(strlit "r1")b /\Ya s(strlit "q")qb /\
Ya s(strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\YXm s a 13 v /\
n<13 /\0<lead<YgS /\YuR s b n lead /\YPM s a /\YPM s b /\
YxS s a /\Yzn a b /\Yzn qb a /\Yzn qb b /\
Ya s(strlit "s0")x /\Ya s(strlit "s1")y /\Ya s(strlit "tmp")tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\YJy tmp a.
Lemma Ygno {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->mark p=true ->s=u.
Proof. destruct 1;congruence. Qed.
Lemma YhwZ {F} (s u:state 64 F)n:
Ydjp s n ->caller_path Yad2 YJr u Ycxv s ->YdTG u n.
Proof.
intros(a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep)Path.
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
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[lia|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold YcOQ;split;[exact UM|];unfold Ya;repeat first[solve[unfold YxS;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact(YYL s u b n lead Mem Slot)|apply(YbNF s u _(Cells _));assumption|unfold YxS in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold Ya;repeat first[split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qbjf.

Module QbkO.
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
Import Qbjf QO4 Qat QZ Qav QaY QadL QaX.
Import alignment.
Definition YcLv:=panLang.Call(Some(None,None))(strlit "memzero")
[Var Local(strlit "q");panLang.Const(n2w 416)]:prog 64.
Definition YbWe:=Seq YcLv Ycxv.
Definition clear_mark(p:prog 64):=match p with Seq(panLang.Call _ f _) (Dec key _ _ _)=>
bool_decide(f=strlit "memzero") && bool_decide(key=strlit "lead")|_=>false end.


Lemma YgKq {F} (s t:state 64 F)qb :
code s=Yi ->Ya s(strlit "q")qb ->aligned 3 qb -> w2n qb+416<=dimword 64 ->
evaluate(YcLv,s)=(None,t) ->locals t=locals s /\
forall base,w2n base+416<dimword 64 ->YJy qb base ->YaZG s t base.
Proof.
intros C Q Align Room E;destruct(YbI _ _ _ _ _ E Logic.I)
as(vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as <-.
destruct(Y2T s mid 416 qb p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look Align Room Body)as(_ & Out).
split;[reflexivity|intros base Fit Sep j k J K;unfold YsR;apply Out].
unfold YwE,YJy in *;rewrite Yq by lia;lia.
Qed.
Lemma Ydq9 {F} (s t:state 64 F)base n v:n<=13 ->YaZG s t base ->
YXm s base n v ->YXm t base n v.
Proof.
intros Bound Cells[Neg|(d & Small & V & NZ & High)];[left;split;[exact(proj1 Neg)|exact(YdfQ _ _ _ _ Cells(proj2 Neg))]|].
right;exists d;repeat split;try assumption;[|exact(YdfQ _ _ _ _ Cells High)].
intros Empty;apply NZ;intros k K;rewrite <-(Cells d k ltac:(lia)K);exact(Empty k K).
Qed.
Lemma Yh4y {F} (s t:state 64 F)n:
Ydjp s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\YJy qb a /\YJy qb b) ->
evaluate(YcLv,s)=(None,t) ->Ydjp t n.
Proof.
intros(a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep)Layout E.
destruct(Layout a b qb A B Q)as(Align & Room & Br & Sa & Sb).
destruct(YgKq _ _ qb(proj1 M)Q Align Room E)as(Loc & Cells).
pose proof(Cells a Ar Sa)as Ca;pose proof(Cells b Br Sb)as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(YP _ _ _ _ E M)|].
unfold Ya in *;rewrite Loc.
repeat first[assumption|exact(Ydq9 s t a 13 v ltac:(lia)Ca Degree)|exact(YatO s t b n lead(fun k K=>Cb n k N K)Slot)|exact(YbNF s t a Ca Ra)|exact(YbNF s t b Cb Rb)|
solve[unfold YxS;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma Yh3l {F} (s u:state 64 F)n:Ydjp s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\YJy qb a /\YJy qb b) ->
caller_path Yad2 YJr u YbWe s ->YdTG u n.
Proof.
intros Data Layout Path;unfold YbWe in Path;inversion Path;subst.
eapply YhwZ;[eapply Yh4y;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
End QbkO.

Module Qa41.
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
Definition YcNL key src q:=DecCall key One(strlit "fq_poly_deg")
[Var Local src;panLang.Const(n2w 13)]q:prog 64.
Local Opaque YJr Yi Yh evaluate.
Lemma YdIh {F} key src q(s u:state 64 F)ptr:
mapped s ->Ya s src ptr ->YxS s ptr ->
caller_path Yad2 YJr u(YcNL key src q)s ->
exists v st,caller_path Yad2 YJr u q st /\
YcqJ s ptr v /\memory st=memory s /\memaddrs st=memaddrs s /\
locals st=locals s |+ (key,v) /\ mapped st.
Proof.
intros M Ptr Acc Path;unfold YcNL in Path;inversion Path;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & Look & _)end.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
pose proof(proj1 M)as C;unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>set(entry:=st)in H;rename H into Body end.
match goal with H:caller_path _ _ _ q ?st|-_=>exists v,st;split;[exact H|]end.
split;[exact(Ydwa entry mid ptr v C eq_refl eq_refl Acc Body)|].
split;[exact(f_equal fst(@YRz F _(YsA 2) (Yh guestFn_fq_poly_deg)ltac:(vm_compute;reflexivity)entry mid _ C Body))|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|split;[reflexivity|exact(YP _ _ _ _ Body(M:mapped entry))]].
Qed.
Definition Ybqg:prog 64:=If(Cmp asm.NotLess(Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip.
Definition YbX6:=YcNL(strlit "d0")(strlit "r0")YbWe.
Example pass_scan_shape:YDj=YcNL(strlit "d1")(strlit "r1")(Seq Ybqg YbX6).
Proof. reflexivity. Qed.
Lemma YewO {F} (s t:state 64 F):
Ya s(strlit "d1")(n2w 0-n2w 1)%w ->evaluate(Ybqg,s)<>(None,t).
Proof.
intros D Run;rewrite evaluate_eqn in Run;cbn[Ybqg evaluate_body eval]in Run;rewrite D in Run.
change(evaluate(panLang.Break,s)=(None,t))in Run;rewrite evaluate_eqn in Run;discriminate Run.
Qed.
End Qa41.

Module Qbte.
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
Definition YeQa {F} (s:state 64 F):=exists a b qb x y tmp,
Ya s(strlit "r0")a /\Ya s(strlit "r1")b /\Ya s(strlit "q")qb /\
Ya s(strlit "s0")x /\Ya s(strlit "s1")y /\Ya s(strlit "tmp")tmp /\
YPM s a /\YPM s b /\YxS s a /\YxS s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\YJy qb a /\YJy qb b /\YJy a b /\YJy tmp a.
Local Opaque YDj YJr YbWe YbX6 Yi evaluate.
Lemma YewN {F} (s u:state 64 F):
caller_path Yad2 YJr u(Seq Ybqg YbX6)s ->
evaluate(Ybqg,s)=(None,s) /\caller_path Yad2 YJr u YbX6 s.
Proof. intros P;inversion P;subst;pose proof(Yf4O Ybqg s mid eq_refl H2)as Eq;subst mid;auto. Qed.
Theorem Yj6o {F} (s u:state 64 F):
mapped s ->YeQa s ->caller_path Yad2 YJr u YDj s ->
exists n,YdTG u n.
Proof.
intros M(a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Ra & Rb & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep)Path.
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
exists n;eapply Yh3l;[| |exact Rest].
- destruct(Rb n Small)as(lead & Slot & L).
assert(Pos:0<lead)by(destruct(N.eq_dec lead 0);[exfalso;exact(NZ(proj2(YcZp _ _ _ _ Slot)e))|lia]).
assert(Cells:forall base,YaZG s st base)by(intros base j k J K;unfold YsR;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(Ydq9 s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold YsR;rewrite Mem;reflexivity))Degree)|].
assert(Access:YxS st a)by(unfold YxS;rewrite Dom,Dom1;exact Aa).
repeat first[assumption|exact(conj Pos L)|exact(YYL s st b n lead Data Slot)|exact(YbNF s st a(Cells a)Ra)|exact(YbNF s st b(Cells b)Rb)|
solve[apply Yea1;unfold YJy in *;lia]|solve[unfold Ya;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold Ya in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End Qbte.

Module Qbfv.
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
Import QaFO Qbu QdG.
Local Opaque evaluate source_work.
Lemma YdLk {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last).
Proof.
intro Path;induction Path;intros r t E;[eauto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
Qed.
Definition bypassed {F} mark p(s:state 64 F):=
evaluate(before_mark mark p,s)=evaluate(p,s) /\
source_work YI(before_mark mark p)s=source_work YI p s.
Local Ltac open_tail_evaluation :=
match goal with |- evaluate(?l,?st)=evaluate(?r,?st)=>
rewrite(evaluate_eqn l st),(evaluate_eqn r st);cbn[evaluate_body]end.
Local Ltac open_tail_work :=
match goal with |- source_work _ ?l ?st=source_work _ ?r ?st=>
rewrite(Ybn _ l st),(Ybn _ r st);cbn[work_layer]end.
Lemma YbFe {F} mark key p target:normal_tail mark key p=Some target ->
forall(s:state 64 F),bypassed mark p s \/ exists u,caller_path mark target u p s.
Proof.
induction p;intros Q st;cbn[normal_tail]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;right;exists st;apply at_mark;exact Mark];try discriminate Q.
- destruct(bool_decide _)eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn[before_mark];rewrite Mark.
destruct(eval st e)as[v|]eqn:V.
2:{ left;split;[open_tail_evaluation;rewrite V|open_tail_work;rewrite V];reflexivity. }
destruct(bool_decide(s=shape_of v))eqn:Sh.
2:{ left;split;[open_tail_evaluation;rewrite V,Sh|open_tail_work;rewrite V,Sh];reflexivity. }
destruct(IHp Q(set_var m v st))as[[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite V,Sh;unfold set_var in E;rewrite E|open_tail_work;rewrite V,Sh;unfold set_var in W;rewrite <-!Ybn,W];reflexivity.
+ right;exists u;eapply after_dec;[exact Mark|exact V|exact(proj1(bool_decide_spec _)Sh)|exact Path].
- unfold bypassed;cbn[before_mark];rewrite Mark.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+ left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A|open_tail_work;rewrite A];reflexivity.
+ destruct(IHp2 Q z)as[[E W]|(u & Path)].
* left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A;exact E|open_tail_work;rewrite A,<-!Ybn,W;reflexivity].
* right;exists u;eapply after_seq;eassumption.
- destruct(bool_decide _)eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn[before_mark];rewrite Mark.
Local Ltac bind_bypass := left;split;[open_tail_evaluation|open_tail_work;unfold Yi4];repeat first[rewrite fix_clock_evaluate|match goal with H:?x=_ |- context[?x]=>rewrite H end];reflexivity.
destruct(extra.OPT_MMAP(eval st)l)as[vs|]eqn:Args;[|bind_bypass].
destruct(lookup_code(code st)m0 vs)as[[b[ls rt]]|]eqn:Look;[|bind_bypass].
destruct(clock st=?0)eqn:Clock;[bind_bypass|].
destruct(evaluate(b,set_locals ls(dec_clock st)))as[[exit|]mid]eqn:Run;[destruct exit|];try solve[bind_bypass].
destruct(bool_decide(shape_of v=s) && bool_decide(shape_of v=rt))eqn:Shapes;[|bind_bypass].
destruct(IHp Q(set_var m v(set_locals(locals st)mid)))as[[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite Args,Look,Clock,!fix_clock_evaluate,Run,Shapes,E|open_tail_work;unfold Yi4;rewrite Args,Look,Clock,Run,Shapes,W];reflexivity.
+ right;exists u;eapply after_bind;[exact Mark|exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]|exact Run|exact(proj1(bool_decide_spec _)(proj1(proj1(Bool.andb_true_iff _ _)Shapes)))|exact(proj1(bool_decide_spec _)(proj2(proj1(Bool.andb_true_iff _ _)Shapes)))|exact Path].
Qed.
End Qbfv.

Module Qbyv.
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


Abbreviation before_pass_quote:=(YdL(YaZ YGL)(before_mark Yad2 YDj)).
Definition Yc2e:=12250165209153784684497018429397116824927.
Example reflected_prefix:before_pass_quote=Some Yc2e.
Proof. vm_compute;reflexivity. Qed.
Import Qbfv Qcfs.
Local Opaque YDj YJr YaZ YGL source_work evaluate.


Import QaET.
End Qbyv.

Module QbFn.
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
Lemma Yj6z {F} mark target(u v:state 64 F)p s:
caller_path mark target u p s ->caller_path mark target v p s ->u=v.
Proof.
intro P;revert v;induction P;intros last Other;inversion Other;subst;try congruence;try reflexivity.
all: repeat match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & ?)end.
all: repeat match goal with H:?x=Some ?a,G:?x=Some ?b|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all: repeat match goal with H:?x=(?a,?b),G:?x=(?c,?d)|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all:eapply IHP;eassumption.
Qed.
Definition YaLT:=List.map strlit["r0";"r1";"q";"s0";"s1";"tmp"].
Lemma YlRA key:In key YaLT ->
normal_tail Yad2 key YDj=Some YJr /\incoming_slot Yad2 key YDj=true.
Proof. cbn[YaLT List.map In];intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;reflexivity. Qed.
Theorem YgBE {F} (s t u last:state 64 F)key:
In key YaLT ->caller_path Yad2 YJr u YDj s ->
evaluate(YDj,s)=(None,t) ->evaluate(YJr,u)=(None,last) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last.
Proof.
intros In Path E Run;destruct(YlRA _ In)as(Shape & Good);split;[exact(YbsG _ key _ _ _ _ Path Good)|].
destruct(YgsR _ _ _ _ Shape _ _ _ _(reached_root YDj s)E)as(u' & last' & P & _ & R & Mem & Slots).
pose proof(Yj6z _ _ _ _ _ _ Path P)as Eq;subst u';rewrite Run in R;injection R as <-;auto.
Qed.
End QbFn.

Module QbIM.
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
Definition Ybgi(a b x:word 64):=w2n x+416<dimword 64 /\YJy x a /\YJy x b.
Lemma YcAL a b x:Ybgi a b x ->Ybgi b a x.
Proof. unfold Ybgi;tauto. Qed.
Record inverse_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:Ya s(strlit "r0")a;workspace_r1:Ya s(strlit "r1")b;
workspace_q:Ya s(strlit "q")qb;workspace_s0:Ya s(strlit "s0")x;
workspace_s1:Ya s(strlit "s1")y;workspace_tmp:Ya s(strlit "tmp")tmp;
workspace_a_reduced:YPM s a;workspace_b_reduced:YPM s b;
workspace_a_read:YxS s a;workspace_b_read:YxS s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:YJy qb a;workspace_q_b:YJy qb b;workspace_a_b:YJy a b;
workspace_s0_layout:Ybgi a b x;workspace_s1_layout:Ybgi a b y;workspace_tmp_layout:Ybgi a b tmp}.
Definition YjhJ {F} (s:state 64 F):=exists a b qb x y tmp,inverse_workspace s a b qb x y tmp.
Lemma YlRr {F} (s:state 64 F):YjhJ s -> YeQa s.
Proof.
intros(a & b & qb & x & y & tmp & [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy[Tr[Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque YDj YJr evaluate Yi.
Lemma YkUY {F} (s t:state 64 F)a b qb x y tmp n:
YdTG s n ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->
Ya s(strlit "q")qb ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->
w2n b+416<dimword 64 ->YJy tmp b ->
evaluate(YJr,s)=(None,t) ->
Ya t(strlit "r0")b /\Ya t(strlit "r1")a /\Ya t(strlit "q")qb /\
Ya t(strlit "s0")y /\Ya t(strlit "s1")tmp /\Ya t(strlit "tmp")x /\
YPM t b /\YPM t a.
Proof.
intros(a' & b' & qb' & x' & y' & tmp' & lead & inv & v & N & L & Inv & AB & QA & QB & Ctx & D & Degree & X' & Y' & T' & Tr & Ar & Sa)
A B Q X Y T Br Sb Run.
destruct Ctx as(Map & A' & B' & Q' & Rest).
unfold Ya in A',B',Q',X',Y',T';rewrite A in A';rewrite B in B';rewrite Q in Q';rewrite X in X';rewrite Y in Y';rewrite T in T'.
injection A' as <-;injection B' as <-;injection Q' as <-;injection X' as <-;injection Y' as <-;injection T' as <-.
assert(Ctx:YcOQ s a b qb n lead inv)by exact(conj Map(conj A(conj B(conj Q Rest)))).
destruct(QaY.Ya3 _ _ _ _ Run)as(mid & Div & Rot).
destruct(YixA _ _ _ _ _ _ _ _ _ N L Inv AB QA QB Ctx D Degree Div)
as((M & A1 & B1 & _ & _ & _ & _ & Ra & Rb & _) & _).
assert(P:Ya mid(strlit "s0")x /\Ya mid(strlit "s1")y /\Ya mid(strlit "tmp")tmp).
{ unfold Ya;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(Ybl key(While YO4 division_iteration)eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as(Xm & Ym & Tm).
destruct(Ydt3 mid t a b x y tmp(proj1 M)A1 B1 Xm Ym Tm Tr Rot)as(At & Bt & Xt & Yt & Tt & Cells).
assert(Qt:Ya t(strlit "q")qb)by(unfold Ya;rewrite(Ybl(strlit "q")YJr eq_refl _ _ _ Run Logic.I);exact Q).
repeat first[assumption|exact(YdYM mid t b(Cells b Br Sb)Rb)|exact(YdYM mid t a(Cells a Ar Sa)Ra)|split].
Qed.
Theorem YlVL {F} (s t:state 64 F)a b qb x y tmp:
mapped s ->inverse_workspace s a b qb x y tmp ->evaluate(YDj,s)=(None,t) ->
inverse_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run;assert(Arrays:YeQa s)by(apply YlRr;exists a,b,qb,x,y,tmp;exact Workspace).
destruct Workspace as[A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(YeQc _ _ _ _(reached_root YDj s)Run)as(u & last & Path & _ & Rot & _).
destruct(Yj6o _ _ M Arrays Path)as(n & Inputs).
assert(Registers:forall key,In key YaLT ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by(intros key In;exact(YgBE s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key YaLT ->Ya s key w ->Ya u key w)
by(intros key w In;unfold Ya;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key YaLT ->Ya last key w ->Ya t key w)
by(intros key w In;unfold Ya;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac Yg3 := cbn[YaLT List.map In];auto 7.
destruct(YkUY u last a b qb x y tmp n Inputs
(Enter(strlit "r0")_ ltac:(Yg3)A) (Enter(strlit "r1")_ ltac:(Yg3)B) (Enter(strlit "q")_ ltac:(Yg3)Q)
(Enter(strlit "s0")_ ltac:(Yg3)X) (Enter(strlit "s1")_ ltac:(Yg3)Y) (Enter(strlit "tmp")_ ltac:(Yg3)T)Br(proj2(proj2 St))Rot)
as(At & Bt & Qt & Xt & Yt & Tt & Rb' & Ra').
pose proof(proj2(proj2(Registers(strlit "r0")ltac:(Yg3))))as Mem.
assert(Cells:forall base,Ydaq last t base)by(intros base j k J K;unfold YsR;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
constructor;try assumption;try solve[eapply Exit;[Yg3|assumption]].
- exact(YdYM last t b(Cells b)Rb').
- exact(YdYM last t a(Cells a)Ra').
- unfold YxS;rewrite Dom;exact Ab.
- unfold YxS;rewrite Dom;exact Aa.
- unfold YJy in *;tauto.
- apply YcAL;exact Sy.
- apply YcAL;exact St.
- apply YcAL;exact Sx.
Qed.
End QbIM.

Module Qbhs.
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
Import QbIM Qa7T QAb.
Import Parameters.
Lemma YlRB hp i j:YbIF hp ->i<6 ->j<6 ->i<>j ->
YJy(YY4 hp i)(YY4 hp j).
Proof. intros(_ & Cap & _)I J Diff;change(w2n hp+2496<=2952790016)in Cap.
unfold YJy;rewrite !YcHL by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhrG hp i:YbIF hp ->i<6 ->w2n(YY4 hp i)+416<dimword 64.
Proof. intros(_ & Cap & _)I;change(w2n hp+2496<=2952790016)in Cap.
rewrite YcHL;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qbhs.

Module QVs.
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
Import QaFO Qbu QdG.
Import Qbfv Qab QQ Qb3.
Lemma YZY {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall root start,reached root start p s ->reached root start target u.
Proof.
induction 1;intros root start R;[exact R|..];apply IHcaller_path;eapply reached_child;[exact R| |exact R| |exact R|].
- eapply dec_run;eassumption.
- eapply seq_right_run;eassumption.
- eapply continuation_run;eassumption.
Qed.
Lemma YbhG {F} mark key p target prefix suffix(s:state 64 F)r t k:
normal_tail mark key p=Some target ->
@Ycm F YI(before_mark mark p)prefix ->1<=suffix ->
(forall u,caller_path mark target u p s ->mapped u ->forall r last j,
evaluate(target,u)=(r,last) ->r<>Some TimeOut ->source_work YI target u=Some j ->j<=suffix) ->
mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k+1<=prefix+suffix.
Proof.
intros Shape Prefix Positive Pay M E Good W;destruct(YbFe _ _ _ _ Shape s)as[[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));lia.
- destruct(YdLk _ _ _ _ _ Path _ _ E)as(last & Run).
destruct(YaQ YI target u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW).
pose proof(Pay u Path(path_mapped p s target u M(YZY _ _ _ _ _ Path p s(reached_root p s)))r last j Run Good J);lia.
Qed.
End QVs.

Module Qa3L.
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




Definition Yany(p:prog 64):=match p with Seq(While(Const _)_)_=>true|_=>false end.
Definition YajY:=match normal_tail Yany(strlit "unused")QaET.inverse_body with Some p=>p|None=>panLang.Skip end.
Definition YaWj:=match YajY with Seq _ q=>q|_=>panLang.Skip end.
Example YaU2:YajY=Seq YLm YaWj.
Proof. reflexivity. Qed.
Example YclC:normal_tail Yany(strlit "unused")QaET.inverse_body=Some YajY.
Proof. reflexivity. Qed.
Abbreviation init_quote:=(YdL(YaZ YGL)(before_mark Yany QaET.inverse_body)).
Abbreviation YetJ:=(Yl0(YaZ YGL)2 YaWj).
Definition YeAg:=14187748937359.
Definition Ycm1:=6125082604576892342248509215993836814691.
Example init_finish_prices:(init_quote,YetJ)=(Some YeAg,Some Ycm1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YLm YaWj source_work evaluate YaZ YGL.


Import QVs.
End Qa3L.

Module Qbfw.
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
Import QbIM Qa7T QAb.
Import Parameters.
Import Qa3L Qaw Qdw Qbhs QVs.
Local Opaque evaluate Yi.




Lemma YjbB k:In k YaLT ->incoming_slot Yany k YajV=true.
Proof. cbn[YaLT List.map In];intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Lemma YeEA {F} (s u:state 64 F)hp:YcYA s hp ->
caller_path Yany YajY u YajV s ->YcYA u hp.
Proof.
intros Layout Path name i Nth;unfold Ya;rewrite(YbsG _ name _ _ _ _ Path).
- exact(Layout name i Nth).
- apply YjbB;assert(H:In name YOO)by(eapply nth_error_In;exact Nth).
cbn[YOO YaLT List.map In]in H|-*;tauto.
Qed.
End Qbfw.

Module QyN.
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
Import QT QN QU Qbta QO4 QaJ QaF QaY QbN QaC.
Open Scope N_scope.
Local Opaque evaluate.
Import QaES QpN QnG Qak QZ Qav.
Definition copy_source off:exp 64:=Op Add([Var Local(strlit "src");Var Local(strlit "i")]++
if off=?0 then[]else[Const(n2w off)]).
Lemma YfHo {F} (s:state 64 F)src x off:Ya s(strlit "src")src ->Ya s(strlit "i")(n2w x) ->
eval s(copy_source off)=Some(ValWord(src+n2w(x+off))%w).
Proof. intros S I;unfold copy_source;destruct(N.eqb_spec off 0)as[->|NZ];cbn[app eval extra.OPT_MMAP];rewrite S,I.
- change(Some(ValWord(src+(n2w x+n2w 0))%w)=Some(ValWord(src+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(src+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(src+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma YWb {F} (s:state 64 F)e p v:
eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some v ->
exists w,v=ValWord w /\memory s p=panSem.Word w.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;destruct(is_wf_shape _ _)in V;[|discriminate V].
unfold mem_load in V;cbn[mem_load_f ValWord]in V;destruct(classical_dec(pred_set.IN p(memaddrs s)))in V;[|discriminate V].
destruct(memory s p)as[w]eqn:W;injection V as <-;exists w;auto.
Qed.
Definition copied_words {F} (origin s:state 64 F)src dst count:=
(forall k,k<48 ->memory s(src+n2w(8*k))%w=memory origin(src+n2w(8*k))%w) /\
(forall k,k<count ->memory s(dst+n2w(8*k))%w=memory origin(src+n2w(8*k))%w).


Definition YbpG off:=copy_store false off(copy_source off).


Definition YdeI:prog 64:=Seq(YbpG 0)(Seq(YbpG 8)(Seq(YbpG 16)(Seq(YbpG 24)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example actual_wide_copy:wide_block YAh=YdeI.
Proof. reflexivity. Qed.






Import QaX Qfx Qdr.
Lemma Yiac(a b c:word 64):((a||b)&&c)%w=((a&&c)||(b&&c))%w.
Proof. bitwise. Qed.
Lemma Yfo4 {F} (s:state 64 F)src dst:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->aligned 3 src ->aligned 3 dst ->
eval s(alignment_test YAh)=Some(ValWord(n2w 1)).
Proof.
intros S D As Ad;apply aligned_bitwise_and in As,Ad;cbn[alignment_test YAh Y1U guestFn_memcpy body eval extra.OPT_MMAP];rewrite S,D.
change(Some(ValWord(if bool_decide((((dst||(src||n2w 0))&&n2w 7)%w=n2w 0))then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES src))))),Yiac.
change((src && n2w 7)%w=n2w 0)in As;change((dst && n2w 7)%w=n2w 0)in Ad.
rewrite Ad,As;reflexivity.
Qed.
End QyN.

Module QaZB.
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
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L Qak QaUY Qbp Qalo.
Definition YbLN:exp 64:=Op asm.Add[Panop Mul[Const(n2w 34000);RField 0(Var Local(strlit "qr"))];Const(n2w 45000)].
Definition YaPZ:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[YbLN].


Definition Yaa9 q:=45000+34000*q.
Definition Yb5M:=5881.


Lemma YdK3 {F} (s:state 64 F)q r:
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
eval s YbLN=Some(ValWord(n2w(Yaa9(w2n q)))).
Proof.
intros Q;cbn[YbLN eval extra.OPT_MMAP];rewrite Q.
change(Some(ValWord((n2w 34000*q)+(n2w 45000+n2w 0))%w)=Some(ValWord(n2w(Yaa9(w2n q))))).
rewrite(proj1 WORD_ADD_0);replace q with(n2w(w2n q):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;unfold Yaa9;rewrite N.add_comm;reflexivity.
Qed.
Theorem Yj34 {F} (s t:state 64 F)ev balance q r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
Yaa9(w2n q)<dimword 64 ->w2n balance<=200000000 ->evaluate(YaPZ,s)=(None,t) ->
exists left,memory t(ev+n2w 64)%w=panSem.Word left /\w2n left+Yaa9(w2n q)=w2n balance /\w2n q<=Yb5M.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Run & _ & ->).
change(match eval s YbLN with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(YdK3 s q r QR)in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Y45 entry mid ev balance(n2w(Yaa9(w2n q)))ret Ev eq_refl Gas Run)as(left & Cell & Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold Yaa9 in Eq;unfold Yb5M;lia]].
Qed.
End QaZB.

Module QamD.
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
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L Qak QaUY Qbp Qalo.
Import QaZB.
Definition Yqe:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition YE7:=match Yqe with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition length_guard:=match Yqe with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Seq p _))))=>p|_=>panLang.Skip end.
Definition Ybct:=match YE7 with DecCall _ _ _ es _=>es|_=>[]end.




Lemma YeE0 {F} (s t:state 64 F):evaluate(length_guard,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[length_guard Yqe Yh guestFn_pre_alt_bn128_pairing_check body evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]|vs|nm vs]|]end;try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? in E end;discriminate E.
- injection E as <-;reflexivity.
Qed.
Lemma Yj2K {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:
code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge(Ya7(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
Yaa9(w2n q)<dimword 64 ->w2n balance<=200000000 ->evaluate(YaPZ,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call(strlit "bn254_pairing_check")Ybct pc ls rt ->
pc=Yh guestFn_bn254_pairing_check /\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q /\w2n q<=Yb5M.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(YeE0 _ _ Guard);subst at_call.
destruct(Yj34 _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left & _ & _ & Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(QaY.YxW _ _ _ _ E))).
destruct Entry as(vs & Args & Look & _).
change(Ybct)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
End QamD.

Module QboD.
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
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L Qak QaUY Qbp Qalo.
Import QaZB.
Definition YaP1:=Yh guestFn_bn254_pairing_check.
Definition pair_body:=match first_while YaP1 with Some(While _ p)=>p|_=>panLang.Skip end.
Definition pair_guard:=Cmp asm.Lower(Var Local(strlit "i")) (Var Local(strlit "n_pairs")):exp 64.
Definition pair_loop:=While pair_guard pair_body.




Abbreviation YcUY:=(YdL(YaZ YGL)pair_body).
Import Qbu Qbfv QVs.
Definition Yj5f:=1309720288254072318578631282303176487215519498.
Definition YgA7(p:prog 64):=match p with Seq(While _ _)_=>true|_=>false end.
Definition Yj5a:=match normal_tail YgA7(strlit "n_pairs")YaP1 with Some p=>p|None=>panLang.Skip end.
Definition YgA8:=match Yj5a with Seq _ q=>q|_=>panLang.Skip end.






Abbreviation prefix_quote:=(YdL(YaZ YGL)(before_mark YgA7 YaP1)).
Abbreviation YetJ:=(YdL(YaZ(inverse_table QaET.Yb1L))YgA8).
Import Qrp Qoy.
Definition YgBh:=5180919557135.
Definition Yj5d:=7094887353231421776903066116751113958866061.


Example checked_prefix:prefix_quote=Some YgBh.
Proof. vm_compute;reflexivity. Qed.


Definition YgBe count:=YI pair_loop+(YI pair_loop+Yj5f)*count.
Definition pair_loop_cost:=YgBe Yb5M.
Definition Yj46 count:=YgBh+YgBe count+Yj5d.
Definition YePm:=Yj46 Yb5M.







Local Opaque pair_body YI YaZ YGL source_work YnI.


Local Opaque pair_loop YgA8 evaluate source_work.
End QboD.

Module Qa3M.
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
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L Qak QaUY Qbp Qalo.
Import QboD QaZB QG3 QaVP QUz.
Definition YgAg:=(inverse_table QaET.Yb1L) |+ (strlit "bn254_pairing_check",YePm).
Definition YgAi:=YNJ YgAg(strlit "pre_alt_bn128_pairing_check").
Abbreviation paid_dispatch_quote:=(YdzR YLs YgAi(strlit "pre_alt_bn128_pairing_check")YNp).
Import QamD Qaw.
Definition Ygzz:=39809379277935734712148267198675288452418250709401114605982490.










Local Opaque YaZ Yi YePm YgAg YgAi Ygzz.


Import Qbyu Q0M QbvI.
Import GasLimit.
End Qa3M.

Module QnX.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Definition Yai0(p:prog 64) :=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "bn254_pairing_check")|_=>false end.





Lemma YacM {F} mark target(u s:state 64 F)a b :
mark(Seq a b)=false -> caller_path mark target u(Seq a b)s ->
exists z,evaluate(a,s)=(None,z) /\caller_path mark target u b z.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
Lemma YdFO {F} mark p(u s:state 64 F):
mark p=true -> caller_path mark p u p s ->u=s.
Proof. intros On P;inversion P;subst;congruence. Qed.

Import Qaa Qbp.



Definition charge_inputs {F} (s:state 64 F):=exists ev balance q rem,
code s=Yi /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Ya7(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
Yaa9(w2n q)<dimword 64 /\w2n balance<=200000000.
End QnX.

Module Qjl.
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
Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import Qzp QAq QbN QzV QaY QaC QaX.


Local Opaque evaluate.
Definition YbiU:exp 64:=Op Or[local_arg "q";panLang.Shift ast.Lsl(Const(n2w 1)) (local_arg "i")].
Definition bit_body:=Seq(Ywp(strlit "i"))Yclr.
Definition bit_loop:=While(YaUg(strlit "i"))bit_body.
Definition YkGk:=match Yclr with Seq(Assign _ _ e)_=>e|_=>Const(n2w 0)end.
Definition YkGm:=match Yclr with Seq _(If e _ _)=>e|_=>Const(n2w 0)end.
Definition YkGl:=match Yclr with Seq _(If _(Seq(Assign _ _ e)_)_)=>e|_=>Const(n2w 0)end.
Definition small_quotient(q:word 64):=w2n q<2^32.

Lemma Ya6N x y bits:0<bits -> x<2^bits -> y<2^bits -> N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0)as[->|X0];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0)as[->|Y0];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0)as[->|NZ];[lia|].
apply(proj2(N.log2_lt_pow2(N.lor x y)bits ltac:(lia)));rewrite N.log2_lor.
apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia)))|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia)))];assumption.
Qed.
Lemma YlGD {F} (s:state 64 F)q i v :
Ya s(strlit "q")q -> Ya s(strlit "i")i ->
small_quotient q -> w2n i<32 -> eval s YbiU=Some v ->
exists w,v=ValWord w /\ small_quotient w.
Proof.
intros Q I Low Bits E;cbn[YbiU local_arg eval extra.OPT_MMAP]in E;rewrite Q,I in E.
cbn[ValWord wordLang.word_sh]in E.
assert(Lt:(dimindex 64 <=? w2n i)=false)by(apply N.leb_gt;change(w2n i<64);lia).
unfold wordLang.word_sh in E;rewrite Lt,Bool.andb_false_r in E.
change(Some(ValWord(word_or q(word_or(word_lsl(n2w 1) (w2n i)) (n2w 0))))=Some v)in E.
injection E as <-;eexists;split;[reflexivity|]. unfold small_quotient,word_or.
rewrite word_lsl_n2w;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63(w2n i));[lia|].
rewrite N.mul_1_l;change(w2n(n2w 0:word 64))with 0;rewrite !w2n_n2w,N.lor_0_r.
assert(S:2^w2n i<2^32)by(apply N.pow_lt_mono_r;lia).
change(dimword 64)with 18446744073709551616 in *.
assert(S64:2^w2n i<18446744073709551616)by(eapply N.lt_trans;[exact S|reflexivity]).
rewrite !(N.mod_small(2^w2n i)_ S64).
assert(O:=Ya6N(w2n q) (2^w2n i)32 ltac:(lia)Low S).
rewrite N.mod_small;[exact O|eapply N.lt_trans;[exact O|reflexivity]].
Qed.

Definition YdjF {F} (s:state 64 F) := exists i q,
Ya s(strlit "i")i /\ Ya s(strlit "q")q /\ w2n i<=32 /\ small_quotient q.
Lemma YhKy {F} (s t:state 64 F)i q :
Ya s(strlit "i")i -> Ya s(strlit "q")q ->
0<w2n i<=32 -> small_quotient q -> evaluate(bit_body,s)=(None,t) -> YdjF t.
Proof.
intros I Q Range Low Run.
change bit_body with(Seq(Ywp(strlit "i")) (Seq(Assign Local(strlit "r")YkGk)
(If YkGm(Seq(Assign Local(strlit "r")YkGl) (Assign Local(strlit "q")YbiU))Skip)))in Run.
destruct(Ya3 _ _ _ _ Run)as(u & Dec & Tail).
destruct(YcU _ _ _ _ Dec)as(iv & V & ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as <-.
set(j:=(i-n2w 1)%w);set(u:=set_var(strlit "i") (ValWord j)s)in *.
assert(J:w2n j<32)by(unfold j;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n i);lia]).
destruct(Ya3 _ _ _ _ Tail)as(z & Shift & Branch);destruct(YcU _ _ _ _ Shift)as(rv & _ & ->).
set(z:=set_var(strlit "r")rv u)in *.
assert(Slots:Ya z(strlit "q")q /\ Ya z(strlit "i")j).
{ unfold z,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Slots as(ZQ & ZI).
destruct(YpI _ _ _ _ Branch)as[(flag & _ & _ & Take)| ->].
- destruct(Ya3 _ _ _ _ Take)as(z' & R & WriteQ);destruct(YcU _ _ _ _ R)as(v & _ & ->).
set(b:=set_var(strlit "r")v z)in *.
assert(B:Ya b(strlit "q")q /\ Ya b(strlit "i")j).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcU _ _ _ _ WriteQ)as(x & X & ->).
destruct(YlGD b q j x(proj1 B) (proj2 B)Low J X)as(w & -> & W).
exists j,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try apply(proj2 B);auto;lia.
- exists j,q;repeat split;auto;lia.
Qed.

Fixpoint assignments_only(p:prog 64) := match p with
|Assign _ _ _|Skip=>true |Seq a b|If _ a b=>assignments_only a && assignments_only b | _=>false end.
Lemma YcHT {F} p : assignments_only p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> r=None \/ r=Some Error.
Proof.
induction p;intros Check st fin r E;try discriminate Check;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- injection E as <- <-;auto.
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;auto.
- apply Bool.andb_true_iff in Check as(A & B);rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[res u]eqn:L;destruct(IHp1 A _ _ _ L)as[Normal|Bad];subst res;[exact(IHp2 B _ _ _ E)|injection E as <- <-;auto].
- apply Bool.andb_true_iff in Check as(A & B);destruct(eval st e)as[[[v]| | ]|];try solve[injection E as <- <-;auto].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.

Lemma YhKp {F} (s t:state 64 F) :
YdjF s -> evaluate(bit_loop,s)=(None,t) -> YdjF t.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> Inv E;rewrite evaluate_eqn in E;cbn[bit_loop evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct Inv as(i & q & I & Q & Small & Low).
cbn[YaUg eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
destruct(Z.ltb_spec(Zs(n2w 0:word 64)) (Zs i))as[l|neg];[|injection E as <-;exists i,q;auto].
assert(Pos:0<w2n i)by(change(0<Zs i)%Z in l;unfold Zs in l;destruct(_<=?_)in l;lia).
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(bit_body,dec_clock s))as[res u]eqn:B.
destruct(YcHT bit_body eq_refl _ _ _ B)as[Normal|Bad];subst res;[|discriminate E].
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
apply(IH(clock u)ltac:(lia)u eq_refl);[exact(YhKy(dec_clock s)u i q I Q ltac:(lia)Low B)|exact E].
Qed.

Import Qhj.
Theorem Yixu {F} (s t:state 64 F)val :
evaluate(Yh guestFn_div64by32,s)=(Some(panSem.Return val),t) ->
exists q remainder,val=panSem.RStruct[ValWord q;remainder] /\ small_quotient q.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0 & s1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0 & s2 & _ & B2 & _).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0 & s3 & Init & B3 & _);injection Init as <-.
set(entry:=set_var(strlit "i") (ValWord(n2w 32)) (set_var(strlit "r")r0(set_var(strlit "q") (ValWord(n2w 0))s))).
change(evaluate(Seq bit_loop YdsK,entry)=(Some(panSem.Return val),s3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(bit_loop,entry))as[r u]eqn:L.
destruct r as[r|];[injection B3 as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)bit_loop eq_refl _ _ _ L)|].
assert(Init:YdjF entry).
{ exists(n2w 32),(n2w 0);unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct(YhKp entry u Init L)as(i & q & _ & Q & _ & Small).
change YdsK with(panLang.Return(panLang.RStruct[local_arg "q";local_arg "r"]))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q in B3.
destruct(FLOOKUP(locals u)(strlit "r"))as[v|];[|discriminate].
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as <- _;exists q,v;auto|discriminate].
Qed.

Import Qay QaH Qoy QrR.
Local Opaque Yi Yh.
Fixpoint estimate_site(p:prog 64) : option(prog 64) :=
match p with
|Seq a(Dec name _ _ b as tail) => if bool_decide(name=aga)then Some p else
match estimate_site a with Some q=>Some q|None=>estimate_site tail end
|Seq a b|If _ a b=>match estimate_site a with Some q=>Some q|None=>estimate_site b end
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>estimate_site b|_=>None end.
Definition Ycmd:=match estimate_site(Yh guestFn_divmnu)with Some p=>p|None=>Skip end.
Definition YbwN:=match Ycmd with Seq a _=>a|_=>Skip end.
Definition Ycjy:=match Ycmd with Seq _(Dec _ _ _(Seq _ b))=>b|_=>Skip end.
Example estimate_region_ast:Ycmd=Seq YbwN(Dec aga One(Const(n2w 1)) (Seq YbFW Ycjy)).
Proof. reflexivity. Qed.
Definition YiDi:=match YbwN with If g _ _=>g|_=>Const(n2w 0)end.
Definition YiDk:=match YbwN with If _(Seq _(Assign _ _ e))_=>e|_=>Const(n2w 0)end.
Definition YiDe:=map local_arg["ujn";"ujn1";"vtop"].
Definition Yk45:=Seq(Assign Local qhat(RField 0(local_arg "qr"))) (Assign Local(strlit "rhat") (RField 1(local_arg "qr"))).
Example estimate_ast : YbwN=If YiDi
(Seq(Assign Local qhat(Const(n2w 4294967295))) (Assign Local(strlit "rhat")YiDk))
(DecCall(strlit "qr") (Comb[One;One]) (strlit "div64by32")YiDe Yk45).
Proof. reflexivity. Qed.

Lemma Yge0 {F} (s t:state 64 F)e value r :
eval s e=Some(ValWord value) ->
evaluate(Seq(Assign Local qhat e) (Assign Local(strlit "rhat")r),s)=(None,t) ->
Ya t qhat value.
Proof.
intros V E;destruct(Ya3 _ _ _ _ E)as(u & A & B);destruct(YcU _ _ _ _ A)as(w & W & ->).
rewrite V in W;injection W as <-;destruct(YcU _ _ _ _ B)as(z & _ & ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbfW {F} (s t:state 64 F)g a b :
evaluate(If g a b,s)=(None,t) -> evaluate(a,s)=(None,t) \/ evaluate(b,s)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| | ]|];try discriminate.
destruct(negb _);auto.
Qed.
Lemma YiDm {F} (s t:state 64 F) :
code s=Yi -> evaluate(YbwN,s)=(None,t) -> exists q,Ya t qhat q /\ small_quotient q.
Proof.
intros Code E;rewrite estimate_ast in E;destruct(YbfW _ _ _ _ _ E)as[Take|Take];clear E;rename Take into E.
- exists(n2w 4294967295);split;[eapply Yge0;[|exact E];reflexivity|reflexivity].
- destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & _ & L & Call & Body & ->).
assert(D:FLOOKUP Yi(strlit "div64by32")=Some([(strlit "hi",One);(strlit "lo",One);(strlit "d",One)],(Yh guestFn_div64by32,Comb[One;One])))by(vm_compute;reflexivity).
assert(P:pc=Yh guestFn_div64by32).
{ rewrite Code in L;exact(lookup_body _ _ _ _ _ _ _ _ D L). }
subst pc;destruct(Yixu _ _ _ Call)as(q & rem & -> & Bound).
exists q;split;[|exact Bound]. apply YcI;[discriminate|].
eapply Yge0;[|exact Body];cbn[local_arg eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Example correction_coefficients : loop_prices YI YbFW=Some(4,33).
Proof. reflexivity. Qed.
Definition YcMo:=4+33*2^32.
Theorem YiDn {F} (s mid t:state 64 F)r k :
mapped s -> evaluate(YbwN,s)=(None,mid) ->
let entry:=set_var aga(ValWord(n2w 1))mid in
evaluate(YbFW,entry)=(r,t) -> r<>Some TimeOut ->
source_work YI YbFW entry=Some k -> k<=YcMo.
Proof.
intros Map Setup entry Run NT Work.
destruct(YiDm _ _(proj1 Map)Setup)as(q & Q & Low).
assert(Slot:Ya entry qhat q)by
(unfold entry,qhat,aga,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
pose proof(YfRG entry t r(YP _ _ _ _ Setup Map)Run NT)as Ticks.
unfold Ya1Y in Ticks;rewrite(YvB _ _ _ _ Slot)in Ticks.
pose proof(Yas0 _ _ _ _ entry k correction_coefficients Work)as Fine.
rewrite Run in Fine;cbn[snd]in Fine;unfold YcMo,small_quotient in *;destruct(bool_decide _)in Ticks;lia.
Qed.

Import QbBU QbvG Qdx Qu6 Qrp Qb6 Qb3.
Definition YiDj:=YdL YcOO YbwN.
Example estimate_price_checked : YiDj=Some 1150.
Proof. reflexivity. Qed.

Definition tail_price:=normal_quote_using(division_loop_extra 1)YaU0 Ycjy.
Definition Ycjw:=option_map(fun tail=>1+(1150+(2+(1+(YcMo+tail)))))tail_price.
Local Transparent Yh.
Lemma YiaQ {F} n : tail_price=Some n -> @Ycm F YI Ycjy n.
Proof.
apply YAk;[apply Ybd9|].
unfold Ycjy,Ycmd;cbn[Yh guestFn_divmnu body estimate_site];cbn[loop_obligations];repeat split;division_obligations.
Qed.
Local Opaque tail_price Ycmd YbwN Ycjy YcMo YbFW.
Theorem YiaL {F} n : Ycjw=Some n -> @Ycm F YI Ycmd n.
Proof.
unfold Ycjw;destruct tail_price as[tail|]eqn:Cost;[|discriminate];intros[= <-]s r t k Map E NT W.
rewrite estimate_region_ast in E,W.
refine(Ys3 s _ _ 1150 _ _ _ r t k E NT W).
- intros o u h;apply(Ye7 _ YdsC YbwN 1150 estimate_price_checked s o u h Map).
- intros mid Setup res last h Run Good Work;refine(Yqr _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v[= <-]z o j;refine(Ys3(set_var aga(ValWord(n2w 1))mid)YbFW Ycjy YcMo tail _ _ o z j).
+ intros out fin price;apply(YiDn s mid fin out price Map Setup).
+ intros u Loop out fin price;apply(YiaQ tail Cost u out fin price).
exact(YP _ _ _ _ Loop(YP _ _ _ _ Setup Map)).
Qed.
Example region_price_checked : Ycjw=Some 1752440687144141325498.
Proof. vm_compute;reflexivity. Qed.
End Qjl.

Module Q8R.
Import Base.
Import words.
Import lemmas.
Import QaBR.
Open Scope N_scope.

Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=192*hi+r /\ r<192.
Definition YagM a j r := 2*r+(a/2^j mod 2).
Lemma YeSu a j :
a/2^j=2*(a/2^(N.succ j))+(a/2^j mod 2).
Proof.
rewrite N.pow_succ_r' by lia.
replace(2*2^j)with(2^j*2)by ring.
rewrite <-N.Div0.div_div by(try apply N.pow_nonzero;discriminate).
exact(N.div_mod(a/2^j)2 ltac:(discriminate)).
Qed.

Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;reflexivity. Qed.
Lemma division_bit a j q r : prefix_division a(N.succ j)q r ->
let v:=YagM a j r in
if v <? 192 then prefix_division a j q v
else prefix_division a j(N.lor q(2^j)) (v-192).
Proof.
intros(hi & -> & Prefix & Small)v.
pose proof(YeSu a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=192*(2*hi)+v)by(unfold v,YagM;lia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v 192)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,YagM in *;lia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/192 /\r=a mod 192.
Proof.
intros(hi & Q & A & R);change(2^0)with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
Lemma YePR a : a<=2^32 ->
45000+34000*(a/192)<dimword 64.
Proof. intro Len;pose proof(N.div_mod a 192 ltac:(discriminate));change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Len;lia. Qed.
End Q8R.

Module QbBY.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Definition YeWu:exp 64:=Op And[panLang.Shift ast.Lsr(local_arg "a") (local_arg "i");panLang.Const(n2w 1)].
Definition Ya9z:exp 64:=Op Or[panLang.Shift ast.Lsl(local_arg "r") (panLang.Const(n2w 1));YeWu].
Definition Ybxl:prog 64:=If(Cmp NotLower(local_arg "r") (local_arg "b"))
(Seq(Assign Local(strlit "r")(Op Sub[local_arg "r";local_arg "b"])) (Assign Local(strlit "q")YbiU))panLang.Skip.
Definition YaND:=Seq(Ywp(strlit "i"))
(Seq(Assign Local(strlit "r")Ya9z)Ybxl).
Definition YacE:=While(YaUg(strlit "i"))YaND.



Lemma YeWr {F} (s:state 64 F)a i :Ya s(strlit "a")a ->Ya s(strlit "i")i ->
w2n i<64 ->eval s YeWu=Some(ValWord(n2w(w2n a/2^w2n i mod 2))).
Proof.
intros A I Bits;cbn[YeWu eval local_arg extra.OPT_MMAP];rewrite A,I.
assert(Lt:(dimindex 64<=?w2n i)=false)by(apply N.leb_gt;exact Bits).
cbn[ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change(Some(ValWord(word_and(word_lsr a(w2n i)) (n2w 1)))=Some(ValWord(n2w(w2n a/2^w2n i mod 2)))).
unfold word_and;rewrite w2n_lsr;change(w2n(n2w 1:word 64))with(N.ones 1).
rewrite N.land_ones;reflexivity.
Qed.
Lemma Yg6H {F} (s:state 64 F)a i r :Ya s(strlit "a")a ->Ya s(strlit "i")i ->
Ya s(strlit "r")r ->w2n i<64 ->w2n r<192 ->
eval s Ya9z=Some(ValWord(n2w(YagM(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(YeWr _ _ _ A I Small)as Bit.
unfold Ya9z;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w(2*w2n r+b)))).
rewrite YcZP;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.

Lemma YdWA {F} (s:state 64 F)q i :
Ya s(strlit "q")q ->Ya s(strlit "i")i ->w2n i<64 ->
eval s YbiU=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i)))).
Proof.
intros Q I Bits;cbn[YbiU eval QAq.local_arg Qa0.local_arg extra.OPT_MMAP];rewrite Q,I.
assert(Lt:(dimindex 64<=?w2n i)=false)by(apply N.leb_gt;exact Bits).
cbn[ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change(Some(ValWord(word_or q(word_or(word_lsl(n2w 1)(w2n i))(n2w 0))))=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i))))).
rewrite YcZP,word_lsl_n2w;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63(w2n i));[lia|].
unfold word_or;rewrite w2n_n2w,N.mul_1_l,N.mod_small;[reflexivity|change(2^w2n i<2^64);apply N.pow_lt_mono_r;lia].
Qed.
End QbBY.

Module Qcps.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Local Opaque evaluate.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a /\Ya s(strlit "b") (n2w 192) /\
Ya s(strlit "i")iw /\Ya s(strlit "q")q /\Ya s(strlit "r")r /\
w2n iw=i /\ prefix_division(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals]in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F)a j :
j<64 -> division_state s a(N.succ j) ->evaluate(YaND,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw & q & r & A & B & I & Q & R & Index & Inv)Run.
destruct(Ya3 _ _ _ _ Run)as(u & Dec & Tail).
destruct(YcU _ _ _ _ Dec)as(iv & V & ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as <-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in *.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya3 _ _ _ _ Tail)as(z & Shift & Branch).
destruct(YcU _ _ _ _ Shift)as(rv & V & ->).
assert(Low:w2n r<192)by(destruct Inv as(? & _ & _ & L);exact L).
change(eval u Ya9z=Some rv)in V.
rewrite(Yg6H u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)Low),J in V.
injection V as <-;set(v:=YagM(w2n a)j(w2n r))in *.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in *.
assert(Fit:v<dimword 64)by(unfold v,YagM;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w 192))by(unfold z,u;slots).
pose proof(division_bit _ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Ybxl,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Ybxl evaluate_body eval QAq.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64))with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?192)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya3 _ _ _ _ Branch)as(y & Sub & Write).
destruct(YcU _ _ _ _ Sub)as(rv & V & ->).
cbn[eval QAq.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as <-.
set(rw:=(n2w v-n2w 192)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in *.
destruct(YcU _ _ _ _ Write)as(val & V & ->).
change(eval y YbiU=Some val)in V.
rewrite(YdWA y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:192<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-192).
{ unfold rw;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;change(192<=w2n(n2w v:word 64));rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Ya6N;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End Qcps.

Module Qaaq.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Import Qcps Qhj QaX.
Local Opaque evaluate.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state s a i ->evaluate(YacE,s)=(None,t) ->division_state t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn[YacE evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[YaUg eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(YaND,dec_clock s))as[res u]eqn:Body.
destruct(YcHT YaND eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition YbwE:=panLang.Return(panLang.RStruct[local_arg "q";local_arg "r"]):prog 64.
Definition YarA:=Dec(strlit "q")One(panLang.Const(n2w 0))
(Dec(strlit "r")One(panLang.Const(n2w 0)) (Dec(strlit "i")One(panLang.Const(n2w 64))
(Seq YacE YbwE))).
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/192):word 64);ValWord(n2w(w2n a mod 192):word 64)].
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w 192) ->
evaluate(YarA,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0 & t3 & Init & B3 & _);injection Init as <-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq YacE YbwE,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(YacE,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)YacE eq_refl _ _ _ L). }
assert(Init:division_state entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;exact(w2n_lt a). }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer _ _ _ D)as(Qu & Re).
rewrite evaluate_eqn in B3;cbn[YbwE evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Definition Yauo:=match Yh guestFn_udivmod with Seq p _=>p|_=>panLang.Skip end.
Definition YaRL:=match Yh guestFn_udivmod with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Example division_shape:Yh guestFn_udivmod=Seq Yauo(Seq YaRL YarA).
Proof. reflexivity. Qed.
Theorem YiY7 {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w 192) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?192 then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn YaRL s)in E.
change YaRL with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)192)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End Qaaq.

Module Qlu.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import extra.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 192)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qag Qcv.
Lemma division_preserves_frame {F} (s t:state 64 F)r:
code s=Yi ->Ya s(strlit "b")(n2w 192) ->
evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf6 no_reads YgZ(Seq YaRL YarA)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:
code s=Yi ->Ya s(strlit "n")n ->
entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=quotient_result n /\Yx mid=Yx s.
Proof.
intros C N(vs & Args & Look & Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(YiY7 entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.




Definition Ygqz:=match Yqe with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YghR:=match Yqe with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition YlvN:=Seq YaPZ(Seq length_guard YE7).
Definition Yixw:=DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod")pairing_div_args YlvN.
Example wrapper_reads:Yqe=Dec(strlit "msg")One Ygqz(Dec(strlit "n")One YghR Yixw).
Proof. reflexivity. Qed.
Definition Ycvf {F} (s:state 64 F)n:=exists msg,
eval s Ygqz=Some(ValWord msg) /\
eval(set_var(strlit "msg")(ValWord msg)s)YghR=Some(ValWord n).

Lemma Yab0 {F} mark target(u s:state 64 F)key sh e b w:
mark(Dec key sh e b)=false ->eval s e=Some(ValWord w) ->
caller_path mark target u(Dec key sh e b)s ->caller_path mark target u b(set_var key(ValWord w)s).
Proof. intros Off Val P;inversion P;subst;try congruence;match goal with H:eval s e=Some _ |- _=>rewrite Val in H;injection H as <- end;assumption. Qed.
Lemma YaCW {F} mark target(u s:state 64 F)key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off P;inversion P;subst;try congruence;eauto 9. Qed.
Theorem Ydfx {F} (s caller:state 64 F)n:
code s=Yi ->Ycvf s n ->
caller_path Yai0 YE7 caller Yqe s ->
exists charge paid,Yx charge=Yx s /\code charge=Yi /\
FLOOKUP(locals charge)(strlit "qr")=Some(quotient_result n) /\
reached Yqe s YaPZ charge /\ evaluate(YaPZ,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros C(msg & M & N)P;rewrite wrapper_reads in P.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl M P)as PM.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl N PM)as PN.
set(s1:=set_var(strlit "msg")(ValWord msg)s)in *.
set(s2:=set_var(strlit "n")(ValWord n)s1)in *.
destruct(YaCW Yai0 _ _ _ _ _(strlit "udivmod")_ _ ltac:(vm_compute;reflexivity)PN)
as(pc & ls & rt & v & mid & Entry & Run & Rest).
destruct(pairing_division_effect s2 mid n pc ls rt v C eq_refl Entry Run)as(Val & Frame).
set(charge:=set_var(strlit "qr")v(set_locals(locals s2)mid))in *.
destruct(YacM _ _ _ _ _ _ eq_refl Rest)as(paid & Meter & PG).
destruct(YacM _ _ _ _ _ _ eq_refl PG)as(here & Guard & PB).
pose proof(YdFO Yai0 YE7 _ _ ltac:(vm_compute;reflexivity)PB)as Eq;subst here.
exists charge,paid;split;[exact Frame|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
split;[unfold charge;rewrite <-Val;reflexivity|].
split;[|auto].
rewrite wrapper_reads;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact M|reflexivity]]|eapply dec_run;[exact N|reflexivity]]|eapply continuation_run;[exact Entry|exact Run|rewrite Val;reflexivity|]]|apply seq_left_run].
destruct Entry as(vs & Args & Look & Clock);unfold lookup_code in Look;change(code s2)with(code s)in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as _ _ <-;rewrite Val;reflexivity|discriminate].
Qed.




Definition YeZh {F} (s:state 64 F):=exists ev bal,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Ya7(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=200000000.



Import Classical.
Import Qab.
Lemma YhFZ {F} (s t:state 64 F):
Yx t=Yx s ->memaddrs t=memaddrs s ->
YeZh s ->YeZh t.
Proof.
intros Frame Domain(ev & bal & Ev & Read & Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ya7 in Read|-*;cbn[eval]in Read|-*.
rewrite(Ydy s _ _ _ Ev)in Read;rewrite(Ydy t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YiBX {F} (s caller:state 64 F)n:
mapped s ->Ycvf s n ->w2n n<=2^32 ->YeZh s ->
caller_path Yai0 YE7 caller Yqe s ->
exists charge paid,charge_inputs charge /\evaluate(YaPZ,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Ydfx _ _ _(proj1 M)Len Path)as(charge & paid & Frame & Code & QR & R & Fee & Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YhFZ s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)
as(ev & bal & Ev & G & Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold Yaa9;rewrite w2n_n2w,N.mod_small;[apply YePR;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
End Qlu.

Module QbRu.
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
Import Qag QmJ QaMD QJw Qdr.
Import QboA Q75.
Import QPo QAi Qrp.
Import QqD.
Import QdG Qdt QaYr QgZ Qbp Qdx.

Import Qalo.
Fixpoint selected_leaf idx p(plan:pre_plan p):option(mlstring*N):=
match plan with
|Last _=>None
|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)
else option_map(fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)
end.





Import QOO QA7.







Fixpoint route_max leaf fallback p(plan:pre_plan p):option N:=match plan with
|Last q=>fallback q
|Arm i name tail rest=>Ylp 5(YCC N.max(leaf name) (Ylp 1(route_max leaf fallback tail rest)))
end.
End QbRu.

Module QaIC.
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

Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Lemma YbYu {F} key sh f args tail a b(s:state 64 F) :
mapped s ->
(forall body ls rt,entry_call s f args body ls rt ->YbV(set_locals ls(dec_clock s))body a) ->
@Ycm F YI tail b ->
YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as <-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as <-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(call body ls ret Entry)as paid;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaQ YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as <- _;
pose proof(cont entry o final z mid T good H)end.
injection W as <-;lia.
Qed.

Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Definition Yj8r:=before_mark Yai0 Yqe.
Definition Y8y:=match YE7 with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QaZB.
Definition Y8w:=2360.
Definition YaYc:=2590459777903.
Example prefix_price:YdL(YaZ YGL)Yj8r=Some Y8w.
Proof. vm_compute;reflexivity. Qed.
Example post_price:YdL(YaZ YGL)Y8y=Some YaYc.
Proof. vm_compute;reflexivity. Qed.
Example checker_cut:normal_tail Yai0(strlit "ev")Yqe=Some YE7.
Proof. reflexivity. Qed.
Definition wrapper_cost:=Y8w + YI YE7 + YePm + YaYc - 1.
Definition YeQm {F} (s:state 64 F):=forall caller,
caller_path Yai0 YE7 caller Yqe s ->exists charge paid,
charge_inputs charge /\evaluate(YaPZ,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).







Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Ast.








Local Opaque YNp wrapper_cost YLs YaZ Yi Ygzz.






Import Qbyu Qbp QaUY QU QbvI.



Import Qlu.







Import QcZ Qap QiG QAz QY Qak MessageFields.
Import Classical.
Definition YiPX {F} (s:state 64 F):= exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s(ev+n2w 112)%w /\Yj s ev 112=panSem.Word msg /\
memaddrs s(msg+n2w 96)%w /\Yj s msg 96=panSem.Word n /\
memaddrs s(ev+n2w 64)%w /\Yj s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=200000000.
Lemma YiPQ {F} (s:state 64 F):mapped s ->YiPX s ->YeQm s.
Proof.
intros M(ev & msg & n & gas & Ev & DM & Msg & DN & Len & DG & Gas & Fit & Cap)caller.
apply(YiBX s caller n M).
- exists msg;split;[exact(YeC _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(YeC _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.



Import QbRu.
End QaIC.

Module Qawg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU Qak QY Qag QQ QamD QaZB Qav QaM QnX Qdr QgZ QaX QJ Qrd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Y5U {F} (s:state 64 F)e addr v:
eval s e=Some(ValWord addr) ->eval s(panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)as[D|];[exact D|discriminate].
Qed.

Lemma YePx {F} (s t:state 64 F)ev q rem:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
evaluate(YaPZ,s)=(None,t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros C Ev QR Run;destruct(YbI(strlit "charge_gas") [YbLN]s t None Run Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Call & _).
change(match eval s YbLN with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(YdK3 s q rem QR)in Args;injection Args as <-.
rewrite C,Yagr in Look;injection Look as <- <- <-.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v & u & Loaded & _).
lazymatch type of Loaded with eval ?entry _=Some _ => exact(Y5U entry(Yfl(strlit "ev")64)_ v(Ydy entry _ ev 64 Ev)Loaded)end.
Qed.

Import QaIC Qlu QcZ Qab.
Lemma YaGv {F} mark target(s caller:state 64 F)k sh e p:
mark(Dec k sh e p)=false -> caller_path mark target caller(Dec k sh e p)s ->
exists v,eval s e=Some v.
Proof. intros B P;inversion P;subst;try congruence;eauto. Qed.

Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 112=panSem.Word msg /\
Yj s msg 96=panSem.Word n /\Yj s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=200000000.

Theorem Yj6A {F} (s:state 64 F):mapped s ->frame_values s ->YeQm s.
Proof.
intros Map(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl P)as(v & Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(Y5U s(Yfl(strlit "ev")112)_ v(Ydy s _ ev _ Ev)Read).
pose proof(YeC s ev 112 msg Ev DM Msg)as M.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl NPath)as(v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(Y5U st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybc st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Ycvf s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Ydfx _ _ _(proj1 Map)L Path)as(charge & paid & Frame & C & QR & R & Fee & Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(YePx charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YiPQ s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End Qawg.

Module Qou.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import QxI Qfb QY Qawg.


Lemma YarT {F} (s:state 64 F)e w:eval s(panLang.Load One e)=Some(ValWord w) ->
exists addr,eval s e=Some(ValWord addr) /\memaddrs s addr /\memory s addr=panSem.Word w.
Proof.
intro E;pose proof E as V;cbn[eval]in V;destruct(eval s e)as[[[addr]| |]|]eqn:A;try discriminate V.
exists addr;split;[reflexivity|split;[exact(Y5U s e addr _ A E)|exact(Ym5 s e addr w A E)]].
Qed.






Lemma release_lookup a:FLOOKUP Yi(Ye0R a)=Some([(strlit "m",One)],
(match a with ScratchMark=>Yh guestFn_scratch_release|FrameMark=>Yh guestFn_frame_mem_release end,One)).
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Qou.

Module QvJ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import QbL Qnr QaH Qay QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yb8K key:prog 64:=Seq(Assign Global key(Var Local(strlit "m")))(panLang.Return(Const(n2w 0))).
Definition Y0g f(x:exp 64):=Call(Some(None,None))f[x].
Lemma Yc5e {F} key(s t:state 64 F)mark value:
Ya s(strlit "m")mark ->evaluate(Yb8K key,s)=(Some(panSem.Return value),t) ->
globals t=globals s |+ (key,ValWord mark) /\ memory t=memory s.
Proof.
intros arg E;unfold Yb8K in E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite arg in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _ <-;split;reflexivity|discriminate E].
Qed.
Theorem Ycyy {F} f key x(s t:state 64 F):
FLOOKUP Yi f=Some([(strlit "m",One)],(Yb8K key,One)) ->code s=Yi ->
evaluate(Y0g f x,s)=(None,t) ->
exists mark,eval s x=Some(ValWord mark) /\globals t=globals s |+ (key,ValWord mark) /\ memory t=memory s /\locals t=locals s.
Proof.
intros Decl C E;destruct(YaQ YI(Y0g f x)s)as[j J].
destruct(YBG _ _ _ _ _ E J)as(vs & b & ls & sh & rv & z & n & Args & L & Body & _ & -> & _).
rewrite C in L;destruct(YdY _ _ _ _ _ _ _ _ Decl L)as(m & -> & Arg & ->).
cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:V;[injection Args as ->|discriminate Args].
destruct(Yc5e _(set_locals ls(dec_clock s))z m rv Arg Body)as[G M];exists m;repeat split;auto.
Qed.
Definition Yb8J f key:=FLOOKUP Yi f=Some([(strlit "m",One)],(Yb8K key,One)).
Example scratch_release_decl:Yb8J(strlit "scratch_release")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_release_decl:Yb8J(strlit "frame_mem_release")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
End QvJ.

Module QKk.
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
Import QQ.
Import Qaw Qae.
Import Parameters.
Import Qdw.
Import QqB Qjm QVC.

Import QvJ.
Inductive mark_source:=local_mark(key:mlstring)|Yb8k(key:mlstring)(offset:N).
Definition YdFD a:exp 64:=match a with local_mark k=>Var Local k |Yb8k k off=>panLang.Load One(increment k(n2w off))end.
Definition saved_mark {F} (s:state 64 F)a(w:word 64):=match a with
|local_mark k=>Ya s k w
|Yb8k k off=>exists base,Ya s k base /\memory s(base+n2w off)%w=panSem.Word w end.
End QKk.

Module QlA.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Inductive release_pair:=system_pair|transaction_pair|continuation_pair|child_pair.
Definition Yabx pair:=match pair with
|system_pair=>Var Local(strlit "system_mark")|transaction_pair=>Var Local(strlit "tx_frame_mark")
|continuation_pair=>Var Local(strlit "child_mark")
|child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 208)])end:exp 64.
Definition YajJ pair:=match pair with
|system_pair|transaction_pair=>panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 88)])
|continuation_pair=>Var Local(strlit "child_mem_mark")
|child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 224)])end:exp 64.
Definition YbKT(x y:exp 64):=match x,y with
|Var Local a,Var Local b=>bool_decide(a=b)
|panLang.Load One(Op Add[Var Local a;panLang.Const i]),panLang.Load One(Op Add[Var Local b;panLang.Const j])=>bool_decide(a=b) &&bool_decide(i=j)
|_,_=>false end.
Lemma YcZJ x y:YbKT x y=true ->x=y.
Proof.
unfold YbKT;repeat match goal with |- context[match ?z with _=>_ end]=>destruct z;try discriminate end;
intros Q;first[apply bool_decide_spec in Q;congruence|apply andb_true_iff in Q as[A B];apply bool_decide_spec in A,B;congruence].
Qed.
Definition YkFS:=[system_pair;transaction_pair;continuation_pair;child_pair].
Definition YbMi(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[x]=>if bool_decide(f=strlit "scratch_release")then
List.find(fun pair=>YbKT x(Yabx pair))YkFS else None|_=>None end.
Lemma Ykc9 p pair:YbMi p=Some pair ->p=Y0g(strlit "scratch_release")(Yabx pair).
Proof.
destruct p;cbn[YbMi];try discriminate;destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
destruct l as[|e[|more tail]];try discriminate;destruct(bool_decide(m=strlit "scratch_release"))eqn:F;[|discriminate];apply bool_decide_spec in F;subst m.
intro Found;apply List.find_some in Found as[_ Same];apply YcZJ in Same;subst;reflexivity.
Qed.
Definition YghO prior f(args:list(exp 64)):=if bool_decide(f=strlit "frame_mem_release")then
match prior,args with Some pairing,[x]=>YbKT x(YajJ pairing)|_,_=>false end else true.
Fixpoint check_release_pair prior(p:prog 64):bool:=match p with
|Seq a b=>check_release_pair prior a && check_release_pair(YbMi a)b
|While _ b|Dec _ _ _ b=>check_release_pair None b
|If _ l r=>check_release_pair None l &&check_release_pair None r
|DecCall _ _ f _ b=>negb(bool_decide(f=strlit "frame_mem_release")) &&check_release_pair None b
|panLang.Call(Some(_,Some(_,(_,h))))f args=>YghO prior f args && check_release_pair None h
|panLang.Call _ f args=>YghO prior f args
|_=>true end.
End QlA.
