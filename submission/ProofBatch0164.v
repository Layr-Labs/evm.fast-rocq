From Candidate Require Import ProofBatch0024 ProofBatch0012 ProofBatch0001 ProofBatch0007 ProofBatch0008 ProofBatch0000 ProofBatch0004 ProofBatch0002 ProofBatch0003 ProofBatch0006 ProofBatch0010 ProofBatch0014 ProofBatch0005 ProofBatch0041 ProofBatch0039 ProofBatch0044 ProofBatch0028 ProofBatch0030 ProofBatch0042 ProofBatch0154 ProofBatch0048 ProofBatch0155 ProofBatch0073 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0026 ProofBatch0043 ProofBatch0019 ProofBatch0119 ProofBatch0120 ProofBatch0059 ProofBatch0034 ProofBatch0163 ProofBatch0017 ProofBatch0018 ProofBatch0068 ProofBatch0020 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0013 ProofBatch0076 ProofBatch0029 ProofBatch0040 ProofBatch0021 ProofBatch0025 ProofBatch0070 ProofBatch0047 ProofBatch0159 ProofBatch0049 ProofBatch0035 ProofBatch0161 ProofBatch0157 ProofBatch0086 ProofBatch0072 ProofBatch0085 ProofBatch0057 ProofBatch0015 ProofBatch0063 ProofBatch0022 ProofBatch0045 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0156 ProofBatch0096 ProofBatch0101 ProofBatch0060 ProofBatch0126 ProofBatch0127 ProofBatch0125 ProofBatch0078 ProofBatch0088 ProofBatch0090 ProofBatch0102 ProofBatch0069 ProofBatch0046 ProofBatch0053 ProofBatch0055 ProofBatch0089 ProofBatch0087 ProofBatch0054 ProofBatch0036 ProofBatch0084 ProofBatch0066 ProofBatch0037 ProofBatch0099 ProofBatch0100 ProofBatch0111 ProofBatch0124 ProofBatch0098 ProofBatch0097 ProofBatch0122 ProofBatch0121 ProofBatch0067 ProofBatch0062 ProofBatch0080 ProofBatch0144 ProofBatch0109 ProofBatch0064 ProofBatch0103 ProofBatch0058 ProofBatch0056 ProofBatch0082 ProofBatch0061 ProofBatch0140 ProofBatch0075 ProofBatch0050 ProofBatch0145 ProofBatch0146 ProofBatch0162 ProofBatch0051 ProofBatch0118 ProofBatch0077 ProofBatch0093 ProofBatch0083 ProofBatch0104 ProofBatch0128 ProofBatch0074 ProofBatch0071 ProofBatch0031 ProofBatch0033 ProofBatch0129 ProofBatch0138 ProofBatch0134 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0095 ProofBatch0132 ProofBatch0133 ProofBatch0123 ProofBatch0131 ProofBatch0135 ProofBatch0139 ProofBatch0092 ProofBatch0081 ProofBatch0091 ProofBatch0106 ProofBatch0116 ProofBatch0117 ProofBatch0079 ProofBatch0112 ProofBatch0113 ProofBatch0137 ProofBatch0130 ProofBatch0142 ProofBatch0141 ProofBatch0094 ProofBatch0143.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require FunctionalExtensionality Arith Lia List Classical Relations ZArith.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QdZP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QN.
Import Ast.
Import QT Qda Qa3C.
Import list.
Import Qa6G QaP QQ Qao Qay.
Import finite_map.
Import QN QT QU QbT QQ QJ Qao QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import Qu6 Qir Qa8 QdJ1 QbM Qay.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdJ2.
Theorem YlCy {F} bound(s:state 64 F)al bl:mapped s ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->w2n al<=bound ->QbT.Ybq s(Yh guestFn_common_prefix_length) (YkP0 bound).
Proof.
intros M Al Bl Small;rewrite YkOz.
assert(Bound:QbT.Ybq s(DecCall(strlit "n")One(strlit "min") [Var Local(strlit "al");Var Local(strlit "bl")] (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While Yb1I Yb1J) (panLang.Return(Var Local(strlit "n")))))) (YA(Yh guestFn_common_prefix_length)
+(9+((1+operand_steps(panLang.Const(n2w 0:word 64)))+(1+((4+(4+prefix_round)*bound)+(1+operand_steps(Var Local(strlit "n"):exp 64)))))))).
{ apply(YkOx(strlit "n")One(strlit "min")_ _ _ _ s[ValWord al;ValWord bl]);[cbn[extra.OPT_MMAP eval];rewrite Al,Bl;reflexivity|].
intros p ls rt Look;unfold lookup_code in Look;rewrite(proj1 M),Yb1N in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split.
- intros r t k E NT W;exact(YdY(F:=F)(fun _=>None)ltac:(intros f ps p sh n _ Q;discriminate Q)_ _ YkOy _ r t k(M:mapped(set_locals _(dec_clock s)))E NT W).
- intros v u Run;lazymatch type of Run with evaluate(_,?en)=_=>assert(En:Ya en(strlit "a")al/\Ya en(strlit "b")bl)by(split;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)end.
pose proof(eq_trans(eq_sym Run)(Yadk _ al bl(proj1 En)(proj2 En)))as Same;injection Same as -> ->.
apply YaPX;intros z[= <-]_.
apply Yxw.
+apply(prefix_scan_work bound _(YSh true al bl)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*unfold YSh;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
+intros w _ r t k _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. }
intros r t k E NT W;refine(N.le_trans _ _ _(Bound r t k E NT W)_);unfold YkP0.
assert(A1:YA(Yh guestFn_common_prefix_length)<=10)by(vm_compute;discriminate).
assert(A2:operand_steps(panLang.Const(n2w 0:word 64))<=3)by(vm_compute;discriminate).
assert(A3:operand_steps(Var Local(strlit "n"):exp 64)<=3)by(vm_compute;discriminate).
set(x:=(4+prefix_round)*bound);lia.
Qed.
End QdZP.
Module QdZQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QJ QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QaP QQ Qao Qay.
Import finite_map.
Import QN QT Qns QQ QJ Qao QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM Qbx Qa8.
Local Opaque source_work.
Section Charge.
Context {F:Type}.
Definition bill(s:state 64 F)p:=match source_work YA p s with Some n=>n|None=>0 end.
Lemma billed s p:source_work YA p s=Some(bill s p).
Proof. unfold bill;destruct(Yaz YA p s)as[k ->];reflexivity. Qed.
Lemma YlCz s a b t:evaluate(a,s)=(None,t)->bill s(Seq a b)=1+(bill s a+bill t b).
Proof.
intro E;pose proof(billed s(Seq a b))as W;rewrite YaO in W;cbn[work_layer]in W;rewrite E,<-!YaO,(billed s a),(billed t b)in W;now injection W.
Qed.
Lemma YlD0 s x sh e p v:eval s e=Some v ->bill s(Dec x sh e p)<=YA(Dec x sh e p)+bill(set_var x v s)p.
Proof.
intro E;pose proof(billed s(Dec x sh e p))as W;rewrite YaO in W;cbn[work_layer]in W;rewrite E,<-YaO,billed in W.
unfold set_var,set_locals in*;destruct(bool_decide _)in W;injection W as<-;lia.
Qed.
Lemma YlD1 s e a b w:eval s e=Some(ValWord w) ->bill s(If e a b)=YA(If e a b)+bill s(if negb(bool_decide(w=n2w 0))then a else b).
Proof.
intro E;pose proof(billed s(If e a b))as W;rewrite YaO in W;cbn[work_layer]in W;rewrite E in W.
cbn[ValWord]in W;destruct(negb(bool_decide(w=n2w 0)))in W|-*;rewrite<-YaO,billed in W;injection W as<-;reflexivity.
Qed.
Lemma YlD2 s k sh f args q vs pc ls rt v z:extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->bill s(DecCall k sh f args q)<=YA(DecCall k sh f args q)+ (bill(set_locals ls(dec_clock s))pc+bill(set_var k v(set_locals(locals s)z))q).
Proof.
intros A L R;pose proof(billed s(DecCall k sh f args q))as W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;rewrite A,L in W.
destruct(clock s=?0)in W;[injection W as<-;lia|].
rewrite R,!billed in W;destruct(andb _ _)in W;injection W as<-;lia.
Qed.
Lemma YlD3(root:prog 64)(start:state 64 F):forall p,reached_loops root start(fun _ _=>None)p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma YlD4 s p t n:mapped s ->evaluate(p,s)=(None,t) ->normal_quote_using(fun _ _=>None)(YaI Yb0u)p=Some n ->bill s p<=n.
Proof.
intros M E Q;refine(YUL p s(fun _ _=>None)_(Yb12 p s)p n _ Q s None t _(reached_root _ _)M E ltac:(discriminate)(billed _ _)).
apply YlD3.
Qed.
End Charge.
End QdZQ.
Module QdZR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaC QJ QU QoM QN.
Import Ast.
Import QT Qa3C.
Import list.
Import Qa6H QgX Qa6I QaP Qbg Qa6J Quu QQ Qa6N Qay.
Import finite_map.
Import QN QT Qa6J QU QQ QJ QgX Qa6I QaC QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM QdZP QdKC.
Local Opaque source_work.
Import QdZQ.
Lemma prefix_zero {F}(s u:state 64 F)pc ls rt val seg key level klen:mapped s ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")(n2w 0) ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->QJ.entry_call s(strlit "common_prefix_length")Yb1P pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->bill(set_locals ls(dec_clock s))pc<=40.
Proof.
intros M Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb1P in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord(n2w 0);ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YlCy 0 en(n2w 0)(klen-level)%w M _ _(N.le_refl _)_ _ _ Run ltac:(discriminate)(billed _ _)).
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem narrow_extension {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yb1S,s)=(None,t) ->Y3U t \/(empty_step s t/\ bill s Yb1S<=118).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
destruct(classical_dec(Yb1t s))as[Pos|Zero];[left;exact(Yb1w s t Code Pos E(or_introl Off))|].
destruct(Yd3 _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1u s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(Yd3 _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;pose proof(YxK a node 40 sl y Na Len Read2)as Vy;subst y.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as<-;rewrite Len in M';injection M' as<-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite<-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in*.
pose proof(YHU _ _ _ _ _ b v Call)as Clock.
destruct(Yhn _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaS.
destruct(Yb1v b vs seg _ S L Args)as(key&lv&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb1P pc ls rt).
{ exists vs;auto. }
destruct(Yb1Q b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w& -> &Small&_).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite<-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level/\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current&Nd).
pose proof(Yb1Y after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(Yrw _ _ _ _ Guard)in Tail.
destruct(Yka4 after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;split.
2:{ pose proof(prefix_zero b z pc ls rt _ seg key lv klen M S L K Lv Kl Site Run)as Price.
eapply N.le_trans;[eapply YlD0;exact Read|].
apply N.le_trans with(6+112);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact Read2|].
apply N.le_trans with(6+106);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD2;[exact Args|exact Look|exact Run]|].
eapply N.le_trans with(25+(40+41));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[exact Price|]]|exact(N.le_refl _)].
rewrite(YlD1 _ _ _ _ _ Guard).
eapply N.le_trans with(10+31);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
assert(Ma:mapped after)by exact(YI _(set_locals ls(dec_clock b))_ _ Run M).
eapply N.le_trans;[eapply YlD4;[exact Ma|exact Tail|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply YcJ;[discriminate|]);assumption.
Qed.
End QdZR.
Module QdZS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaN QaC QJ Qf6 QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E QgX QaP Qa6J Qa6K QQ Qay.
Import finite_map.
Import QN QT Qa6J QU QQ QJ Qf6 Qa6E QaN QgX QaC QoM QI2 QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM QdKC.
Local Opaque source_work.
Import QdZQ QdZR.
Theorem narrow_choice {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yqt,s)=(None,t) ->Y3U t \/(empty_step s t/\ bill s Yqt<=208).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybg(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
destruct(YcCx s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrw _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ynk _ _ _ _ Guard)in E;destruct(Yd3 _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Ypv _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIy _ _ entry u Code Check)as ->;destruct(Ypv _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybiu entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y3U fin \/(empty_step z fin/\ bill z actions<=134)).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(narrow_extension z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
unfold actions;rewrite(YlD1 _ _ _ _ _ G1),B1,(YlD1 _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1i z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns)Price]].
+left;exact(Yb1e(strlit "k")s fin eq_refl P).
+right;split.
2:{ let p:=eval hnf in Yqt in change(bill s p<=208).
rewrite(YlD1 _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YlCz _ _ _ _ Check),(YlCz _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YlD4;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YlD4;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcJ;[discriminate|assumption])]].
Qed.
End QdZS.
Module QdZT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QaC QJ Qf6 QYC QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E Qa6F QgX QaP Qbg Qa6J QQ Qa6L Qay.
Import finite_map.
Import QN QT Qns Qa6J QU QQ QJ Qf6 Qa6F Qa6E QaN QgX QaFj QYC QaC QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM.
Local Opaque source_work.
Import QdZQ QdZS.
Theorem narrow_row {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydi,s)=(None,t) ->~inactive(strlit "go")t -> (Yp6 t "level"<Yp6 s "level" \/ (bill s Ydi<=268/\ exists node,Ya s(strlit "node")node/\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(Yd3 _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(Yd3 _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(Yd3 _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(Yd3 _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ypv _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(Yc5 _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcX s(YcX(set_var(strlit "r")x1 s)(YcX(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcX(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb18 by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(narrow_choice mid z level M Lm Om Choose)as Step.
change(evaluate(YUl,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Ypv _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns)Price]].
+destruct(Yb1n z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yp6 z "level"=Yp6 s "level").
{ apply remaining_frame;[rewrite(Ybg(strlit "klen")Yqt eq_refl mid z None Choose I)|rewrite(Ybg(strlit "level")Yqt eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply YlD0;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YlCz _ _ _ _ Reset0);fold mid;rewrite(YlCz _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaO;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply YlD4;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybg(strlit "next_level")Y02 eq_refl z w None Parent I),(Ybg(strlit "next_slot")Y02 eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Ypv _ _ _ _ Rotate)as(a&A&Ra);destruct(Ypv _ _ _ _ Ra)as(b&B&C).
destruct(Yc5 _ _ _ _ A)as(va&Va& ->);destruct(Yc5 _ _ _ _ B)as(vb&Vb& ->);destruct(Yc5 _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybg(strlit "result")Y6w eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybg(strlit "slot")Yqt eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybg(strlit "result")Yqt eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y02 in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ynk _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybg(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdZT.
Module QdZU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QaP Qao Qay.
Import finite_map.
Import QN QT QJ Qao QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QbM QaP Qay Qao.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdKD.
  Section Unroll.
Context {F:Type} (g:exp 64) (b:prog 64) (Inv:state 64 F->Prop) (last cheap:N).
Variable reserve:state 64 F->N.
Let loop:=While g b.
Let guard:=YA loop.
Hypothesis step:forall s res u,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Ykh res=true ->Inv u \/Yam g u=false.
Hypothesis price_last:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YA b(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Ykh res=true ->Inv u ->source_work YA b(dec_clock s)=Some k ->k+reserve u<=cheap+reserve s.
Theorem YlD5:forall s r t k,Inv s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YA loop s=Some k ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s.
Proof.
intro s;remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->r t k V E NT W.
assert(Stop:k<=guard+(guard+last) ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s).
{ intro B;exists 0%nat,(fun _=>s);split;[reflexivity|split;[split;[intros i _;auto|intros i Bad;lia]|change(N.of_nat 0)with 0;rewrite N.mul_0_l,N.add_0_r;lia]]. }
pose proof E as Whole;pose proof W as Total.
rewrite YaO in W;cbn[loop work_layer]in W;unfold Yam in W.
unfold loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[apply Stop;injection W as<-;unfold guard,loop;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[apply Stop;injection W as<-;unfold guard,loop;lia|].
destruct(clock s=?0)eqn:Z;[apply Stop;injection W as<-;unfold guard,loop;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA b(dec_clock s))as[j J].
pose proof(price_last s res u j V ltac:(lia)B nt J)as Cap.
rewrite<-YaO,J in W.
destruct(Ykh res)eqn:R;[|apply Stop;injection W as<-;unfold guard,loop;lia].
assert(tail:evaluate(loop,u)=(r,t))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(Yaz YA loop u)as[a A];unfold loop in A;rewrite A in W;injection W as<-.
destruct(step s res u V ltac:(lia)B R)as[U|Off].
- pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less.
destruct(IH(clock u)ltac:(lia)u eq_refl r t a U tail NT A)as(m&f&Zero& (All&Next) &Cost).
pose proof(price_next s res u j V ltac:(lia)B R U J)as Small.
exists(S m),(fun i=>match i with O=>s|S i=>f i end);split;[reflexivity|split;[split|]].
+intros[|i]Hi;[auto|apply All;lia].
+intros[|i]Hi;[split;[lia|exists res;rewrite Zero;auto]|apply Next;lia].
+rewrite Nat2N.inj_succ;unfold guard,loop in*;nia.
- rewrite YaO in A;cbn[work_layer]in A;rewrite Off in A;injection A as<-.
apply Stop;unfold guard,loop;lia.
Qed.
End Unroll.
End QdZU.
Module QdZV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QaP Qay.
Import finite_map.
Import QN QT QJ QaFn QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QdKB QdKD.
Import SourceSemantics.
Import Qfj QaFn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdKE.
Definition triple_limit:= (node_cells+6)/3+1.
Definition cells_plus:=List.map Yka9(List.seq 0(N.to_nat(node_cells+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
assert(In:forall j,j<node_cells+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold Yka9;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YDy w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (node_cells+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold Yka9;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybv1 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End QdZV.
Module QdZW.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Lemma YlD6 {A}(l r:list A):NoDup l ->NoDup r -> (forall x,In x l ->~In x r) ->NoDup(l++r).
Proof.
intros D E;induction D as[|a l F D IH];intro Apart;[exact E|].
constructor.
- rewrite in_app_iff;intros[Bad|Bad];[contradiction|exact(Apart a(or_introl eq_refl)Bad)].
- apply IH;intros x H;apply Apart;right;exact H.
Qed.
Lemma two_cells {A} (cells:list A) (x:nat->A) (child:A->A)a c:length cells<2*(c+1) -> (forall i,i<=c ->In(x(a+i))cells/\ In(child(x(a+i)))cells) -> (forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) -> (forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YlD6;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(I:incl(nodes++map child nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(Live i Hi)). }
pose proof(NoDup_incl_length E I)as L;unfold nodes in L;rewrite length_app,!length_map,length_seq in L;lia.
Qed.
End QdZW.
Module QdZX.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdZW.
Lemma three_cells {A} (cells:list A) (x:nat->A) (mid child:A->A)a c:length cells<3*(c+1) -> (forall i,i<=c ->In(x(a+i))cells/\ In(mid(x(a+i)))cells/\ In(child(x(a+i)))cells) -> (forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) -> (forall i j,i<=c ->j<=c ->x(a+i)<>mid(x(a+j))) -> (forall y z,mid y=mid z ->y=z) -> (forall y,mid(mid y)=child y) -> (forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Gap Mono Twice Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YlD6;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(T:NoDup((nodes++map child nodes)++map mid nodes)).
{ apply YlD6;[exact E|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Mono u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ B)as(j&Hj& ->).
apply in_app_iff in G as[G|G].
- destruct(R _ G)as(i&Hi&Eq);exact(Gap i j Hi Hj(eq_sym Eq)).
- apply in_map_iff in G as(z&Eq&G);destruct(R _ G)as(i&Hi& ->).
rewrite<-Twice in Eq;apply Mono in Eq;exact(Gap j i Hj Hi(eq_sym Eq)). }
assert(I:incl((nodes++map child nodes)++map mid nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H];[apply in_app_iff in H as[H|H]|].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(proj2(Live i Hi))).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj1(proj2(Live i Hi))). }
pose proof(NoDup_incl_length T I)as L;unfold nodes in L;rewrite !length_app,!length_map,length_seq in L;lia.
Qed.
End QdZX.
Module QdZY.
Import Arith Lia List Stdlib.Logic.Classical.
Import QdZW.
Section Pack.
Context {A:Type} (step:A->A) (cells:list A) (xs:list A).
Hypothesis mono:forall x y,step x=step y ->x=y.
Fixpoint lanes(n:nat):list A:=match n with|0=>nil|S m=>xs++map step(lanes m)end.
Lemma YlD7 n z:In z(lanes n) ->exists j x,j<n/\ In x xs/\ z=Nat.iter j step x.
Proof.
revert z;induction n as[|n IH];intros z H;[contradiction|].
cbn[lanes]in H;apply in_app_iff in H as[H|H].
- exists 0,z;split;[lia|auto].
- apply in_map_iff in H as(w& <- &H);destruct(IH w H)as(j&x&J&X& ->).
exists(S j),x;split;[lia|split;[exact X|reflexivity]].
Qed.
Lemma YlD8 n:length(lanes n)=n*length xs.
Proof. induction n;[reflexivity|cbn[lanes];rewrite length_app,length_map,IHn;reflexivity]. Qed.
Lemma YlD9 n:NoDup xs -> (forall x y,In x xs ->In y xs ->forall j,j<n ->x<>step(Nat.iter j step y)) ->NoDup(lanes n).
Proof.
intros D;induction n as[|n IH];intro Apart;[constructor|].
cbn[lanes];apply YlD6;[exact D| |].
- apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply IH;intros x y X Y j J;exact(Apart x y X Y j ltac:(lia)).
- intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(YlD7 n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
Qed.
Lemma YlDA n:NoDup xs -> (forall x y,In x xs ->In y xs ->forall j,S j<n ->x<>step(Nat.iter j step y)) -> (forall y,In y xs ->forall j,j<n ->In(Nat.iter j step y)cells) ->n*length xs<=length cells.
Proof.
intros D Apart Live;rewrite<-YlD8;destruct n as[|n];[cbn;lia|].
apply NoDup_incl_length.
- cbn[lanes];apply YlD6;[exact D| |].
+apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply YlD9;[exact D|intros x y X Y j J;apply Apart;auto;lia].
+intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(YlD7 n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
- intros z H;destruct(YlD7 _ _ H)as(j&x&J&X& ->);exact(Live x X j J).
Qed.
End Pack.
Lemma YlDB {W:Type} (x:nat->W)c: (exists i j,i<j<=c/\x i=x j) ->exists i j,i<j<=c/\x i=x j/\forall u v,u<v<j ->x u<>x v.
Proof.
induction c as[|c IH];intros(i&j&L&E);[lia|].
destruct(classic(exists u v,u<v<=c/\x u=x v))as[H|H].
- destruct(IH H)as(u&v&B&Eq&D);exists u,v;split;[lia|auto].
- exists i,j;split;[exact L|split;[exact E|]];intros u v B Eq;apply H;exists u,v;split;[lia|exact Eq].
Qed.
End QdZY.
Module QdZZ.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdZX QdZY.
Section Walk.
Context {W V:Type} (zero:V) (word:W->V) (mid child:W->W) (cell:W->W->Prop).
Variables(x sl:nat->W) (mem:nat->W->V) (nodes:list W).
Variables(a n cmax:nat) (tag:V).
Variable step:W->W.
Variable qmax:nat.
Hypothesis word_inj:forall u v,word u=word v ->u=v.
  Hypothesis in_nodes:forall i,i<=cmax ->In(x(a+i))nodes/\ In(mid(x(a+i)))nodes/\ In(child(x(a+i)))nodes.
Hypothesis small:length nodes<3*cmax.
Hypothesis mono:forall y z,mid y=mid z ->y=z.
Hypothesis twice:forall y,mid(mid y)=child y.
Hypothesis cache:forall y,cell y(mid y).
Hypothesis child_inj:forall y z,child y=child z ->y=z.
Hypothesis tags:forall i,i<n ->mem(a+i)(x(a+i))=tag.
Hypothesis nz:tag<>zero.
Hypothesis other:forall i,i<=n ->word(x(a+i))<>tag.
Hypothesis nonzero:forall i,i<=n ->word(x(a+i))<>zero.
Hypothesis next_cell:forall i,i<n ->sl(a+S i)=child(x(a+i)).
Hypothesis next_node:forall i,i<n ->mem(a+S i)(sl(a+S i))=word(x(a+S i)).
Hypothesis cleared:forall i c,i<n ->cell(x(a+i))c ->c<>sl(a+i) ->mem(a+S i)c=zero.
Hypothesis kept:forall i c,i<n ->~(cell(x(a+i))c/\c<>sl(a+i)) ->mem(a+S i)c=mem(a+i)c.
Lemma falls i d c:i+d<=n ->mem(a+(i+d))c=mem(a+i)c \/mem(a+(i+d))c=zero.
Proof.
induction d as[|d IH];intro Le;[left;now rewrite Nat.add_0_r|].
replace(i+S d)with(S(i+d))by lia.
destruct(classic(cell(x(a+(i+d)))c/\c<>sl(a+(i+d))))as[[C D]|Out].
- right;exact(cleared(i+d)c ltac:(lia)C D).
- rewrite(kept(i+d)c ltac:(lia)Out);exact(IH ltac:(lia)).
Qed.
Lemma second_lap i p t:x(a+i)=x(a+(i+p)) ->i+p+t<=n ->x(a+(i+t))=x(a+(i+p+t)).
Proof.
intros Same;induction t as[|t IH];intro Le;[now rewrite !Nat.add_0_r|].
specialize(IH ltac:(lia)).
replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
pose proof(next_node(i+t)ltac:(lia))as First;pose proof(next_node(i+p+t)ltac:(lia))as Second.
rewrite(next_cell(i+t)ltac:(lia))in First;rewrite(next_cell(i+p+t)ltac:(lia)),<-IH in Second.
destruct(falls(S(i+t))p(child(x(a+(i+t))))ltac:(lia))as[Keep|Zero];replace(S(i+t)+p)with(S(i+p+t))in*by lia.
- apply word_inj;congruence.
- exfalso;apply(nonzero(S(i+p+t))ltac:(lia));congruence.
Qed.
Hypothesis inj_step:forall y z,step y=step z ->y=z.
Hypothesis listed:forall i,i<=cmax ->forall j,j<4 ->In(Nat.iter j step(x(a+i)))nodes.
Hypothesis writes:forall y j,S j<4 ->cell y(step(Nat.iter j step y)).
Hypothesis fewer:length nodes<4*qmax.
Theorem YlDC:cmax+qmax+2<=n ->exists i p,0<p/\i+p<=n/\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
Proof.
intro Long.
assert(Apart:forall i j,i<=cmax ->j<=cmax ->x(a+i)<>child(x(a+j))).
{ intros i j I J Eq;pose proof(tags i ltac:(lia))as T;rewrite Eq in T.
pose proof(next_node j ltac:(lia))as Ptr;rewrite next_cell in Ptr by lia.
pose proof(other(S j)ltac:(lia))as Diff;pose proof(nonzero(S j)ltac:(lia))as Live.
destruct(falls 0 i(child(x(a+j)))ltac:(lia))as[A|A];destruct(falls 0(S j) (child(x(a+j)))ltac:(lia))as[B|B];cbn in A,B;congruence. }
  assert(Repeat:exists i j,i<j<=cmax/\ x(a+i)=x(a+j)).
{ apply NNPP;intro No.
assert(Gap:forall i j,S i<=cmax ->S j<=cmax ->x(a+S i)<>mid(x(a+S j))).
{ intros i j I J Eq.
destruct(Nat.lt_ge_cases(S j) (S i))as[L|L].
- assert(Away:x(a+S i)<>sl(a+S j)).
{ rewrite next_cell by lia;exact(Apart(S i)j I ltac:(lia)). }
assert(C:cell(x(a+S j))(x(a+S i)))by(rewrite Eq;apply cache).
pose proof(cleared(S j)_ ltac:(lia)C Away)as Z.
pose proof(tags(S i)ltac:(lia))as T.
destruct(falls(S(S j)) (S i-S(S j)) (x(a+S i))ltac:(lia))as[H|H];replace(S(S j)+(S i-S(S j)))with(S i)in H by lia;congruence.
- assert(C:cell(x(a+S i))(child(x(a+S j))))by(rewrite Eq,<-twice;apply cache).
assert(Away:child(x(a+S j))<>sl(a+S i)).
{ rewrite next_cell by lia;intro E;apply child_inj in E;apply No;exists i,(S j);split;[lia|symmetry;exact E]. }
pose proof(cleared(S i)_ ltac:(lia)C Away)as Z.
pose proof(next_node(S j)ltac:(lia))as T;rewrite next_cell in T by lia.
pose proof(nonzero(S(S j))ltac:(lia))as Nz.
destruct(falls(S(S i)) (j-i) (child(x(a+S j)))ltac:(lia))as[H|H];replace(S(S i)+(j-i))with(S(S j))in H by lia;congruence. }
destruct(three_cells nodes(fun i=>x(a+S i))mid child 0(cmax-1)ltac:(lia)ltac:(intros i Hi;cbn[Nat.add];apply in_nodes;lia)ltac:(intros i j I J;cbn[Nat.add];apply Apart;lia)ltac:(intros i j I J;cbn[Nat.add];apply Gap;lia)mono twice child_inj)as(i&j&L&E).
apply No;exists(S i),(S j);split;[lia|exact E]. }
destruct(YlDB(fun i=>x(a+i))cmax Repeat)as(i&j&Ord&Same&Dist).
set(p:=j-i);replace j with(i+p)in*by lia.
assert(P:0<p)by lia.
assert(Short:p<=qmax).
{ destruct(Nat.le_gt_cases p qmax)as[H|H];[exact H|exfalso].
set(ys:=map(fun u=>x(a+(i+S u)))(seq 0 qmax)).
assert(Which:forall y,In y ys ->exists u,u<qmax/\ y=x(a+(i+S u))).
{ intros y Y;apply in_map_iff in Y as(u& <- &U);apply in_seq in U;exists u;split;[lia|reflexivity]. }
assert(B:4*length ys<=length nodes).
{ apply(YlDA step nodes ys inj_step).
- apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros u v U Vv Eq;apply in_seq in U,Vv.
destruct(Nat.lt_trichotomy u v)as[Huv|[Huv|Huv]];[|exact Huv|];exfalso.
+exact(Dist(i+S u) (i+S v)ltac:(lia)Eq).
+exact(Dist(i+S v) (i+S u)ltac:(lia) (eq_sym Eq)).
- intros y z Y Z d D Eq.
destruct(Which y Y)as(u&U& ->);destruct(Which z Z)as(v&Vv& ->).
assert(Away:x(a+(i+S u))<>sl(a+(i+S v))).
{ replace(i+S v)with(S(i+v))by lia;rewrite next_cell by lia;apply Apart;lia. }
pose proof(cleared(i+S v)_ ltac:(lia) (eq_ind_r(cell(x(a+(i+S v)))) (writes _ d D)Eq)Away)as Gone.
pose proof(second_lap i p(S u)Same ltac:(lia))as Again.
pose proof(tags(i+p+S u)ltac:(lia))as Tag;rewrite<-Again in Tag.
destruct(falls(S(i+S v))(i+p+S u-S(i+S v))(x(a+(i+S u)))ltac:(lia))as[F|F];replace(S(i+S v)+(i+p+S u-S(i+S v)))with(i+p+S u)in F by lia;congruence.
- intros y Y d D;destruct(Which y Y)as(u&U& ->);apply listed;lia. }
unfold ys in B;rewrite length_map,length_seq in B;lia. }
  assert(Cells:forall t,i+p+S t<=n ->sl(a+(i+S t))=sl(a+(i+p+S t))).
{ intros t Le;replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
rewrite !next_cell by lia;f_equal;exact(second_lap i p t Same ltac:(lia)). }
  assert(Quiet:forall t c,t<=p ->mem(a+(i+p+1+t))c=mem(a+(i+p+1))c).
{ induction t as[|t IH];intros c Le;[now rewrite Nat.add_0_r|].
rewrite<-(IH c ltac:(lia));replace(i+p+1+S t)with(S(i+p+1+t))by lia.
destruct(classic(cell(x(a+(i+p+1+t)))c/\c<>sl(a+(i+p+1+t))))as[[C D]|Out];[|exact(kept(i+p+1+t)c ltac:(lia)Out)].
rewrite(cleared(i+p+1+t)c ltac:(lia)C D).
pose proof(second_lap i p(S t)Same ltac:(lia))as Node;pose proof(Cells t ltac:(lia))as Cell.
replace(i+p+1+t)with(i+p+S t)in*by lia.
rewrite<-Node in C;rewrite<-Cell in D.
pose proof(cleared(i+S t)c ltac:(lia)C D)as Z.
destruct(falls(S(i+S t))(p-1)c ltac:(lia))as[K|K];replace(S(i+S t)+(p-1))with(i+p+S t)in K by lia;congruence. }
exists(i+p+1),p.
assert(Later:x(a+(i+p+1))=x(a+(i+p+1+p))).
{ pose proof(second_lap i p 1 Same ltac:(lia))as One.
pose proof(second_lap i p(1+p)Same ltac:(lia))as Two.
replace(i+(1+p))with(i+p+1)in Two by lia;replace(i+p+(1+p))with(i+p+1+p)in Two by lia;exact Two. }
split;[exact P|split;[lia|split;[exact Later|split;[|split;[|lia]]]]].
- pose proof(Cells p ltac:(lia))as K;replace(i+S p)with(i+p+1)in K by lia;replace(i+p+S p)with(i+p+1+p)in K by lia;exact K.
- intro c;symmetry;exact(Quiet p c(Nat.le_refl p)).
Qed.
End Walk.
End QdZZ.
Module QdZa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaN QaC QJ Qf6 QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E QgX QaP Qa6J Qa6K QQ Qay.
Import finite_map.
Import QN QT Qa6J QU QQ QJ Qf6 Qa6E QaN QgX QaC QoM QI2 QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM QdKC.
Local Opaque source_work.
Import QdZQ QdZR.
Theorem YlDD {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yqt,s)=(None,t) ->Y3U t \/(empty_step s t/\ bill s Yqt<=208/\ forall a,Ya s(strlit "node")a ->memory s a=panSem.Word(n2w 2)).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybg(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
destruct(YcCx s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrw _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ynk _ _ _ _ Guard)in E;destruct(Yd3 _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Ypv _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIy _ _ entry u Code Check)as ->;destruct(Ypv _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybiu entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y3U fin \/(empty_step z fin/\ bill z actions<=134/\ memory s node=panSem.Word(n2w 2))).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(narrow_extension z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
split.
2:{ pose proof(QDq.YeTf s _ _ _ _ N Read)as V.
change(val=Val(memory s(node+(n2w 0+n2w 0))%w))in V.
assert(E0:(node+(n2w 0+n2w 0))%w=node)by(rewrite<-(n2w_w2n node),!word_add_n2w,N.add_0_r;reflexivity).
rewrite E0 in V.
destruct(memory s node)as[tag]eqn:Kind;subst val.
- assert(Key:Ya z(strlit "k")tag).
{ unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Qyx.eq_guard z _ _ _ _ Key G2)as Eq.
destruct(bool_decide _)eqn:B in Eq;[apply bool_decide_spec in B;subst tag;reflexivity|subst w2;vm_compute in B2;discriminate].
}
unfold actions;rewrite(YlD1 _ _ _ _ _ G1),B1,(YlD1 _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1i z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns) [Price Kind]]].
+left;exact(Yb1e(strlit "k")s fin eq_refl P).
+right;split.
2:{ split;[|intros a Ha;change(Ya s(strlit "node")node)in N;unfold Ya in Ha,N;rewrite N in Ha;injection Ha as<-;exact Kind]. let p:=eval hnf in Yqt in change(bill s p<=208).
rewrite(YlD1 _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YlCz _ _ _ _ Check),(YlCz _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YlD4;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YlD4;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcJ;[discriminate|assumption])]].
Qed.
End QdZa.
Module QdZb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QaC QJ Qf6 QYC QU QoM QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6E Qa6F QgX QaP Qbg Qa6J QQ Qa6L Qay.
Import finite_map.
Import QN QT Qns Qa6J QU QQ QJ Qf6 Qa6F Qa6E QaN QgX QaFj QYC QaC QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM.
Local Opaque source_work.
Import QdZQ QdZa.
Theorem YlDE {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydi,s)=(None,t) ->~inactive(strlit "go")t -> (Yp6 t "level"<Yp6 s "level" \/ (bill s Ydi<=268/\ exists node,Ya s(strlit "node")node/\memory s node=panSem.Word(n2w 2) /\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(Yd3 _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(Yd3 _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(Yd3 _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(Yd3 _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ypv _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(Yc5 _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcX s(YcX(set_var(strlit "r")x1 s)(YcX(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcX(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb18 by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(YlDD mid z level M Lm Om Choose)as Step.
change(evaluate(YUl,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Ypv _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns) [Price Kind]]].
+destruct(Yb1n z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yp6 z "level"=Yp6 s "level").
{ apply remaining_frame;[rewrite(Ybg(strlit "klen")Yqt eq_refl mid z None Choose I)|rewrite(Ybg(strlit "level")Yqt eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply YlD0;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlD0;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YlCz _ _ _ _ Reset0);fold mid;rewrite(YlCz _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaO;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply YlD4;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
split;[exact(Kind node Nm)|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybg(strlit "next_level")Y02 eq_refl z w None Parent I),(Ybg(strlit "next_slot")Y02 eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Ypv _ _ _ _ Rotate)as(a&A&Ra);destruct(Ypv _ _ _ _ Ra)as(b&B&C).
destruct(Yc5 _ _ _ _ A)as(va&Va& ->);destruct(Yc5 _ _ _ _ B)as(vb&Vb& ->);destruct(Yc5 _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybg(strlit "result")Y6w eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybg(strlit "slot")Yqt eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybg(strlit "result")Yqt eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y02 in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ynk _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybg(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdZb.
Module QdZc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QJ QU QoM Qjb QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import QaP Qa6J Qay.
Import finite_map.
Import QN QT Qns Qjb Qa6J QU QJ QaN QoM QaFn QZH QaFp QaFs QaFv Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKH QaG0 QaKI QdKB QdKD.
Import SourceSemantics.
Import QaFn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdKE QdZZ QdZV QdZb.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdKE.walking entry extra).
Theorem triple_rounds f m r t:rounds Yd1 Ydi walking f m r t ->r<>Some TimeOut ->Yp6(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->YZo entry(f i) /\evaluate(Ydi,dec_clock(f i))=(None,f(S i)) /\YZo entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkaI _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yp6(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yp6(f(S i))"level"<Yp6(f i)"level" \/ (Yp6(f(S i))"level"=Yp6(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybg(strlit "klen")Ydi eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(Yka2 level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yp6(f(Datatypes.S(b+i)))"level"=Yp6(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcDA(f i)"node");set(sl:=fun i=>YcDA(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YL4 _ _ _ N);exact D. }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YL4 _ _ _ N),(YL4 _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(Ybv7(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YL4 _ _ _ N),(YL4 _ _ _ S);exact(Data c). }
destruct(YlDC(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybv1 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed,Dom;lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YlDE(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yp6(f(Datatypes.S(b+i)))"level"<Yp6(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YL4 _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkaD _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkaD _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkaD _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YL4 _ _ _ N')in*;rewrite(YL4 _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkaD _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;apply Dom;lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ Ybvc(f(b+(i+q))%nat)=Ybvc(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YL4 _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkaD _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Yka8 Yd1 Ydi walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcDL entry _ _ R1 R2).
*apply YkaH;intros k K;cbn[YcDJ List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YL4 _ _ _ U),(YL4 _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YL4 _ _ _ U),(YL4 _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybw6;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End QdZc.
Module QdZd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QJ QU QoM Qjb QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import QaP Qa6J Qao Qay.
Import finite_map.
Import QN QT Qns Qjb Qa6J Qa6O QU QJ Qao QaN QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKI QdKB QdKD.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdKE QdZQ QdZT QdZU QdZV QdZc.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Yd1 Ydi.
Local Abbreviation walking:=(QdKE.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(None,u) ->YZo entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YA Ydi(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(None,u) ->walking u ->source_work YA Ydi(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yp6 s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YA loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlD5 Yd1 Ydi walking last 268(fun z=>Yp6 z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkaI _ _ _ Run Rep);subst res.
destruct(YkaJ entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkaI _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(narrow_row(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yp6 u "level"<Yp6 a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yp6 u "level"=Yp6 a "level").
{ apply remaining_frame;[exact(Ybg(strlit "klen")Ydi eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top f m r t Rounds NT Top)as M.
change(YA(While Yd1 Ydi))with 4 in Cost;nia.
Qed.
End Count.
End QdZd.
Module QdZe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QoO QaM QJ QcQ QU QoM Qjb QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QgX QaP QQ Qao Qay.
Import finite_map.
Import QN QT Qns Qjb QoO Qa6O QcQ QU QbT QMo QQ QJ Qao QgX QoM QZH QaFp QaFs QaFt Qab Qay QaP.
Import FunctionalExtensionality.
Import QaG0 QaKE QaKI Qa7n QG Qbn QdKE QdJ3 QdJ1 QaR7 Qir QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydi.
  Import QdZd QdZV.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):YZo s u ->exists w,eval u Yd1=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yd1 Yvt eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While Yd1 Ydi)s ->mapped s ->YZo s s ->QbT.Ybq s(While Yd1 Ydi)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While Yd1 Ydi)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydi(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yd1 Ydi u w G Nz ltac:(lia))). }
refine(QdZd.priced_descent s extra 64 last_row next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yd1 Ydi a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(Ycaf start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOd start s(proj1 M0)At)as(len&L&Small).
unfold YMh at 1 in Rest;unfold YvP in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->QbT.Ybq(set_var key v s)q n) ->QbT.Ybq s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPX;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yd1 Ydi)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QbT.Ybq s(While Yd1 Ydi) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YA(While Yd1 Ydi)+(YA(While Yd1 Ydi)+last_row)*1).
{ eapply(Yos YA Yd1 Ydi(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yd1 Ydi s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbwA _ _ Rn)|exact(Bad(YcCz(dec_clock s)u Rn))]. }
change(YA(While Yd1 Ydi))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yd1 Ydi) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:YbZ root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(QbT.Ybq s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YbH5 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yd1 Ydi)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIR(While Yd1 Ydi) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:YbvR Y9A entry).
{ intros key In;cbn[Y9A List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybv6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End QdZe.
Module QdZf.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ QgM QoR QbM Qa6P Qe4 Qcn QhS Qfl QdKH QdKF QdKJ QdKK Qo6 QeC Qaw QcR.
Open Scope N_scope.
Import Qwh QdKd.
Theorem deletion_covered:YjL(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn YkaN)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Ykd7 start M B Descent).
Qed.
Local Transparent over walk_row YbGH.
Import QdZe.
Theorem insert_covered:YjL(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yaa _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",QdYP.fill_price)].
Definition leaf_cost(m:list(mlstring*N))p:=match Ym4(over m)2 p with Some k=>k|None=>0 end.
Definition YlDF:=(strlit "_mpt_delete_node",deletion_literal+33)::trie_layers.
Definition YlDG:N:=Eval vm_compute in leaf_cost YlDF(Yh guestFn_node_rlp).
Definition YlDH:=(strlit "node_rlp",YlDG)::YlDF.
Definition YlDI:N:=Eval vm_compute in leaf_cost YlDH(Yh guestFn_node_hash).
Definition set_price:N:=Eval vm_compute in match Ym4(over([(strlit "node_hash",YlDI);(strlit "node_rlp",YlDG);(strlit "_mpt_delete_node",deletion_literal+33)]++trie_layers))2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Print deletion_literal.
Definition root_price:N:=Eval vm_compute in leaf_cost((strlit "mpt_set",set_price)::(strlit "node_hash",YlDI)::YlDH) (Yh guestFn_mpt_root).
Print root_price.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",root_price);(strlit "mpt_set",set_price);(strlit "node_hash",YlDI);(strlit "node_rlp",YlDG);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:YYE trie_layers.
Proof.
refine(YL3 _ _ _ _ _ _ _ Yb24 insert_covered).
refine(YL3 _ _ _ _ _ _ _ Yb25 deletion_covered).
exact(YL3 _ _ _ _ _ _ Ykah Yb26 QdYP.fill_covered).
Qed.
Theorem trie_env_covered:YYE(trie_tops++trie_layers).
Proof. exact(Ykam _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:YjL YkKb set_price.
Proof. refine(Ya8 _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb27(proj1 tops_named)). Qed.
Theorem sharp_root:YjL YkKc root_price.
Proof. refine(Ya8 _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb28(proj2 tops_named)). Qed.
End QdZf.
Module QdZg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QbT Qao QQ QN QbA QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qbq Qhj Qem Qzm QkT Qlm Qm0 QbT.
Local Opaque root_lookup.
Import Qj2 Qet Qc6 Qcw QbH Qce Qav Qe3 Qfd QJ QeQ Qao Qbq Qg2 QaP Qbt QkT Qad Qax Qf6 Qlm Qm0.
Local Opaque root_lookup.
  Definition depth:N:=2000000.
    Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(YoG(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybq s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=YoG gs<=n.
Lemma fits_other n gs key v:YaD1 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,YoG;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YtF(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybq s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(Yqo(fits(YoG(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YA(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaO in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YA(While g body)+(YA(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(Yaz YA body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(Yaz YA(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg8 p)(excludes_site Ynb Yno p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/YoG(globals s)=1+w2n Yy).
{ unfold YoG;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yie p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold YoG in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6x(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YtF(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6y _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=YoG(globals t)<=YoG(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yqo(fits(YoG(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite Yey in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(Yd8 _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,YoG;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yac p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yac p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n p));lia|].
destruct(N.ltb_spec(w2n Yy)(1+w2n Yy));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YI _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(Ypv _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YI _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(YoG(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:Yhi root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>Yix(YA p)(heap_quote b) |DecCall _ _ f args b=>match bodies f with Some u=>Yix(YA p)(Yn4(Some u)(heap_quote b))|None=>if grows f then Yix(YA p)(Yn4(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>Yix 1(Yn4(heap_quote a)(heap_quote b)) |If _ a b=>Yix(YA p)(YyZ N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YA p)else None|None=>None end else match bodies f with Some u=>Some(YA p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YP2 root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc; [|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
  Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:framed_stride i b=Some 1 ->L<2^63 -> (forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) -> (forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->paid C root start b row ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkLG st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(YasS _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End QdZg.
Module QdZh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qbq Qhj Qem Qzm Qm0.
Local Opaque root_lookup.
Import Qet QJ QeQ Qbq Qg2 QaP Qad Qax Qm0.
Local Opaque root_lookup.
Import alignment.
Import QdZg Qmv.
Definition blocks {F} (s:state 64 F):=(lift(YoG(globals s))+7)/8.
Lemma YlDJ {F} (s t:state 64 F):below_heap s t->blocks t<=blocks s.
Proof. intro L;unfold blocks;apply N.div_le_mono;[lia|];apply N.add_le_mono_r,lift_mono,L. Qed.
Lemma YlDK {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros C L E Pos;pose proof(alloc_room _ _ _ _ _ _ _ C L E)as Lt.
unfold room in Lt.
unfold lookup_code in L;rewrite Yey in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(Yd8 _ _ n v)in E;[|exact C|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
assert(A:=YmB p n);apply aligned_w2n in A;change(w2n(Yac p n)mod 8=0)in A.
assert(B:lift(YoG(globals t))mod 8=0).
{ unfold lift,YoG;rewrite Writes,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yac p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yac p n)));[lia|].
pose proof(N.div_mod(w2n(Yac p n))8 ltac:(lia)).
change(w2n Yy)with 2952790016 in*.
apply N.mod_divide;[lia|exists(369098752-w2n(Yac p n)/8);lia]. }
unfold blocks;set(a:=lift(YoG(globals t)))in*;set(b:=lift(YoG(globals s)))in*.
pose proof(N.div_mod a 8 ltac:(lia));pose proof(N.div_mod(a+7)8 ltac:(lia));pose proof(N.div_mod(b+7)8 ltac:(lia)).
pose proof(N.mod_lt(b+7)8 ltac:(lia));lia.
Qed.
Lemma YlDL {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros Chk M Ev E Pos;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(YlDK _ _ _ _(dec_clock s)z rv(proj1 M)L B Pos)as Drop;change(blocks(dec_clock s))with(blocks s)in Drop.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
refine(N.le_lt_trans _ _ _ _ Drop);apply YlDJ;unfold below_heap;rewrite G;exact Le.
Qed.
End QdZh.
Module QdZi.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ QJ QG QaT Qlc QbY Qcc Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
  Import Quz.
Definition ridge:=While(fst YanJ)YhA.
Definition YlDM(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Theorem YlDN {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start ridge u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yld YlDM start u ridge lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdZi.
Module QdZj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QQ QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qbq Qhj Qem Qzm Qm0.
Local Opaque root_lookup.
Import QJ QeQ Qbq Qg2 QaP Qf6 Qm0.
Local Opaque root_lookup.
Import alignment.
Import QdZg Qmv QdZh.
Lemma YlDO {F} (len:N)(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w len) ->1<=len<=9 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->blocks t<blocks s.
Proof.
intros M K Len E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(YlDL _ _ _ _ s t v(n2w(2*len))_ M _ E _);[vm_compute;reflexivity| |rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;rewrite<-word_mul_n2w;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YI _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:blocks u<blocks u1).
{ refine(YlDL _ _ _ _ u1 u v(n2w 64)_ M1 _ A _);vm_compute;reflexivity. }
exact(N.lt_le_trans _ _ _ Lt(YlDJ s u1 Le)).
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(Ypv _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Lemma YlDP {F}(s:state 64 F)a b e c d(len:N):mapped s ->eval s e=Some(ValWord(n2w len))->1<=len<=9 ->forall body ls rt v z,QJ.entry_call s(strlit "mpt_set")[a;b;e;c;d]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->blocks z<blocks s.
Proof.
intros M Arg Len body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w len)))by reflexivity.
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:blocks u<blocks e2)by(refine(YlDO len e2 u rv Me _ Len B2);reflexivity);change(blocks e2)with(blocks s)in Lt end.
assert(Mu:mapped u)by exact(YI _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;refine(N.le_lt_trans _ _ _ _ Lt);apply YlDJ;unfold below_heap;rewrite G;exact Le.
Qed.
End QdZj.
Module QdZk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qhj Qem Qzm Qm0.
Local Opaque root_lookup.
Import QJ QeQ Qao Qg2 QaP Qm0.
Local Opaque root_lookup.
Import alignment.
Import Qmv.
Import Qds Qrl.
Lemma YlDQ {F}(s t:state 64 F)vs pc ls sh v:mapped s->lookup_code Yi(strlit "rlp_encode_word")vs=Some(pc,(ls,sh))->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t)->exists n:N,v=ValWord(n2w n) /\ 1<=n<=9.
Proof.
intros M L E;unfold lookup_code in L;destruct(FLOOKUP Yi _)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
set(x:=set_locals _(dec_clock s))in E.
assert(W:YND x {|wm:=memory x;wg:=fun a=>FLOOKUP(globals x)a|})by(split;auto).
destruct(Yaz YA b x)as[k K].
assert(A:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
destruct(Yhx4 F ps b ret D x _ vs(fun _=>True) (fun u _ _=>YFX 1 9 u)M W eq_refl A(conj(fun _ _=>I)(fun _ _ _ _ P=>proj2 P))_ _ _ E ltac:(discriminate)K)as[w[_ V]].
destruct v as[[a]| |];try contradiction;exists(w2n a);rewrite n2w_w2n;split;[reflexivity|exact V].
Qed.
End QdZk.
Module QdZl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Quz Qsx QoT Qhj Qem Qzm Qm0.
Local Opaque root_lookup.
Import Qet QJ QeQ Qg2 QaP Qm0.
Local Opaque root_lookup.
Import alignment.
Import QdZg Qmv QdZh QdZj QdZk Quz QaC QaZ.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->exists b ls rt v z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as<-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.
Lemma YlDR {F}(s t:state 64 F):mapped s->evaluate(YhA,s)=(None,t)->blocks t<blocks s.
Proof.
intros M E;destruct(Yhn _ _ _ _ _ s t E)as(vs&p&ls&sh&val&z&u&Args&Look&Run&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(v&Call&Last).
rewrite(proj1 M)in Look.
destruct(YlDQ s z vs p ls sh val M Look Run)as[n[->Len]].
assert(B:blocks z<=blocks s).
{ apply YlDJ;unfold below_heap.
unfold lookup_code in Look.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yh guestFn_rlp_encode_word,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look as<- <- <-|discriminate Look].
match type of Run with evaluate(_,?st)=_=>refine(body_fits(YoG(globals s))_ st z _ _ _ _ M(N.le_refl _)Run)end;vm_compute;reflexivity. }
set(mid:=set_var(strlit "klen") (ValWord(n2w n)) (set_locals(locals s)z))in*.
assert(Map:mapped mid)by exact(YI _ _ _ _ Run M).
destruct(call_none _ _ mid v Call)as(pc&ls1&rt&rv&out&Enter&Back&->).
assert(K:eval mid(Var Local(strlit "klen"))=Some(ValWord(n2w n))).
{ unfold mid;cbn[eval set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "klen"=strlit "klen"));congruence. }
pose proof(YlDP mid _ _ _ _ _ n Map K Len _ _ _ _ _ Enter Back)as Drop.
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
repeat match type of Last with context[match ?x with _=>_ end]=>destruct x eqn:?|context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate Last;injection Last as<-.
exact(N.lt_le_trans _ _ _ Drop B).
Qed.
End QdZl.
Module QdZm.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ Qad QJ QaT Qlc QbY Qar QaF1 QiF Qbn Qao Qab Qlv.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Quz QdZg QdZh QdZi QdZl Qet Qbn QJ Qad.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->blocks s<=31457280)->YbZ root start YhA b ->let g:=fst YanJ in let c:=YA(While g YhA)in YbZ root start(While g YhA) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yos YA g YhA(fun st k=>mapped st/\ reached root start(While g YhA)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YhA(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YD6 YhA eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlDR(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma YlDS {F}(s:state 64 F):YZ s ->blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,YoG;rewrite Ph;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n h)(w2n Yy))High).
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n Yy)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End QdZm.
Module QdZn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 Qao QN QbA QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD QdZm QdZi QdZh.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YA(While g body)+row)*31457281).
Definition ridge_work(update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y4s update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yix Yn4 YyZ option_map].
f_equal;repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end;unfold ridge_work;lia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b: (forall s,reached root start ridge s->blocks s<=31457280)->YbZ root start YhA b ->reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque YhA Y4s ridge_extra YanM guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->blocks s<=31457280)->YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->YbZ root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YcAT _ _ _ _ U R)as Env.
apply(YUL root start(ridge_extra(340+update))(Y4s update digest)Env); [apply ridge_loop;[exact Lim|];exact(YMu root start _ _ Env YhA _(YSG _) (YcAW update digest))|exact(ridge_reflects update digest)].
Qed.
End QdZn.
Module QdZo.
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
Import QT QN QU Qvf QQ QOc QKW QaZ QaY QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QQg.
Import QoT.
Definition chunks(x:N):=(heapEnd-x+63)/64.
Lemma YlDT x:x<heapEnd ->chunks(x+64)<chunks x.
Proof.
intros L;unfold chunks;pose proof(N.div_mod(heapEnd-x+63)64 ltac:(lia));pose proof(N.mod_lt(heapEnd-x+63)64 ltac:(lia)).
pose proof(N.div_mod(heapEnd-(x+64)+63)64 ltac:(lia));lia.
Qed.
Definition YlDU {F} (s:state 64 F) :=match eval s YHL with Some(Val(Word w))=>chunks(w2n w) |_=>0 end.
Local Opaque Yi evaluate.
Lemma YlDV {F} (s t:state 64 F) :mapped s ->evaluate(YZt,s)=(None,t) ->YlDU t<YlDU s.
Proof.
intros M E;pose proof E as Run;unfold YZt in E;destruct(Ya5 _ _ _ _ E)as(u&C&S).
destruct(Yy4 _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YHL)as[actual|]eqn:ptr;try discriminate args.
cbn[YHL local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B, (FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(Ya60 s "p" base idx B I)as A.
pose proof(YaCy s u _ YHL _ M A C)as Valid.
pose proof(YqD(strlit "p")YZt 0 eq_refl s base B)as K.
pose proof(YqD(strlit "i")YZt 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold YlDU,YHL;rewrite A,(Ya60 _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YKW in Valid;unfold word_add at 1;rewrite w2n_n2w;change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small; [apply YlDT;lia|change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdZo.
Module QdZp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN QQ Qbn Qds Qg3 QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZo Qwb QdJL QaZ QKW.
  Definition sha_loop_guard:exp 64:=match Y8R with Seq _(Dec _ _ _(Seq(While g _)_))=>g|_=>Const(n2w 0)end.
Lemma sha_shape:Y8R=Seq(match Y8R with Seq a _=>a|_=>panLang.Skip end) (Dec(strlit "i")One(Const(n2w 0)) (Seq(While sha_loop_guard YZt) (match Y8R with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end))).
Proof. reflexivity. Qed.
Definition sha_loop_work:N:=4290000000000.
Lemma YlDW F:@Yb1 F YA YZt 8100.
Proof.
intros s r t k M E G W;refine(N.le_trans _ _ _(YdY _(sharp_sound F)YZt 8078 _ s r t k M E G W)_);vm_compute;first[reflexivity|discriminate].
Qed.
Lemma sha_loop_fine F:@Yb1 F YA(While sha_loop_guard YZt)sha_loop_work.
Proof.
intros s r t k M E Ok W.
set(inv:=fun(st:state 64 F)n=>mapped st/\ n=1+YlDU st).
eapply N.le_trans.
- eapply(Yos YA sha_loop_guard YZt inv 8100);[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st n v ret u[T ->]guard nz pos Run Good;split.
+intros j;exact(YlDW F(dec_clock st)ret u j T Run Good).
+destruct ret as[ex|];[destruct ex|];try lia.
*exfalso;exact(Ya41 YZt eq_refl _ _ Run).
*exists(1+YlDU u);split;[|split;[exact(YI _ _ _ _ Run T)|reflexivity]].
apply N.add_lt_mono_l;exact(YlDV(dec_clock st)u T Run).
- assert(Cap:YlDU s<=chunks 0)by(unfold YlDU;destruct(eval s YHL)as[[[w]| | ]|];try lia;unfold chunks;apply N.Div0.div_le_mono;lia).
apply N.le_trans with(m:=YA(While sha_loop_guard YZt)+(YA(While sha_loop_guard YZt)+8100)*(1+chunks 0));[apply N.add_le_mono_l,N.mul_le_mono_l;lia|vm_compute;discriminate].
Qed.
Definition sha_env(f:mlstring):=if bool_decide(f=strlit "sha256_finish")then Some 417 else YkZy f.
Lemma sha_env_sound F:@Ydq F sha_env.
Proof.
intros f args p sh n D;unfold sha_env;destruct(bool_decide _)eqn:B;[|exact(sharp_sound F f args p sh n D)].
apply bool_decide_spec in B;subst f;intros[= <-];exact(QdJL.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition sha_quote:=normal_quote_using(fun _ _=>Some sha_loop_work)sha_env Y8R.
Definition sha_price:N:=Eval vm_compute in match sha_quote with Some k=>k|None=>0 end.
Print sha_price.
Example sha_quote_checked:sha_quote=Some sha_price.
Proof. vm_compute;reflexivity. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem sha_work F:@Yb1 F YA Y8R sha_price.
Proof.
refine(@YCj F(fun _ _=>Some sha_loop_work)sha_env(sha_env_sound F)Y8R sha_price _ sha_quote_checked).
rewrite sha_shape;cbn[loop_obligations].
split;[vm_compute;repeat split|split;[|vm_compute;repeat split]].
intros extra H;apply some_value in H;subst extra;intros s r t k M E Nt W;pose proof(sha_loop_fine F s r t k M E Nt W);lia.
Qed.
Local Transparent Yi guestAst.
Lemma sha_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Y8R,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition requests_table:specs:=[(strlit "heap_mark",Ye4 2);(strlit "heap_release",Ye4 5);(strlit "alloc",Ye4 84);(strlit "sha256",Ye4 sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQN);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(Yt8 F _ _ _ _ _ sha_decl(sha_work F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y3t _ _ In)as Top;unfold YgD in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YhwJ p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yb1 F YA(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(Ypa F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Ye2(slice_state z y o c m b)) | |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Ye2(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y3t _ _ In)as Top;unfold YgD in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
End QdZp.
Module QdZq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QdJL QbY QJ Qhj Qcn Qfl QdJM Qwh Qzl QdPp QdKK QwD Qe4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw Qcy Qb6 QcR QdZm QdZn QdZi.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn) (Yab _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
intros st At;exact(YlDS _(YlDN _ _ 0 M B Un P(N.le_0_l _)At)). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "compute_requests_hash",QdZp.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match Ym4(over header_layers)2(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:Ym4(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ykai _ _ _ _ payload_checked).
refine(YL3 _ _ _ _ _ _ _ QdJM.requests_decl(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(QdZp.requests_hash_work _). }
refine(YL3 _ _ _ _ _ _ _ requests_known(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykaf _ _ _ _(Ykal _)requests_checked). }
refine(YL3 _ _ _ _ _ _ _ Ykuv(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykuu _). }
exact(YL3 _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End QdZq.
Module QdZr.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR QaSL Qae Qad Qak QaC QaIw QaO QaZ.
Lemma YlDX {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YcdL,s)=(None,t) ->exists top,Yn t top/\ w2n hp+64<=w2n top/\ w2n top<=w2n Yy.
Proof.
intros M H Cap E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcdX en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ya5 _ _ _ _ Body)as(x&A&Rest).
destruct(Ya5 _ _ _ _ Rest)as(y&B' &Adv).
destruct(Ybr _ _ _ _ A)as(_&Gx).
destruct(Ybr _ _ _ _ B')as(_&Gy).
exists(Yac hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn[evaluate_body]in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as<-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdZr.
Module QdZs.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR Qae Qd0 QaIw QdZr QaSC Qbn Qay Qao Qa8 QdPp.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp")then Some QdPp.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match Yda wd_env YcdL with Some n=>n|None=>0 end.
Lemma row_budget F:@Yb1 F YA YcdL row_fee.
Proof.
refine(YdY wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _)eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros[= <-];rewrite Ykuv in D;injection D as _<- _;exact(Ykuu F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(YA YcdH+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F)hp r k:mapped s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->evaluate(YcdH,s)=(r,t) ->r<>Some TimeOut ->source_work YA YcdH s=Some k ->k<=YA YcdH+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun(p:state 64 F)n=>mapped p/\ exists h,Yn p h/\ w2n h<=2952790016/\ n=rank h).
eapply N.le_trans.
- refine(Yos YA(Yc8f "nwd")YcdL inv row_fee _(rank hp)s r t(conj M(ex_intro _ hp(conj H(conj Cap eq_refl))))E Nt k W).
intros p n v out mid(Map&h&Ph&Lim& ->)Guard Nz Cl Body GoodBody;split.
+exact(fun j=>row_budget F(dec_clock p)out mid j Map Body GoodBody).
+pose proof(YfU YcdL eq_refl _ _ _ Body)as Exit.
destruct out as[o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(YlDX(dec_clock p)mid h Map Ph Lim Body)as(top&Pt&More&Cap').
exists(rank top);split.
*change(w2n top<=2952790016)in Cap';unfold rank;lia.
*exact(conj(YI _ _ _ _ Body Map) (ex_intro _ top(conj Pt(conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End QdZs.
Module QdZt.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ QJ QG QaT Qlc QbY Qcc Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaSC.
Definition YlDY(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem YlDZ {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YcdH u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yld YlDY start u YcdH lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdZt.
Module QdZu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QbY QJ Qhj Qfl Qwh QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import QdZq QdZs.
Definition YlDa(_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using YlDa(over header_layers) (Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YlDa(over header_layers) (Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Print payload_price.
End QdZu.
Module QdZv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition word_pair(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=512|_=>False end.
Definition count_state(p:word 64)w0 m(l:env) (w:world) (a:N):Prop:=exists i,i<=m/\w=w0/\ l=[(strlit "p",ValWord p);(strlit "n",ValWord(n2w i))] /\(forall j,i<=j ->j<m ->Ykb w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F(strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQs eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Yi8;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[counted]in Hr;rewrite Vm in Hr.
apply(Ye2(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQx by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply Ytt in H1;cbn[word_cmp]in H1;exact(YkR0 _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YyW in H1;exact(YkR1 _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
End QdZv.
Module QdZw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdQK QdQN QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdTr.
Lemma YlDb w p i c:Ykb(stored w(cell p i)c)p i=c.
Proof. unfold cell,Ykb,YgM,stored;cbn[wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YlDc p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=> (0<w2n n/\w2n n<=w2n m/\w2n m<=512) /\Ykb w v(w2n n-1)=t/\ (forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\ (forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
  Definition shifting(E:env)c top v vn t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=n-1/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\wg w=g/\Ykb w v(n-1)=t/\(i<n-1 ->large(Ykb w vn(n-1))).
Definition shifted(E:env)c top m vn n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=m/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\large(Ykb w vn(n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in*;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in*;lia|reduce;split;intro G].
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- QdMK.down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(Yl3e F t Tp Tl)QdMK.big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMK.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdMK.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdMK.next_word _ _ S2)as(u&v3& -> &S3);destruct(QdMK.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdMK.next_word _ _ S4)as(v&v5& -> &S5);destruct(QdMK.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdMK.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMK.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(QdMK.down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
- lwalk;fin Hx.
{ change([ValWord(Ykb w v(n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w/\exists s,_|- _=>destruct Y as(->&s&Eq&Lf);injection Eq as ->end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(shifting l 100 60000 v vn t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i&Le& -> &Pay&Gu&Tu&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z|- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YkQy in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[exact Gu|split]]]].
- match goal with|- Ykb(stored _ _ ?c)_ _=t=>change(Ykb(stored u1(cell vn i)c)v(n-1)=t)end;rewrite Ykwe by(apply ApartV;lia);exact Tu.
- intros _;match goal with|- large(Ykb(stored _ _ ?c)_ _)=>change(large(Ykb(stored u1(cell vn i)c)vn(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+rewrite YlDb;change(YgM u1(v+n2w(n-1)*n2w 8)%w)with(Ykb u1 v(n-1));rewrite Tu;exact(Yl3c t _ s Tl Lf).
+rewrite Ykwe by(apply YlDc;lia);apply Big;lia. }
apply Ykxj in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(shifted l 100 120000 m vn n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(Ykb(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell vn 0)by apply Yl3d;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite Ykwe by(apply ApartU;lia). rewrite Ykwe by(apply YlDc;lia). exact Big. }
clear Le a Pay Big;intros l u2 a(i&Le& -> &Pay&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(Ykb(stored _ _ ?c)_ _)=>change(large(Ykb(stored u2(cell un i)c)vn(n-1)))end.
rewrite Ykwe by(apply ApartU;lia);exact Big. }
apply Ykxj in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with|-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with|- large(YgM(stored _ ?X ?c)_)=>assert(EX:X=cell un 0)by apply Yl3d;rewrite EX at 1;change(large(Ykb(stored u2(cell un 0)c)vn(n-1)))end.
rewrite Ykwe by(apply ApartU;lia);exact Big. }
rewrite((QdMK.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(QdMK.down_with l(strlit "j") (strlit "i")quick_round(513*quick_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000)by(unfold quick_round in*;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in*;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(Yl3f l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh&rh&g&tc&Tc&Low& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try match goal with|L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- Yl3f _ _ _ _ _=>destruct(Yl3g r vtop tc Bv Tc Low L)as(T1&T2);do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in*;lia]]] | |- Yl3f _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in*;lia]]]end.
  all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "i") (strlit "k")n 100(a+70000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_up i1).
  all:assert(Cost1':c<=a+70000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "i") (strlit "k")n 100(a+140000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite((QdMK.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(up_state l(strlit "j")513 60(513*quick_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(up_state l(strlit "i")n 100(513*quick_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
Qed.
End QdZw.
Module QdZx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qj4 Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZv QdZw.
Definition short(vs:list(panSem.v 64)) (_:world):Prop:=YkQE vs<=4096.
Definition YlDd:=tracked short 51000(fun _ _ _ _=>True).
Lemma YlDe F f b r P:r<=96 ->b<=38 -> @spec_ok F f(guarded fits(fun vs=>scan_steps b r(YkQE vs))P) -> @spec_ok F f YlDd.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S(A&X&Y).
unfold short in A.
assert(C:scan_steps b r(YkQE vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt(YkQE vs)8 ltac:(discriminate)).
refine(N.le_trans _(38+96*(YkQE vs/8+YkQE vs mod 8))_ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S(conj _(conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted); (strlit "memcpy",YlDd);(strlit "memzero",YlDd); (strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True))].
Lemma YlDf F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(YlDe F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQI F)).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
Qed.
End QdZx.
Module QdZy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdQK QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Definition YlDg(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word un);panSem.Val(Word vn)]=> (0<w2n n/\ w2n n<=512/\ w2n m<=512) /\Ykb w v(w2n n-1)=t/\ (forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\ (forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
Definition fast_price:=quick_long+130000.
Theorem YlDh F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlDg vs w t)fast_price(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(fast_table t)40 _ _ _ _ _(YlDf F t Tp Tl)QdJl.YkX8 eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMK.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdMK.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdMK.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdMK.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdMK.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdMK.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdMK.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMK.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
unfold guestFn_bn_mod,fast_table,YlDd;cbn[Yh body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|exact I]].
lwalk;try(settle Hx Hr).
- exact Mx.
- apply Ytt in H1;cbn[word_cmp]in H1;rewrite YpD in H1;apply N.ltb_lt in H1.
change(w2n(w0*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply Ytt in H1;cbn[word_cmp]in H1;rewrite YpD in H1;apply N.ltb_lt in H1.
change(w2n((n-w0)*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n(n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply YyW in H1;cbn[word_cmp]in H1;rewrite YpD in H1;apply N.ltb_ge in H1.
destruct H0 as(-> &j&E&Le&_);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QdZy.
Module QdZz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Definition rooms(a:word 64)H(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word q);panSem.Val(Word r);_;panSem.Val(Word m);_;panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>QbGa.Yl1 a H q(8*w2n m) /\ QbGa.Yl1 a H r(8*w2n n) /\ QbGa.Yl1 a H un(8*w2n m+8) /\ QbGa.Yl1 a H vn(8*w2n n) |_=>False end.
Theorem YlDi F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 -> @spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh((Few&Space)&Hx&Hr)res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx(fun v _ j=>j<=quick_long)M W L Sh(conj Few(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QdMK.big_decl as B;unfold Yky in B;rewrite B in D;injection D as<- <- <-.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMK.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdMK.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdMK.next_word _ _ S2)as(src&v3& -> &S3);destruct(QdMK.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdMK.next_word _ _ S4)as(divisor&v5& -> &S5);destruct(QdMK.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdMK.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMK.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx)&_);destruct Space as(Q&R&U&V).
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbHC.Yfd7 s u a _ H(proj1 M)Hd _ E).
refine(QbHD.Yfd8 a s H(ValWord q) (ValWord r)m n(ValWord un) (ValWord vn) (proj1 M)Hd _ _ _ _ _ _ NM ltac:(lia)_ _ _ _ _).
all:try(rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as<-;assumption.
Qed.
End QdZz.
Module Qda0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ QU Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Definition YlDj a H:=tracked(fun vs w=>short vs w/\ match vs with panSem.Val(Word p)::_=>QbGa.Yl1 a H p(YkQE vs)|_=>False end)51000(fun _ w _ w'=>wm w' a=wm w a).
Lemma YlDk F a H:H<dimword 64 ->@spec_ok F(strlit "memcpy") (YlDj a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlDe F _ 38 96 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkQI F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(QbI.YaxL _ _ _ _ D)as Ch.
pose proof QdJl.copy_decl as B;unfold Yky in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbGa.Yl1 a H dst(w2n len))in Space;unfold QbGa.Yl1 in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbI.Yh0 _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Q6D.YdN5 s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma YlDl F a H:H<dimword 64 ->@spec_ok F(strlit "memzero") (YlDj a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlDe F _ 36 65 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkQJ F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(QbI.YaxL _ _ _ _ D)as Ch.
pose proof QdJl.clear_decl as B;unfold Yky in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbGa.Yl1 a H dst(w2n len))in Space;unfold QbGa.Yl1 in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbI.Yh0 _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(QadA.YdAh s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
End Qda0.
Module Qda1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZv QdZw.
Import QdZy QdZz Qda0.
Definition YlDm t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted); (strlit "memcpy",YlDj a H);(strlit "memzero",YlDj a H); (strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a))].
Lemma YlDn F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->@specs_ok F(YlDm t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(YlDk F a H Hd)|apply specs_cons;[exact(YlDl F a H Hd)|apply specs_cons;[exact(YlDi F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition YlDo a H(vs:list(panSem.v 64)):=match vs with[u;m;v;n;r;q;un;vn]=>rooms a H[q;r;u;m;v;n;un;vn]|_=>False end.
Theorem YlDp F t a cap:0<w2n t ->w2n t<2^32 ->cap<dimword 64 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlDg vs w t/\ YlDo a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F(YlDm t a cap)40 _ _ _ _ _(YlDn F t a cap Tp Tl Hd)QdJl.YkX8 eq_refl).
intros vs w kx kr Sh((Few&Space)&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMK.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdMK.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdMK.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdMK.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdMK.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdMK.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdMK.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMK.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
destruct Space as(Q&R&U&V).
unfold guestFn_bn_mod,YlDm,YlDj;cbn[Yh body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|congruence]].
lwalk;try(settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as(-> &j&E&Le&_);injection E as ->.
all:try(settle_frame Hx Hr).
1-4:apply Ytt in H1;cbn[word_cmp]in H1;rewrite YpD in H1;apply N.ltb_lt in H1;rewrite small_word in H1 by(unfold wrap;lia);assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8)by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8)by(rewrite<-(n2w_w2n(n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in*;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QbGa.Yl1 a cap r(w2n(n2w j*n2w 8:word 64)%w));unfold QbGa.Yl1 in*;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QbGa.Yl1 a cap(r+n2w j*n2w 8)%w(w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QbGa.Yl1 in*;rewrite sum_value;unfold wrap in*;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply YyW in H1;cbn[word_cmp]in H1;rewrite YpD in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QbGa.Yl1 in*;intuition lia.
Qed.
End Qda1.
Module Qda2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdQK QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Local Transparent Yi guestAst.
Lemma YlDq:Yky(strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (Yh guestFn_bn_mul)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mul_inputs x(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256/\w2n nb<=256/\ (forall i,i<w2n na+w2n nb ->cell dst i<>x) |_=>False end.
Definition YlDr x w E n step cap(l:env) (u:world)k:Prop:=up_state E(strlit "i")n step cap l u k/\wm u x=wm w x.
Definition YlDs x w E n step cap(l:env) (u:world)k:Prop:=up_with E(strlit "j") (strlit "carry")n step cap l u k/\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p(i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma YlDt x w p c:p<>x ->wm(stored w p c)x=wm w x.
Proof. unfold stored;cbn[wm];destruct(decide _);congruence. Qed.
Definition YlDu:N:=5300000.
Theorem YlDv F x:@spec_ok F(strlit "bn_mul") (tracked(mul_inputs x)YlDu(fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlDq eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A&B&Away).
rewrite<-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na)in*;set(n:=w2n nb)in*;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[Yh body];unfold YlDu in*.
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(YlDr x w l(m+n)70 40000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k((i&Le& -> &Pay) &Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
+rewrite YlDt;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(YlDr x w l m 20000 5200000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k((i&Le& -> &Pay)&Same);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(YlDs x w l n 70(k+19000)))end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h((j&cr&Lj& -> &P)&S);rename G into Less;iterate X.
*apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlDt;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
*lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlDt;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
+lwalk;spend X;apply R;[unfold after in*;lia|exact Same].
Qed.
End Qda2.
Module Qda3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr Qjl QCE QDr QdQK QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZy Qda1 Qda2.
Definition YlDw:spec:=fun vs w kx kr=>exists a,tracked(mul_inputs a)YlDu(fun _ w _ u=>wm u a=wm w a)vs w kx kr.
Definition YlDx cap:spec:=fun vs w kx kr=>exists t a,0<w2n t/\ w2n t<2^32/\ tracked(fun vs w=>YlDg vs w t/\ YlDo a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)vs w kx kr.
Definition YlDy H:specs:=[(strlit "bn_mul",YlDw);(strlit "bn_mod",YlDx H)].
Lemma YlDz F H:H<dimword 64 ->@specs_ok F(YlDy H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlDv F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh(t&a&Lo&Hi&Spec);exact(YlDp F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of(p:prog 64):list(prog 64):=match p with|While _ _=>[p]|Seq a b|If _ a b=>List.app(loops_of a) (loops_of b) |Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[]end.
Definition bit_loop:=List.hd panLang.Skip(loops_of(Yh guestFn_modexp)).
Section Bits.
Variables(vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition YlE0 i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md(w2n n-1).
Definition args:=[ValWord prod;ValWord(n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition YlE1 bound(l:env) (w:world)k:Prop:=exists i,i<=8192/\l=YlE0 i/\YgM w x=t/\k+186000000*i<=bound.
Lemma YlE2 w j k d tail(kx:N->Prop)kb kn kr:0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->YlDg args w t ->YlDo x cap args ->j<=8192 -> (forall a,a<=k+186000000*j+100 ->kx a) -> (forall u a,YgM u x=t ->a<=k+186000000*j+100 ->kn(YlE0 0)u a) ->goes(List.app(YlDy cap)tail) (Datatypes.S d)bit_loop(YlE0 j)w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes&Top&A&B).
change(YgM w x=t)in Top.
unfold bit_loop;cbn[Yh guestFn_modexp body loops_of List.app List.hd YlDy].
apply(Ye2(YlE1(k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a(i&Li& -> &U&Pay).
unfold YlE0;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite QdKa.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first[progress lwalk|match goal with| |- YlDw _ _ _ _=>exists x| |- YlDx _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]end];try solve[apply X;unfold after,fast_price,quick_long,quick_round,YlDu in*;lia].
all:try exact Rooms.
all:try solve[exact(conj Np(conj Np Dis))].
Ltac reload x U:=unfold YgM;repeat match goal with H:wm ?a x=wm ?b x|- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes(conj _(conj A B)));match goal with|- Ykb ?u _ _=_=>change(YgM u x=t)end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,fast_price,quick_long,quick_round,YlDu in*;lia]]].
- rewrite QdKa.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
End Qda3.
Module Qda4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ QU Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qad QnR.
Local Transparent Yi guestAst.
Lemma reserve_decl:Yky(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition heap_at w p:=wg w(strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition YlE3(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p q,v=ValWord p/\heap_at w p/\heap_at u q/\w2n p+w2n n<=w2n q/\wm u=wm w|_=>False end.
Definition YlE4:=tracked(fun _ w=>exists p,heap_at w p)100 YlE3.
Lemma YlE5 F:@spec_ok F(strlit "alloc")YlE4.
Proof.
intros ps body sh D s w vs kx kr M W L Sh((ptr&Ptr&Bound)&Hx&Hr)r t k E Nt K.
pose proof(YKj F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold Yky in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(Yd8 s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|apply Hr;[exact Le|]].
exists p,(Yac p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent Yi guestAst.
Lemma mark_decl:Yky(strlit "heap_mark") [] (Yh guestFn_heap_mark)One.
Proof. vm_compute;reflexivity. Qed.
Lemma YlE6:Yky(strlit "max") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_max)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mark_result:=tracked(fun _ _=>True)5(fun _ w _ u=>u=w).
Lemma Yl8D F:@spec_ok F(strlit "heap_mark")mark_result.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh(_&X&R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn[Yh body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64)u:Prop:=match vs with[panSem.Val(Word a);panSem.Val(Word b)]=>u=w/\exists z,v=ValWord z/\w2n z=N.max(w2n a)(w2n b) |_=>False end.
Definition YlE7:=tracked(fun _ _=>True)20 maximum.
Lemma max_ok F:@spec_ok F(strlit "max")YlE7.
Proof.
apply(body_ok F[]10 _ _ _ _ _ specs_nil YlE6 eq_refl).
intros vs w kx kr Sh(_&X&R).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn[Yh body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt in H;lia|H:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;lia end.
Qed.
End Qda4.
Module Qda5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN.
Import QdJS QrN Q8A QeC.
Open Scope N_scope.
Import Qa5T Q7h Qhc.
Local Opaque evaluate source_work.
  Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left(take trial_text)planbit(YKI,[]).
Import Qbf QCE.
Local Transparent Yi guestAst.
Lemma Yc1D:arithmetic_read_only(arithmetic_reader 2) (Yh guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlE8:Yky(strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (Yh guestFn_be_top_bit)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlE9:rng:=(18446744073709551615,8191).
Lemma YlEA:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,YlE9)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F(strlit "be_top_bit") [top;(0,1024)] (112651,YlE9).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Yarx F)|constructor]. }
destruct G as(_&Rows);rewrite YlEA in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked(fun vs _=>List.Forall2 ranged[top;(0,1024)]vs)112651(fun _ w v u=>ranged YlE9 v/\u=w).
Lemma YlEB F:@spec_ok F(strlit "be_top_bit")exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh(A&X&R)r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le&Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof YlE8 as T;unfold Yky in T;rewrite T in D;injection D as<- <- <-.
pose proof(YdJ _(@Yb3 F 2)_ Yc1D s u _(proj1 M)E)as P.
unfold Qaj.Yx in P;injection P as U G;unfold YND;rewrite U,G;exact W.
Qed.
End Qda5.
Module Qda6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr Qjl QCE QDr QdQK QdQN QdQb QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw Qda2.
Lemma shr2 a(z:word 64):wordLang.word_sh ast.Lsr a(w2n(n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z)in E;injection E as<-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset(k:word 64):w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite<-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join(a k y:word 64) (b:word 8):w2n a<2^32 ->wordLang.word_sh ast.Lsl(w2w b:word 64) (w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->w2n(word_or a(word_or y(n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply YkQy in S;[subst y|lia].
pose proof(Q8A.YkNt b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl(w2w b:word 64)j)<2^32).
{ intros j J;rewrite YkxM by(unfold radix32;change(2^32)with 4294967296 in*;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate)J)as P.
change(2^24)with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4s;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4s;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition YlEC w d n:=forall j,j<n ->w2n(Ykb w d j)<2^32.
Lemma YlED w d n i y:i<n ->n<=256 ->YlEC w d n ->w2n y<2^32 ->YlEC(stored w(cell d i)y)d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlDb;exact Y|].
rewrite Ykwe by(apply YlDc;lia);apply S;exact J.
Qed.
End Qda6.
Module Qda7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdQK QdQN QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw Qda2.
Import Qda6.
Local Transparent Yi guestAst.
Lemma from_decl:Yky(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in YlEC u d m/\same_away d m w u/\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\ YlEC u d(if first then i else n) /\same_away d n w u/\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlDt by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlEC w d i ->YlEC(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlDb;reflexivity|].
rewrite Ykwe by(apply YlDc;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YyW in G;cbn[word_cmp]in G;rewrite YpD,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlED;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End Qda7.
Module Qda8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZv QdZw.
Import QdZx.
Import QdZy Qda0 Qda1 Qda2.
Import Qda3 Qda4 Qda5 Qda7 QnR.
Local Transparent Yi guestAst.
Lemma YlEE:Yky(strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (Yh guestFn_bn_to_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition encode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma YlEF F:@spec_ok F(strlit "bn_to_be") (tracked encode_args 160000(fun _ _ _ _=>True)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlEE eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_state l(strlit "i")n 120 150000))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlDj a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlE7); (strlit "alloc",YlE4);(strlit "bn_from_be",tracked decode_args 160000 decoded); (strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent); (strlit "memcpy",copy_choice);(strlit "memzero",YlDd); (strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ye4 100)].
Definition mod_specs:=List.app(YlDy 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlDy List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlDz F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlDw eq_refl). }
{ exact(YlDz F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlDx 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl8D.
- apply max_ok.
- apply YlE5.
- apply from_spec.
- apply QdZv.count_spec.
- apply YlEB.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlDk F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
- apply YlEF.
- apply YhxM.
- apply specs_nil.
Qed.
End Qda8.
Module Qda9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdQK QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZy QdZz Qda1 Qda2.
Import Qda3 Qda7 QnR.
Import Qda8.
Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlEG p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables(vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=0<w2n n/\ w2n n<=w2n nmd/\ w2n nmd<=256/\w2n nbd<=256/\ w2n big=N.max(w2n nbd) (2*w2n n) /\ w2n md+8*w2n nmd+8<=w2n bd/\ w2n bd+8*w2n big+8<=w2n base/\ w2n base+8*w2n n<=w2n r/\ w2n r+8*w2n n<=w2n prod/\ w2n prod+16*w2n n<=w2n q/\ w2n q+8*w2n big+8<=w2n un/\ w2n un+8*w2n big+16<=w2n vn/\ w2n vn+8*w2n n<=2952790016.
Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as(N1&N2&N3&N4&N5&D1&D2&D3&D4&D5&D6&D7&D8).
Lemma YlEH:w2n(cell md(w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma YlEI i:i<w2n n+w2n n ->cell prod i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlEG;lia. Qed.
Lemma YlEJ i:i<w2n nbd ->cell bd i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlEG;lia. Qed.
Lemma YlEK:QbGa.Yl1(cell md(w2n n-1))2952790016 r(8*w2n n).
Proof. pose proof YlEH;layout;unfold QbGa.Yl1;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma YlEL p m dst w t:w2n m<=w2n big ->YgM w(cell md(w2n n-1))=t ->YlDg(reduce_args p m dst)w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply YlEG;lia.
- intros i I;intro E;symmetry in E;refine(YlEG un vn i(w2n n-1)_ _ E);lia.
Qed.
Lemma YlEM p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->YlDo(cell md(w2n n-1))2952790016(reduce_args p m dst).
Proof.
pose proof YlEH;layout;intros;cbn[YlDo reduce_args rooms];unfold QbGa.Yl1;repeat split;try right;lia.
Qed.
End Layout.
End Qda9.
Module QdaA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZy Qda1 Qda2.
Import Qda3 Qda7 QnR.
Import Qda8.
Import Qda9 Qda6.
Definition cursor w:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>w2n p|_=>0 end.
Lemma YlEN b(v:word 64):w2n b<=1024 ->wordLang.word_sh ast.Lsr(b+n2w 3)%w(w2n(n2w 2:word 64))=Some v ->w2n v=(w2n b+3)/4/\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma YlEO(n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma YlEP(n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma plus_eight(n:word 64)i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,YlEP,?small_word;unfold wrap;try lia;rewrite ?YlEP,?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlEQ d n w m:YlEC w d m ->0<n ->n<=m ->Ykb w d(n-1)<>n2w 0 ->0<w2n(Ykb w d(n-1)) /\w2n(Ykb w d(n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec(w2n(Ykb w d(n-1)))0)as[E|];[exfalso;apply C;rewrite<-E,n2w_w2n;reflexivity|lia].
Qed.
End QdaA.
Module QdaB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdQK QdQN QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw Qda2.
Import Qda6 QdTr.
Local Transparent Yi guestAst.
Lemma from_decl:Yky(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in YlEC u d m/\same_away d m w u/\wg u=wg w/\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\ YlEC u d(if first then i else n) /\same_away d n w u/\wg u=wg w/\ (0<(if first then i else n) ->ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlDt by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlEC w d i ->YlEC(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlDb;reflexivity|].
rewrite Ykwe by(apply YlDc;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals&First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0)as[->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YyW in G;cbn[word_cmp]in G;rewrite YpD,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg&Ok);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlED;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdaB.
Module QdaC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ QU Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qad QnR.
Local Transparent Yi guestAst.
Lemma reserve_decl:Yky(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Import Qda4 QdaA.
Lemma YlER p b:ordinaryDomain p ->w2n b<=4096 ->w2n p+w2n b<=w2n(Yac p b).
Proof.
intros O B;destruct(YhwE p O)as[_ A];unfold Yct in A.
unfold Yac;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n b+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n b+7))8 ltac:(discriminate));lia.
Qed.
Definition YlES(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p,v=ValWord p/\cursor w=w2n p/\cursor u<=2952790016/\wm u=wm w/\ (cursor w<=2952790016 \/ordinaryDomain p/\ w2n n<=4096 ->w2n p+w2n n<=cursor u) |_=>False end.
Definition YlET:=tracked(fun _ _=>True)100 YlES.
Lemma YlEU F:@spec_ok F(strlit "alloc")YlET.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&Hx&Hr)r t k E Nt K.
pose proof(YKj F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold Yky in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(Yd8 s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn[wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn[fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(YlER p n O Bn)].
Qed.
Lemma YlEV p u v bytes:YlES[ValWord bytes]u(ValWord p)v ->cursor u=w2n p/\ (cursor u<=2952790016 \/ordinaryDomain p/\ w2n bytes<=4096 ->w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016/\wm v=wm u.
Proof. intros(q&E&U&C&M&B);injection E as<-;auto. Qed.
End QdaC.
Module QdaD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZv QdZw.
Import QdZx.
Import QdZy Qda0 Qda1 Qda2.
Import Qda3 Qda4 Qda5 Qda7 QnR Qda8 QdaB QdaC.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlDj a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlE7); (strlit "alloc",YlET);(strlit "bn_from_be",tracked decode_args 160000 decoded); (strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent); (strlit "memcpy",copy_choice);(strlit "memzero",YlDd); (strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ye4 100)].
Definition mod_specs:=List.app(YlDy 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlDy List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlDz F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlDw eq_refl). }
{ exact(YlDz F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlDx 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl8D.
- apply max_ok.
- apply YlEU.
- apply from_spec.
- apply QdZv.count_spec.
- apply YlEB.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlDk F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
- apply YlEF.
- apply YhxM.
- apply specs_nil.
Qed.
End QdaD.
Module QdaE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdQK QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Import QdZy Qda0 Qda1 Qda2.
Import Qda3 Qda4 Qda5 Qda7 QnR.
Import Qda8 Qda9 QdaA QdaD QdaB QdaC.
Local Transparent Yi guestAst.
Lemma mod_decl:Yky(strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (Yh guestFn_modexp)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlEW(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>w2n blen<=1024/\ w2n elen<=1024/\w2n mlen<=1024|_=>False end.
Definition YlEX:N:=1530000000000.
Theorem YlEY F:@spec_ok F(strlit "modexp") (tracked YlEW YlEX(fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _(helpers_ok F)mod_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdMK.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdMK.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdMK.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdMK.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdMK.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdMK.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdMK.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl&El&Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,YlE7,YlET,YlDd,exponent,YlEX in*;cbn[Yh body List.app YlDy].
Ltac pay X R:=solve[apply X;unfold after in*;lia|apply R;[unfold after in*;lia|exact I]].
lwalk;try(pay X R).
- exact Ml.
- change(w2n w1<=512);pose proof(YlEN _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(YlEN _ _ Ml Sh)as(Me&Mlim);destruct(YlEN _ _ Bl Sh0)as(Be&Blim).
destruct H9 as(E9&maxw&Eq9&Max);injection Eq9 as<-;subst w'3.
destruct H6 as(E6&j&Eq6&J&_&Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite YlEO in Max by lia.
destruct H4 as(Sm&_&G&Ordinary);rewrite<-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_&Frame&_);rewrite<-Be in Frame.
apply YlEV in H2;destruct H2 as(P2&L2&B2&W2).
apply YlEV in H11;destruct H11 as(P11&L11&B11&W11).
apply YlEV in H13;destruct H13 as(P13&L13&B13&W13).
apply YlEV in H15;destruct H15 as(P15&L15&B15&W15).
apply YlEV in H17;destruct H17 as(P17&L17&B17&W17).
apply YlEV in H19;destruct H19 as(P19&L19&B19&W19).
apply YlEV in H21;destruct H21 as(P21&L21&B21&W21).
apply YlEV in H23;destruct H23 as(P23&L23&B23&W23).
rewrite !plus_eight in L2,L11,L19,L21 by lia.
rewrite YlEP in L13,L15,L23 by lia.
rewrite YlEP,YlEO in L17 by(rewrite ?YlEO by lia;lia).
match type of L2 with ?P ->_=>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init)end.
match type of L11 with ?P ->_=>assert(Next:P)by(left;lia);specialize(L11 Next)end.
specialize(L13(or_introl B11)).
specialize(L15(or_introl B13)).
specialize(L17(or_introl B15)).
specialize(L19(or_introl B17)).
specialize(L21(or_introl B19)).
specialize(L23(or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=Ykb w'1 w2(w2n w3-1)).
assert(Good:0<w2n dig/\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(YlEQ _ _ _ _ Sm N1 J(Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:YgM w'11 addr=dig).
{ unfold YgM;rewrite Frame by(exact(YlEJ _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+exact(YlEL _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia)Top).
+exact(YlEM _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia)ltac:(lia)ltac:(lia)).
+split;intros;[apply X;unfold after,fast_price,quick_long,quick_round in*;lia|].
assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QbGa.Yl1 addr 2952790016 w8(8*w2n w3))by exact(YlEK _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold fast_price,quick_long,quick_round in H2.
lwalk;try(pay X R).
*constructor;[apply QeC.top_all|constructor;[apply QeC.inside_of;cbn[fst snd];lia|constructor]].
*change(w2n(w3*n2w 8)%w<=4096);rewrite YlEP by lia;lia.
*exact Ml.
*exact Ml.
*exists addr;unfold YlDj;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite YlEP by lia;lia|].
change(QbGa.Yl1 addr 2952790016 w8(w2n(w3*n2w 8)%w));rewrite YlEP by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try(pay X R).
destruct H9 as(Bits&Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(Yi8 w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite<-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:YgM w'12 addr=dig)by(unfold YgM;rewrite H15,H4;exact Top).
rewrite<-(n2w_w2n w13).
refine(YlE2 w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12(w2n w13)_ 46 mod_helpers _ _ _ _(proj1 Good) (proj2 Good)Ns(YlEI _ _ _ _ _ _ _ _ _ _ _ _ A)_ _ Steps _ _).
++exact(YlEL _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 _ _ ltac:(rewrite YlEO by lia;lia)T12).
++exact(YlEM _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 ltac:(rewrite YlEO by lia;lia)ltac:(unfold arranged in A;lia)ltac:(unfold arranged in A;lia)).
++intros;pay X R.
++intros;unfold YlE0;lwalk;try(pay X R);exact Ml.
Qed.
End QdaE.
Module QdaF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE Qbx Qa5T QeC Q7h Qhc QdJk QdJl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKI YaI length_state.
Import QdJm QdML QdaE.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition YlEZ:row:=(strlit "modexp",(sizes,(YlEX,top))).
Lemma YlEa F:row_fine F YlEZ.
Proof.
refine(YkX4 F(strlit "modexp")sizes YlEX top _).
intros ps p sh D s w vs kx kr M W L Sh(A&X&R).
refine(YlEY F ps p sh D s w vs kx kr M W L Sh(conj _(conj X(fun v u k B _=>R v u k B(top_all v))))).
pose proof mod_decl as B;unfold Yky in B;cbn[fst snd]in D;rewrite B in D;injection D as<- <- <-.
unfold sizes in A.
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdML.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdML.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdML.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdML.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdML.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdML.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdML.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply YkX9 in B1,E1,M1;cbn[YlEW];lia.
Qed.
Definition YRy:state2:=List.fold_left(take trial_text) (List.firstn 11 sharp_plan) (YKI,[YlEZ]).
Lemma YlEb F:good F YRy.
Proof.
unfold YRy;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5T.Yarx F)|constructor;[apply YlEa|constructor]].
Qed.
End QdaF.
Module QdaG.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS Qjq QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ QdJd Qhc Q7h Qa6f Qa6o QdaF QdMN.
  Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YtU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YAs root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbL Yfd)sharp_rows.
Definition curves:rows_fun:=known YyL Yzt.
Definition digits:rows_fun:=least base_rows(known(fst YRy) (snd YRy)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YU2 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n) ->Yb2 lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yb2 lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbJ:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbJ:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YdF(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YdF(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YdF(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YdF(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YdF(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YdF(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YdF(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YdF(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:YdF(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yhp root start Yfd Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YyL Yzt YGu YG6)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YRy).
{ exact(YlEb F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Yb2 lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YdT _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YdT _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YdT _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YdT _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YdT _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YdT _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YdT _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YdT _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yb2 lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ybt lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start Ylw s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ybt lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YdT _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdaG.
Module QdaH.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3V QQ QaM.
Import extra.
Import Qa3V Qa2X QkO Qa7.
Import lemmas.
Import Qa7 QaA.
Import alignment.
Import Qr7 Qbe Qa5A Qa2i.
Import QaM QJ Qa6e Qa6f Qam QN.
Import Qa6l Qa6i QsH QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbM QT QN QQ QJ QsH Qa6f QaM Qa2i Qa5n Qa5A QU Qa5m Qpo.
Import Qc9 Qap QmZ QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaA QaM QJ Qpo Qc9 Qac Qa6e Qa6f QsH Qa6o.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlEc:=881.
Theorem YlEd {F} (s t:state 64 F)ev balance q r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb4Q,s)=(None,t) ->exists left,memory t(ev+n2w 64)%w=panSem.Word left/\w2n left+pair_fee(w2n q)=w2n balance/\w2n q<=YlEc.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Run&_& ->).
change(match eval s Yb4P with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb4S s q r QR)in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YWQ entry mid ev balance(n2w(pair_fee(w2n q)))ret Ev eq_refl Gas Run)as(left&Cell&Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold YlEc;lia]].
Qed.
Lemma YlEe {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->eval charge(Ybc(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb4Q,charge)=(None,paid) ->evaluate(length_guard,paid)=(None,at_call) ->entry_call at_call(strlit "bn254_pairing_check")Yb4U pc ls rt ->pc=Yh guestFn_bn254_pairing_check/\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q/\w2n q<=YlEc.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(Yb4V _ _ Guard);subst at_call.
destruct(YlEd _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left&_&_&Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(QaZ.Yy4 _ _ _ _ E))).
destruct Entry as(vs&Args&Look&_).
change(Yb4U)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition YlEf {F} (s:state 64 F):=exists ev balance q rem,code s=Yi/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybc(strlit "ev")64)=Some(ValWord balance) /\ FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\ pair_fee(w2n q)<dimword 64/\w2n balance<=30002500.
Definition YlEg {F} (s:state 64 F):=forall caller,caller_path Y7c YvH caller Ylw s ->exists charge paid,YlEf charge/\evaluate(Yb4Q,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition YlEh {F} (s:state 64 F):=exists ev bal,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybc(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma YlEi {F} (s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->YlEh s ->YlEh t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ybc in Read|-*;cbn[eval]in Read|-*.
rewrite(YdQ s _ _ _ Ev)in Read;rewrite(YdQ t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YlEj {F} (s caller:state 64 F)n:mapped s ->Yb5Z s n ->w2n n<=2^32 ->YlEh s ->caller_path Y7c YvH caller Ylw s ->exists charge paid,YlEf charge/\evaluate(Yb4Q,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb5b _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YlEi s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply Yb5H;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition YlEk {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ memaddrs s(ev+n2w 112)%w/\Yl s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 96)%w/\Yl s msg 96=panSem.Word n/\ memaddrs s(ev+n2w 64)%w/\Yl s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma YlEl {F} (s:state 64 F):mapped s ->YlEk s ->YlEg s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(YlEj s caller n M).
- exists msg;split;[exact(Yfl _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybj st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(Yfl _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yl s ev 112=panSem.Word msg/\ Yl s msg 96=panSem.Word n/\Yl s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma frame_values_preserved {F} (s t:state 64 F):Yx t=Yx s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yx in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yl in*;rewrite Mem,Gl;auto 8.
Qed.
Theorem YlEm {F} (s:state 64 F):mapped s ->frame_values s ->YlEg s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YMf s(YfP(strlit "ev")112)_ v(YdQ s _ ev _ Ev)Read).
pose proof(Yfl s ev 112 msg Ev DM Msg)as M.
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YMf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybj st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb5Z s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybj st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb5b _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5l charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YlEl s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QdaH.
Module QdaI.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG Qoj QD3 QFj QH8 Qca QcK Qxd QCp Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QAM Qa6o Qa2i QaA4 QfQ Qaci Qbs QbN QdaH.
Local Opaque evaluate Yi guestAst.
    Definition blue_pair:=Yh guestFn_pre_bls_pairing.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaD pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yh9 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykv name,s)=(None,t) ->False.
Proof.
unfold Ykv;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykv name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykv name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold Ykv in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YSR _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Yfj _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yfj _ _ _ _ _ _ L Here Free).
- unfold YaVT in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YSR _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yfj _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVU=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaR pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YzE s.
Proof.
intros C V;refine(pairs_lexical[check_name]YzE s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVU route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as ->by(rewrite(Qca.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdaI.
Module QdaJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ QU Qay QbM Qao QT QN Qlm QaN QJ Qa8 Qds Qg3 QeC Qm0 Qbx Qpk QGO QFy Qhc QGt QcQ Qbn QQ Qnt Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QcJe.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with|Cmp asm.Less(Var Local i) (Var Local n)=>if(framed n p&& (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half))then match framed_stride i p,price p with|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YA(While e p)+(YA(While e p)+b)*hi)|_,_=>None end else None|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Yb1 F YA p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)-> (forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less(Var Local i) (Var Local n)in forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While e p)s=Some k ->k<=YA(While e p)+(YA(While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-YvP w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with(m:=YA(While e p)+(YA(While e p)+b)*rank s);[|unfold rank;nia].
refine(Yos YA e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u(Map&Sn&Iw& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true)by exact Lt.
rewrite(Yhx9 w upper(Iw w Wd)ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(YasS _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(YxL w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YI _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybg _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold Ya in Next;rewrite Next in V;injection V as<-;lia|].
unfold rank;rewrite(YxL w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Yb1 F YA q k) ->count_quote price l e p=Some c ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _(proj2(flat_inside _ _(range_sound s l K(Var Local i)(ValWord w)Wd)))I).
- pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.
  Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkUU L m T n)n b[]))l e q) (YkUU L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Ydq F(YaI m) ->List.Forall(row_fine F)T ->YkUh(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkUW F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkUU L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkUU L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
  Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a|Some o=>match YaI(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydq F(YaI(fst a|+ (strlit f,rc o)))).
{ refine(YlX(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaI(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
End Sound.
End QdaJ.
Module QdaK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN QJ Qds QeC Qm0 QGO QFy Qhc QGt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Import lemmas.
Import Qa1x QkO.
Import SourceSemantics.
Import QN Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdQF.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition YlEn(n:N) (x:word 64):Prop:=w2n x<=n \/W<=w2n x+n.
Lemma YlEo(x:word 64):YlEn W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma YlEp n m x y:YlEn n x ->YlEn m y ->YlEn(n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold YlEn;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with W in*.
destruct(N.lt_ge_cases(w2n x+w2n y)W).
- rewrite N.mod_small by lia;lia.
- replace(w2n x+w2n y)with((w2n x+w2n y-W)+1*W)by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma YlEq n m x y:YlEn n x ->YlEn m y ->YlEn(n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt(x-y)%w);change(dimword 64)with W in*;pose proof(Ykw3 x y);unfold YlEn;lia.
Qed.
Lemma YlEr(x:word 64):YlEn B(word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma YlEs(x:word 64):YlEn B(word_asr x 32).
Proof. unfold YlEn;rewrite Ykw2;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma YlEt(x:word 64):YlEn B(word_and x(n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma YlEu(x:word 64):YlEn(32*B)x ->w2n(word_asr x 32)<33 \/W-33<=w2n(word_asr x 32).
Proof.
unfold YlEn;rewrite Ykw2;destruct(N.leb_spec 9223372036854775808(w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in*;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QdaK.
Module QdaL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ast.
Import QdaK.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->YlEn(L x)w.
Definition pair_bound(b:binop) (y:exp 64)n m:N:=match b with|Add|Sub=>n+m|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end|_=>W end.
Definition YlEv(b:shift) (y:exp 64):N:=match b,y with|Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W|_,_=>W end.
Fixpoint radius(L:lens) (e:exp 64):N:=match e with|Const w=>w2n w|Var Local x=>L x|Op b[x;y]=>pair_bound b y(radius L x) (radius L y) |Op Add[a;b;c]=>radius L a+(radius L b+radius L c) |Op Add[a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e))) |panLang.Shift b _ y=>YlEv b y|_=>W end.
Lemma YlEw(w:word 64)n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros<-;symmetry;apply n2w_w2n. Qed.
Lemma YlEx {F}(s:state 64 F)L(S:sized s L):forall e w,eval s e=Some(ValWord w)->YlEn(radius L e)w.
Proof.
fix IH 1;intros e w;destruct e as[w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn[radius];try solve[intros;apply YlEo].
- cbn[eval];intros[= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply YlEo].
- destruct l as[|x[|y[|z zs]]].
1,2:destruct b;intros;apply YlEo.
2:{ destruct zs as[|u[|v[|h hs]]];destruct b;try solve[intros;apply YlEo].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlEp _ _ _ _(IH x a X)(YlEp _ _ _ _(IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlEp _ _ _ _(IH x a X)(YlEp _ _ _ _(IH y b Y)(YlEp _ _ _ _(IH z c Z)(YlEp _ _ _ _(IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[pair_bound];try solve[intros;apply YlEo].
+intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-;exact(YlEp _ _ _ _(IH x a X)(IH y d Y)).
+intros[= <-];exact(YlEq _ _ _ _(IH x a X)(IH y d Y)).
+destruct y;try solve[intros;apply YlEo].
cbn[eval]in Y;injection Y as ->;destruct(w2n d=?4294967295)eqn:D;[|intros;apply YlEo].
apply YlEw in D;subst d;intros[= <-];exact(YlEt a).
- destruct s0;destruct e2 as[w0| | | | | | | | | | | | | | | ];cbn[YlEv];try solve[intros;apply YlEo].
all:cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply YlEo];destruct(w2n w0=?32)eqn:D;try solve[intros;apply YlEo];apply YlEw in D;subst w0;intros[= <-];first[exact(YlEr a)|exact(YlEs a)].
Qed.
End QdaL.
Module QdaM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbT QaP QeQ Qay QbM Qao QT QN QQ QJ Qa8 Qds QeC Qm0 QGO QFy Qhc QGt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Import lemmas.
Import Qa1x QkO.
Import SourceSemantics.
Import QN Qa2r Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdaK QdaL Qlw.
Local Abbreviation W64:= (18446744073709551616%N).
Definition update(L:lens)x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma YlEy {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized(set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros[= ->];exact(YlEx s L S e w E)|apply S].
Qed.
Fixpoint sweep depth(L:lens)(p:prog 64):option lens:=match depth with|O=>Some L|S d=>match p with|Dec x _ e q|Seq(Assign Local x e)q=>sweep d(update L x e)q|_=>None end end.
Definition col:=strlit "col".
Definition YlEz d:=match sweep(Nat.pred(YaWV(Yh d)))unknown(Yh d)with|Some L=>L col|None=>W64 end.
Example cols_ok:(YlEz guestFn_p256_fp_mul<=?32*4294967296)&&(YlEz guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlF0 {F} c: @Ydq F c ->forall depth p n L R,prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m, (forall s:state 64 F,mapped s->sized s R->QbT.Ybq s(suffix_at depth p)m)->forall s:state 64 F,mapped s->sized s L->QbT.Ybq s p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as<-;injection U as<-;exact(tail st M S0). }
destruct p;cbn[sweep]in U;try discriminate U;cbn[prefix_price]in Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as<-.
intros r t k E ok W.
eapply N.le_trans;[apply(Ypt m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail(set_var m0 v st)M(YlEy st L m0 e v S0 V)o u h).
- destruct(Yda c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:J;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as<-.
intros r t k E good W.
rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[z|]u]eqn:D;rewrite<-?YaO in W;destruct(Yaz YA p1 st)as[j Y];rewrite Y in W.
+injection E as<- <-;pose proof(YdY c env _ _ A st _ _ _ M D good Y);injection W as<-;change(1+j<=1+(a+b)+m);lia.
+destruct(Yaz YA p2 u)as[h H];rewrite H in W.
pose proof(YdY c env _ _ A st _ _ _ M D ltac:(discriminate)Y)as LJ.
pose proof(YI _ _ _ _ D M)as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_|Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as<-.
pose proof(IH p2 b _ _ J U m tail _ Mu(YlEy st L _ _ _ S0 V)_ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b)+m);lia.
Qed.
End QdaM.
Module QdaN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qbn QJ Qa8 Qds QeC Qm0 QGO QFy Qhc QGt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1a Qa1b Qa1c Qa1d Qa25.
Import lemmas.
Import Qa1x Qa25 QkO QfR QU.
Import SourceSemantics.
Import QN Qa5F Qa5I Qbn Qa2r Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdJn QdaK QdaL QnS.
Local Abbreviation W64:= (18446744073709551616%N).
Import QdaM.
Definition low_carry(w:word 64):Prop:=w2n w<33.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Yb1 F YA(YIl true)p1 ->@Yb1 F YA(YIl false)p2 ->@Yb1 F YA rest p3 ->mapped s ->Yjg s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->let L1:=While(Y1n true) (YIl true)in let L2:=While(Y1n false) (YIl false)in let q:=Seq L1(Seq L2 rest)in forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YA q s=Some k ->k<=2+(YA L1+(YA L1+p1)*carry_rounds)+(YA L2+(YA L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YA L1 s=Some j ->j<=YA L1+(YA L1+p1)*carry_rounds/\ (r1=None ->mapped u/\exists a' b' c' d' w',Yjg u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(YkXG s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y9J true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y9J true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y9J,carry_rounds,YaQ5;destruct(_<? _);lia).
split;[pose proof(YkXF true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(YkXI true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(YkXG u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y9J,debt in Le;change radix with(2^64)in Le;unfold YaQ5 in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite YaO in W1;cbn[work_layer]in W1;unfold Yam in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?YaO in W;destruct(Yaz YA L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(Yaz YA(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite YaO in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YA L2+(YA L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(QnS.YGO L2 rest(YA L2+(YA L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y9J false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y9J false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y9J,carry_rounds,YaQ6;destruct(_<? _);lia).
pose proof(YkXF false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(YA(While(Y1n true) (YIl true))+(YA(While(Y1n true) (YIl true))+p1)*carry_rounds)
+(YA(While(Y1n false) (YIl false))+(YA(While(Y1n false) (YIl false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Yb1 F YA(YIl true)p1 ->@Yb1 F YA(YIl false)p2 ->@Yb1 F YA rest p3 ->forall(s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->YlEn(32*4294967296)w)->QbT.Ybq s(YkXJ es rest) (tail_steps es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold YkXJ in E,W;set(q:=Seq(While(Y1n true) (YIl true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key YhN(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YA A s=Some x/\x=YA A)by(destruct(Yaz YA A s)as[x X];exists x;split;[exact X|];rewrite YaO in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite YaO in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(Yaz YA D u)as[d Hd];assert(Kj:k=1+(YA A+d)).
{ pose proof Hd as Hd';rewrite YaO in Hd';rewrite X' in W;assert(Ww:Yix(YA(Seq A D)) (Yn4(Some(YA A)) (work_layer YA(source_work YA)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YA D+loops_cost p1 p2 p3);[|change(tail_steps es rest)with(1+YA A+YA D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply QeC.paid_eq in Hd;change(YA(Dec r_key YhN(panLang.RStruct es)q))with(YA D)in Hd;clear -Hd;lia].
destruct(bool_decide(YhN=shape_of v))eqn:Sv;[|injection E as<- <-;apply QeC.paid_eq in Hd;change(YA(Dec r_key YhN(panLang.RStruct es)q))with(YA D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(Qir.YGR v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,QfR.quad a b c d0))u)with(set_var r_key(QfR.quad a b c d0)u)in E,Hd;destruct(evaluate(q,set_var r_key(QfR.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(Yaz YA q(set_var r_key(QfR.quad a b c d0)u))as[h Hh].
assert(Kh:d=YA D+h)by(pose proof Hh as Hh';rewrite YaO in Hh';rewrite Hh' in Hd;apply QeC.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(YlEu w(Cols w Col))o z h Eq Nt Hh).
- exact Mu.
- unfold Yjg;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(Yix(YA(Seq A D)) (Some(YA A))=Some k)in W;change(tail_steps es rest)with(1+YA A+YA D);assert(Kk:k=1+YA A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWV(Yh d))) (Yh d),Yda c(YIl true),Yda c(YIl false),Yda c(YkXM d)with|Some a,Some p1,Some p2,Some p3=>Some(a+(tail_steps(YkXL d) (YkXM d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Ydq F c ->YkXK d=YkXJ(YkXL d) (YkXM d) ->YlEz d<=32*4294967296->carry_quote c d=Some n ->@Yb1 F YA(Yh d)n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(Yda c(YIl true))as[p1|]eqn:Q1;[|discriminate];destruct(Yda c(YIl false))as[p2|]eqn:Q2;[|discriminate];destruct(Yda c(YkXM d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
unfold YlEz in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(YlF0 c Env _ _ _ _ _ A U _ _ s M(fun x w H=>YlEo w)r t k).
change(suffix_at(Nat.pred(YaWV(Yh d))) (Yh d))with(YkXK d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3(@YdY F c Env _ _ Q1) (@YdY F c Env _ _ Q2) (@YdY F c Env _ _ Q3)st Ms).
intros w H;pose proof(S col w H);unfold YlEn in*;lia.
Qed.
End QdaN.
Module QdaO.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbx Qds QeC Qv8 Qhc Qfo QmY QlU.
Open Scope N_scope.
Import Qa5J QdJn Qkw QdaM QdaN.
Definition YlF1 d:=match QdaN.carry_quote(YaI Yaqi)d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in YlF1 guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in YlF1 guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::YkXx.
Lemma YlF2 F:List.Forall(@YN9 F)repriced.
Proof.
destruct(proj1(andb_true_iff _ _)cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|].
exact(QdaN.carry_quote_sound F _ _ cmul YkXU YkXN M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(YkY2 F)].
refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|].
exact(QdaN.carry_quote_sound F _ _ csqr YkXU YkXO S ltac:(vm_compute;reflexivity)).
Qed.
Definition YlF3:state2:=List.fold_left(YkVp trial_text) [Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")] (YkVV repriced,sharp_rows).
Lemma YlF4 F:good F YlF3.
Proof.
unfold YlF3;apply(YkVr F _ _ _(trial_text_ok F));split;[exact(YkVX _(YlF2 F))|exact(YSl F)].
Qed.
Eval vm_compute in(YaI(fst YlF3) (strlit "p256_verify")).
End QdaO.
Module QdaP.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h.
  Import QdaG QmP QmY QaM Qa6X Qwb QdZp Qv8 QeC Qfo QdaJ.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdaJ.all_price trial_text(request_map,[])100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydq F(YaI request_map).
Proof.
apply YsB;[exact(YkZx F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite QdZp.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem YlF5 {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YA req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _)) (QdaJ.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
End QdaP.
Module QdaQ.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qbe.
Import Qdc ProtectedGlobal.
Import QXz QaQ.
Import QcrV QcrS QcrO.
Import QYx Qav.
Import QiJ QaSt QdaP.
Definition hash_entry(p:prog 64):=match p with|DecCall _ _ f _(DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(k=strlit "cat") |_=>false end.
Definition outside_hash f:=YcdB f&&negb(bool_decide(f=strlit "compute_requests_hash" \/f=strlit "execute_block")).
Definition YlF6(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests") |_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(YaD hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlF7:prog 64:=Eval vm_compute in match enclosing_on_spine YlF6 hash_entry outside_hash(Yh guestFn_payload_header)with|Some q=>q|None=>Skip end.
Lemma YlF8:enclosing_on_spine YlF6 hash_entry outside_hash(Yh guestFn_payload_header)=Some YlF7.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match YlF7 with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YlF9:YlF7=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End QdaQ.
Module QdaR.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qak Qbe.
Import Qdc ProtectedGlobal.
Import QXz QaQ.
Import QcrV QcrS QcrO.
Import QbN Qbs Qav.
Import QaSt QdaP QdaQ QeC QaZ8.
Definition hash_rest:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YlFA {F}(s en:state 64 F):code s=Yi ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(YfE _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run(DecCall(strlit "mark")One(strlit "heap_mark")[]hash_rest)s q u)in Edge.
inversion Edge;subst.
- eapply(YeI _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaR _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq(Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma YlFB {F}(s en:state 64 F):code s=Yi ->reached after_request_encoding s req_body en ->exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt/\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfE _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(YfE _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YlFA;assumption].
- pose proof(YaR _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity)Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End QdaR.
Module QdaS.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qbe.
Import Qdc ProtectedGlobal.
Import QXz QaQ.
Import QcrV QcrS QcrO.
Import QdaP QeC QaZ8.
Lemma YlFC {F}(s:state 64 F)hp n ls rt:code s=Yi ->n<=5 ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord hp;ValWord(n2w n)]) ->QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt ->knows(set_locals ls(dec_clock s))five.
Proof.
intros C Bound Req(vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
intros x a u;cbn[five rassoc];destruct(Qds.Yc8 x(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End QdaS.
Module QdaT.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ QJ QG QaT Qlc QbY Qcc Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdaQ.
Theorem YlFD {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YlF7 u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yld YlF6 start u YlF7 lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdaT.
Module QdaU.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qak Qbe.
Import Qdc ProtectedGlobal.
Import QXz QaQ.
Import QcrV QcrS QcrO.
Import QbN Qbs Qav.
Import QdaP QaSs QdaQ QeC QaZ8 QdaR QdaS.
Lemma YlFE {F}(s en:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached YlF7 s req_body en ->knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite YlF9 in At.
destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfE _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(YeI _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(YaR _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _=>destruct(Ycf9 st t hp v M H Cap E)as(n&top&Bound& -> &_)end.
destruct(YlFB _ _ Cu Rest)as(ls' &rt' &Call& ->).
eapply YlFC;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdaU.
Module QdaV.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ QJ QG QaT Qah Qaw Qlc QbY QaF1 QiF Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdZi QJ Qcl Qcn QxJ Qfy QDK QCY QahP Qafk Qaht Qahv.
Theorem live_inputs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start ridge s->YdYN start s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
exact(YdYO input ctxt s0 k D(YdYR input ctxt s0 k D Sites Entries)).
Qed.
End QdaV.
Module QdaW.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QQ QaQ Qad QJ QaT Qlc QbY Qar QaF1 QiF Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Quz QdZg QdZh QdZi QdZl Qet QJ Qad QhC Qdo QcQ Qaht Qar.
Definition left {F}(s:state 64 F):=Ya0G s(strlit "n")-Ya0G s(strlit "i").
Definition balance {F}(s:state 64 F):=N.min 10485760(N.min(blocks s) (left s)).
Lemma YlFF {F} (start s u:state 64 F)v:mapped s ->YZ s ->YdYN start s ->eval s(fst YanJ)=Some(ValWord v)->v<>n2w 0 ->evaluate(YhA,dec_clock s)=(None,u)->balance u<balance s.
Proof.
intros M A(h&arr&n&H&Tree&Arr&Nn&Small&Space&_)G Nz B.
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
destruct(YanL(dec_clock s)u M B)as(w&Ad&Inside).
unfold YanK in Ad;rewrite(Yvy(dec_clock s)_ _ _ _ 16 Arr I)in Ad;injection Ad as<-.
destruct A as(hp&fp&sp& (Ph&_) &_&High&_).
destruct Tree as(p&root&live&kinds& (out&dst&sec&Hp&_&_&Room&_) &_).
rewrite Ph in Hp;injection Hp as<-.
change(w2n hp<=2952790016)in High.
assert(Addr:2701131776<=w2n arr+w2n i*16).
{ destruct Inside as(L&_);change(2701131776<=w2n(Yg1 arr i 16))in L.
unfold Yg1 in L;rewrite<-(n2w_w2n arr),<-(n2w_w2n i),word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia);exact L. }
assert(Width:blocks s=(2952790016-w2n hp+7)/8).
{ unfold blocks,lift,YoG;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High);destruct(N.ltb_spec 2952790016(2952790016-w2n hp));[lia|rewrite N.add_0_r;reflexivity]. }
pose proof(YhI(strlit "n")YhA 0 eq_refl(dec_clock s)_ Nn)as Fixed.
pose proof(YhI(strlit "i")YhA 1 eq_refl(dec_clock s)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
assert(L:left s=n-w2n i/\ left u=n-(w2n i+1)).
{ unfold left;rewrite(Ya0I _ _ _ Nn),(Ya0I _ _ _ I),(Ya0I _ _ _ Fixed),(Ya0I _ _ _ Step).
replace(i+n2w 1)%w with(n2w(w2n i+1):word 64)by(rewrite<-word_add_n2w,n2w_w2n;reflexivity);repeat rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);split;reflexivity. }
pose proof(YlDR(dec_clock s)u M B)as Drop;change(blocks u<blocks s)in Drop.
unfold balance;lia.
Qed.
End QdaW.
Module QdaX.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ QJ QaT Qlc QbY Qar QaF1 QiF Qbn Qao Qab Qlv.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Quz QdZg QdZi Qbn QJ QdaW Qaht Qar.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->YZ s/\YdYN start s)->YbZ root start YhA b ->let g:=fst YanJ in let c:=YA(While g YhA)in YbZ root start(While g YhA) (c+(c+b)*(1+10485760)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yos YA g YhA(fun st k=>mapped st/\ reached root start(While g YhA)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YhA(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YD6 YhA eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as[Arena Live];exact(YlFF start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End QdaX.
Module QdaY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 Qao QN QbA QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD QdaX Qaht Qar QdZi.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YA(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y4s update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yix Yn4 YyZ option_map].
f_equal;repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b: (forall s,reached root start ridge s->YZ s/\YdYN start s)->YbZ root start YhA b ->reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque YhA Y4s ridge_extra YanM guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->YZ s/\YdYN start s)->YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->YbZ root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YcAT _ _ _ _ U R)as Env.
apply(YUL root start(ridge_extra(340+update))(Y4s update digest)Env); [apply ridge_loop;[exact Lim|];exact(YMu root start _ _ Env YhA _(YSG _) (YcAW update digest))|exact(ridge_reflects update digest)].
Qed.
End VariableRoom.
End QdaY.
Module QdaZ.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ QgM QoR QbM Qe4 Qfl QdKF QdKK QeC.
Open Scope N_scope.
Import Qwh.
Definition nibble_price:N:=Eval vm_compute in match Ym4(over[])2(Yh guestFn_mpt_nibble_key)with Some k=>k|None=>0 end.
Print nibble_price.
Theorem nibble_budget:YjL(Yh guestFn_mpt_nibble_key)nibble_price.
Proof. refine(Ykai _ _ _ Ykah _);vm_compute;reflexivity. Qed.
End QdaZ.
Module Qdaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QaP Qay.
Import finite_map.
Import QN QT QJ QaFn QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QdKB QdKD.
Import SourceSemantics.
Import Qfj QaFn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdKE.
  Definition YlFG:N:=31457280.
Definition YlFH(w:word 64):=w2n w<2952790016.
Lemma YlFI(w:word 64)i:w=(n2w 2701131776+n2w i*n2w 8)%w ->i<3888119741 ->YlFH w ->i<YlFG.
Proof.
intros E B. unfold YlFH,YlFG.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change((2701131776+i*8)mod 18446744073709551616<2952790016 ->i<31457280).
rewrite N.mod_small by lia;lia.
Qed.
Global Opaque YlFG.
Definition triple_limit:= (YlFG+6)/3+1.
Definition cells_plus:=List.map Yka9(List.seq 0(N.to_nat(YlFG+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->YlFH w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlFI w i E B Low)as Hb;clear B Low.
assert(In:forall j,j<YlFG+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold Yka9;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YDy w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (YlFG+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->YlFH w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlFI w i E B Low)as Hb;clear B Low.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold Yka9;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybv1 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End Qdaa.
Module Qdab.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QJ QU QoM Qjb QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import QaP Qa6J Qay.
Import finite_map.
Import QN QT Qns Qjb Qa6J QU QJ QaN QoM QaFn QZH QaFp QaFs QaFv Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKH QaG0 QaKI QdKB QdKD.
Import SourceSemantics.
Import QaFn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdKE QdZZ Qdaa QdZb.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdKE.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlFH(YcDA u "node").
Theorem triple_rounds f m r t:rounds Yd1 Ydi walking f m r t ->r<>Some TimeOut ->Yp6(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->YZo entry(f i) /\evaluate(Ydi,dec_clock(f i))=(None,f(S i)) /\YZo entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkaI _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yp6(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yp6(f(S i))"level"<Yp6(f i)"level" \/ (Yp6(f(S i))"level"=Yp6(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybg(strlit "klen")Ydi eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(Yka2 level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yp6(f(Datatypes.S(b+i)))"level"=Yp6(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcDA(f i)"node");set(sl:=fun i=>YcDA(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YL4 _ _ _ N);exact D. }
assert(SmallNode:forall i,(i<cells+extra_cells+3)%nat ->YlFH(x(b+i)%nat)).
{ intros i Hi;apply CursorLow;exact(proj1(proj1 Rounds(b+i)%nat ltac:(lia))). }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YL4 _ _ _ N),(YL4 _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(Ybv7(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YL4 _ _ _ N),(YL4 _ _ _ S);exact(Data c). }
destruct(YlDC(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybv1 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed;[apply Dom|apply SmallNode];lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YlDE(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yp6(f(Datatypes.S(b+i)))"level"<Yp6(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YL4 _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkaD _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkaD _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkaD _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YL4 _ _ _ N')in*;rewrite(YL4 _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkaD _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;[apply Dom|apply SmallNode];lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ Ybvc(f(b+(i+q))%nat)=Ybvc(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YL4 _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkaD _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Yka8 Yd1 Ydi walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcDL entry _ _ R1 R2).
*apply YkaH;intros k K;cbn[YcDJ List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YL4 _ _ _ U),(YL4 _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YL4 _ _ _ U),(YL4 _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybw6;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End Qdab.
Module Qdac.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QaM QaN QJ QU QoM Qjb QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import QaP Qa6J Qao Qay.
Import finite_map.
Import QN QT Qns Qjb Qa6J Qa6O QU QJ Qao QaN QoM QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKH QaKI QdKB QdKD.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdKE QdZQ QdZT QdZU Qdaa Qdab.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Yd1 Ydi.
Local Abbreviation walking:=(QdKE.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlFH(YcDA u "node").
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(None,u) ->YZo entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YA Ydi(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydi,dec_clock s)=(None,u) ->walking u ->source_work YA Ydi(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yp6 s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YA loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlD5 Yd1 Ydi walking last 268(fun z=>Yp6 z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkaI _ _ _ Run Rep);subst res.
destruct(YkaJ entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkaI _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(narrow_row(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yp6 u "level"<Yp6 a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yp6 u "level"=Yp6 a "level").
{ apply remaining_frame;[exact(Ybg(strlit "klen")Ydi eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top CursorLow f m r t Rounds NT Top)as M.
change(YA(While Yd1 Ydi))with 4 in Cost;nia.
Qed.
End Count.
End Qdac.
Module Qdad.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QoO QaM QJ QcQ QU QoM Qjb QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QgX QaP QQ Qao Qay.
Import finite_map.
Import QN QT Qns Qjb QoO Qa6O QcQ QU QbT QMo QQ QJ Qao QgX QoM QZH QaFp QaFs QaFt Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKH QaG0 QaKE QaKI Qa7n QG Qbn QdKE QdJ3 QdJ1 QaR7 Qir QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydi.
  Import Qdac Qdaa.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):YZo s u ->exists w,eval u Yd1=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yd1 Yvt eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition heap_walk(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->YlFH(YcDA u "node")) /\ forall u v,I u ->reached root start(While Yd1 Ydi)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Ydi,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:heap_walk s ->reached root start(While Yd1 Ydi)s ->mapped s ->YZo s s ->QbT.Ybq s(While Yd1 Ydi)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While Yd1 Ydi)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydi(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yd1 Ydi u w G Nz ltac:(lia))). }
refine(Qdac.priced_descent s extra 64 last_row next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yd1 Ydi a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(Ycaf start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOd start s(proj1 M0)At)as(len&L&Small).
unfold YMh at 1 in Rest;unfold YvP in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->QbT.Ybq(set_var key v s)q n) ->QbT.Ybq s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPX;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yd1 Ydi)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QbT.Ybq s(While Yd1 Ydi) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YA(While Yd1 Ydi)+(YA(While Yd1 Ydi)+last_row)*1).
{ eapply(Yos YA Yd1 Ydi(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yd1 Ydi s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbwA _ _ Rn)|exact(Bad(YcCz(dec_clock s)u Rn))]. }
change(YA(While Yd1 Ydi))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yd1 Ydi) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:heap_walk(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->QbT.Ybq s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbH5 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yd1 Ydi)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIR(While Yd1 Ydi) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:YbvR Y9A entry).
{ intros key In;cbn[Y9A List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybv6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End Qdad.
Module Qdae.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM Qns QdH.
Import QaMZ QRE QaR8 QAr QaUd QaSz QgL.
Import QaUn Qdaa Qdad QaKH.
Theorem YlFJ(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s hp live kinds root slot node key len level ptr size,Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->YdA s h hp live kinds ->(YkA track)s hdr ->Ych6 s live kinds root slot node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->heap_walk start s.
Proof.
intros M B Low Ext initial hp live kinds root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0 Room Hi.
set(Inv:=fun s:state 64 F=>exists root slot node key len level ptr size,Ya s(strlit "result")root/\Ya s(strlit "slot")slot/\Ya s(strlit "node")node/\ YdA s h hp live kinds/\YkA track s hdr/\ Ych6 s live kinds root slot node/\YeC s h hp live kinds key len/\ Yk0 s key len level ptr size/\w2n level<=w2n len/\indexed_node_data s h live kinds/\ Yni h ptr size/\Yhv s arr h count).
exists Inv;split.
{ exists root0,slot0,node0,key0,len0,level0,ptr0,size0.
exact(conj R0(conj S0(conj N0(conj P0(conj T0(conj C0(conj K0(conj A0(conj F0(conj D0(conj V0 Desc0))))))))))). }
clear initial root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0.
split.
{ intros s(root&slot&node&key&len&level&ptr&size&_&_&N&Pool&_&Cursor&_).
rewrite(YL4 _ _ _ N). unfold YlFH.
assert(L:node=n2w 0 \/live node)by(destruct Cursor as[(_&L&_)|(_&_&_&Ch)];[right;exact L|exact Ch]).
destruct L as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold Yc6 in Size;destruct(kinds node);lia. }
intros s u(root&slot&node&key&len&level&ptr&size&Res&Sl&N&Pool&Table&Cursor&Buf&Keys&Bound&Data&Range&Desc)At Go Pos Row Active.
assert(C:clock s<>0)by lia.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+unfold Ya in Active;rewrite Off in Active;injection Active as Bad;vm_compute in Bad;discriminate.
+assert(Next:reached QG.entry_call start(While Yd1 Ydi)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(Ycaj start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydi=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybg name Ydi Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exists pub,next,child,k,l,lev,v,n.
exact(conj Result(conj Sl0(conj Nd(conj P(conj T(conj(or_intror(conj Vpub(conj Slot(conj Link Ch)))) (conj KeyB(conj(conj K(conj L(conj Lv(conj V Size))))(conj Fit(conj Du(conj Range Vu))))))))))).
Qed.
End Qdae.
Module Qdaf.
Import Qac QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qjb.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QgM Qns QdH QoM.
Import QaMZ QRE QAr QaSz QgL.
Import Qdaa Qdad Qdae QaKH QdKE QaUT QaUl.
Theorem YlFK `{pair_check:DescriptorPairCheck} {F}
(start s:state 64 F)h hp live kinds node key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->Ya s(strlit "node")node ->YdA s h hp live kinds ->YfX live node ->YeC s h hp live kinds key len ->Yk0 s key len(n2w 0)ptr size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->heap_walk start(Qdad.init s).
Proof.
intros M B Nd Pool Live Buf Keys Data Range Desc Room Hi.
set(entry:=Qdad.init s).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Qdad.init,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Yk0 entry key len(n2w 0)ptr size)by(unfold entry,Qdad.init,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
assert(Small:YlFH node).
{ destruct Live as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold Yc6 in Size;unfold YlFH;destruct(kinds node);lia. }
destruct(classical_dec(node=n2w 0 \/kinds node=leaf_block))as[Stop|Continue].
- exists(fun u=>u=entry);split;[reflexivity|split].
+intros u ->;rewrite(YL4 _ _ _ N);exact Small.
+intros u v ->At Go Pos Row On.
assert(G:eval entry Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Ydi(dec_clock entry))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|lia]]).
assert(Active:~inactive(strlit "go")v).
{ intro Off;unfold inactive,Ya in*;rewrite On in Off;injection Off as Bad;vm_compute in Bad;discriminate. }
assert(Nz:node<>n2w 0)by exact(proj1(YkaD _(YkaG _ _ _(path_mapped _ _ _ _ M Site)N Row Active))).
destruct Stop as[Z|Leaf];[contradiction|]. destruct Live as[Z|In];[contradiction|].
assert(Buf0:YeC entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_row start(dec_clock entry)v h hp live kinds node key len(n2w 0)ptr size arr count M B Site N eq_refl Pool In Leaf Nz Buf0 Args Data Range Desc Room Row)as(r&_&_&Off).
contradiction.
- destruct Live as[Z|In];[exfalso;apply Continue;left;exact Z|].
assert(Nz:node<>n2w 0)by tauto.
assert(Kind:kinds node=extension_block \/kinds node=branch_block).
{ destruct Data as(_&_&Edges);specialize(Edges node In);destruct(kinds node);tauto. }
exact(YlFJ false start h(n2w 0)arr count M B(N.le_0_l _) (framed_tracked_typed_extension_rows_closed false start h(n2w 0)arr count M B)entry hp live kinds(n2w 0) (n2w 0)node key len(n2w 0)ptr size eq_refl eq_refl N Pool I(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Hi).
Qed.
End Qdaf.
Module Qdag.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 Qk7 QrN Q8A QdXz QdZ4 QdZ6.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Lemma YlFL p b:YiW p 0 b<=b.
Proof. unfold YiW,YkNp,YNL,YgD,Yct,wrap in*;lia. Qed.
Lemma YlFM(p n:word 64)k:k<=count_steps(YiW(w2n p)0(w2n n)) ->k<=count_steps(w2n n).
Proof. pose proof(YlFL(w2n p)(w2n n));unfold count_steps,count_rate;lia. Qed.
Definition YlFN(f n:word 64):N:=if decide(f=n2w 0)then 0 else count_steps(w2n n).
Definition item_paid:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall f a n t w' k,k<=1000+YlFN f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition YlFO:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall f a n t w' k,k<=1100+YlFN f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition YlFP:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced,item_paid].
Lemma YlFQ n:YlFN(n2w 0)n=0.
Proof. unfold YlFN;destruct(decide _);congruence. Qed.
Lemma YlFR n:YlFN(n2w 1)n=count_steps(w2n n).
Proof. unfold YlFN;destruct(decide _)as[E|];[apply(f_equal w2n)in E;vm_compute in E;discriminate E|reflexivity]. Qed.
Section Spans.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YlFS:spec_ok(strlit "rlp_item")item_paid.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_known eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try solve[apply Hx].
all:try solve[tests;numbers;lia].
all:try solve[apply Hr;first[rewrite YlFQ|rewrite YlFR];try match goal with K:_<=count_steps _|-_=>apply YlFM in K end;lia].
Qed.
Lemma YlFT:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YeOT:specs:=[(strlit "rlp_item",item_paid);(strlit "rlp_fail",fails 10)].
Lemma YlFU:@specs_ok F YeOT.
Proof. apply specs_cons;[exact YlFS|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Theorem YlFV:spec_ok(strlit "rlp_decode_fully")YlFO.
Proof.
apply(body_ok F YeOT 60 _ _ _ _ _ YlFU YlFT eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_decode_fully;open_step;unfold YeOT;look;unfold after in*;try solve[apply Hx].
all:match goal with|-context[EL ?i ?l]=>match l with context[_::_::_::?x::_]=>replace(EL i l)with x by reflexivity end end;cbn beta iota.
all:repeat split;intros;try solve[apply Hx].
all:apply Hr;lia.
Qed.
Lemma YlFW:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition going(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem YlFX:spec_ok(strlit "rlp_list_to_slices")YlFP.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)YlFW eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=YiW _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>apply YlFM in K;apply(Ye2(going n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|lia]. }
intros l u c(o&i&arr&q& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;lia].
all:match goal with|-context[going ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
  Lemma run_paid f Sp ps body sh(s t:state 64 F)vs v k(Q:panSem.v 64 ->N ->Prop):spec_ok f Sp ->FLOOKUP Yi f=Some(ps,(body,sh)) ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->(forall w,Sp vs w(fun _=>True)(fun v _ k=>Q v k)) ->evaluate(body,s)=(Some(panSem.Return v),t) ->source_work YA body s=Some k ->Q v k.
Proof.
intros Ok D M L Sh H E W.
destruct(Ok _ _ _ D s{|wm:=memory s;wg:=FLOOKUP(globals s)|}vs _ _ M(YB4 _ s)L Sh(H _)_ _ _ E ltac:(discriminate)W)as(w' &_&R);exact R.
Qed.
End Spans.
End Qdag.
Module Qdah.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ QU Qay QbM QT QN Qds Qg3 Qbx QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Q23 Qqj Qdag QaX QA0 QVD QJ QdJ2 QdJ1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlFY f:N:=match YaI YavR f with Some n=>n|None=>0 end.
Definition clear_fee:N:=Eval vm_compute in Y1k[ValWord(n2w 0);ValWord(n2w 176)].
Print clear_fee.
Definition YlFZ:N:=Eval vm_compute in YlFY(strlit "node_new_leaf").
Print YlFZ.
Definition branch_fee:N:=Eval vm_compute in clear_fee+2*YlFZ+1000.
Definition YlFa:N:=Eval vm_compute in YlFY(strlit "node_new_ext").
Definition YlFb:N:=Eval vm_compute in Y0l 64.
Print branch_fee.
Print YlFa.
Print YlFb.
Definition leaf_fee:N:=Eval vm_compute in YlFb+YkP2+branch_fee+YlFa+1000.
Print leaf_fee.
Lemma YlFc F f n:YaI YavR f=Some n ->@spec_ok F f(Ye4 n).
Proof.
intros L ps body sh D;refine(Yt8 F _ _ _ _ _ D _ _ _ _ D);exact(@YavS F _ _ _ _ _ D L).
Qed.
Section LeafPrice.
Context(F:Type).
Definition YlFd(n:N) (size:list(panSem.v 64) ->option(word 64)):spec:=fun vs w kx kr=>match size vs with|Some c=>w2n c<=64/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->kr v w' k|None=>False end.
Definition third(vs:list(panSem.v 64)):option(word 64):=match vs with[_;_;panSem.Val(Word c)]=>Some c|_=>None end.
Definition fourth(vs:list(panSem.v 64)):option(word 64):=match vs with[_;_;_;panSem.Val(Word c)]=>Some c|_=>None end.
Lemma YlFe:@spec_ok F(strlit "memeq") (YlFd YlFb third).
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:Y0l(w2n n)<=YlFb)by(change YlFb with(Y0l 64);unfold Y0l,YhwO in*;lia).
refine(YhwU F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition YlFf:specs:=[(strlit "alloc",Ye4 100);(strlit "memzero",guarded fits Y1k(fun _ _=>True))].
Definition YlFg:N:=Eval vm_compute in clear_fee+300.
Lemma YlFh v:Y1k[v;panSem.Val(Word(n2w 176))]=clear_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma YlFi v:fits[v;panSem.Val(Word(n2w 176))].
Proof. vm_compute;reflexivity. Qed.
Lemma YlFj:@spec_ok F(strlit "node_new_branch") (Ye4 YlFg).
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
refine(body_ok F YlFf 40 _ _ _ _ _ _ D eq_refl _).
{ apply specs_cons;[exact(QnR.YKj F)|apply specs_cons;[exact(YkQJ F)|apply specs_nil]]. }
intros vs w kx kr Sh[Hx Hr];destruct vs as[|? ?];[|discriminate Sh].
unfold guestFn_node_new_branch,YlFf,Ye4,guarded,priced;open_step;walk.
all:rewrite ?YlFh in*;unfold after in*;unfold YlFg,clear_fee in*.
all:first[apply YlFi|apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Definition YlFk:specs:=[(strlit "node_new_branch",Ye4 YlFg);(strlit "node_new_leaf",Ye4 YlFZ)].
Lemma YlFl:@spec_ok F(strlit "_create_branch_from_two_leaves") (Ye4 branch_fee).
Proof.
assert(D:exists ps,FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(ps,(Yh guestFn__create_branch_from_two_leaves,One)) /\ps=List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"])by(eexists;split;vm_compute;reflexivity).
destruct D as(ps&D&Eq);subst ps.
refine(body_ok F YlFk 40 _ _ _ _ _ _ D eq_refl _).
{ apply specs_cons;[exact YlFj|apply specs_cons;[|apply specs_nil]].
apply YlFc;vm_compute;reflexivity. }
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a1]|?|? ?] [|[[a2]|?|? ?] [|[[a3]|?|? ?] [|[[a4]|?|? ?] [|[[a5]|?|? ?] [|[[a6]|?|? ?] [|[[a7]|?|? ?] [|[[a8]|?|? ?] [|? ?]]]]]]]]];try discriminate Sh.
unfold guestFn__create_branch_from_two_leaves,YlFk,Ye4,priced;open_step;walk.
all:unfold after in*;unfold branch_fee,YlFg,YlFZ in*.
all:first[apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Lemma YlFm:FLOOKUP Yi(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlFn:@spec_ok F(strlit "common_prefix_length") (YlFd YkP2 fourth).
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K;rewrite YlFm in D;injection D as<- <- <-.
destruct vs as[|a[|[[al]|?|? ?] [|b[|[[bl]|?|? ?] [|? ?]]]]];try contradiction;try discriminate Sh;destruct H as(Le&Hx&Hr).
assert(Al:Ya s(strlit "al")al/\Ya s(strlit "bl")bl)by(split;unfold Ya;rewrite L;cbn[list.ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YkP1 64 s al bl M(proj1 Al) (proj2 Al)Le r t k E Nt K)as B;change(YkP0 64)with YkP2 in B.
destruct r as[[]|];try exact(Hx k B);eexists;split;[apply YB4|exact(Hr _ _ k B)].
Qed.
Definition leaf_table:specs:=[(strlit "memeq",YlFd YlFb third);(strlit "common_prefix_length",YlFd YkP2 fourth); (strlit "_create_branch_from_two_leaves",Ye4 branch_fee);(strlit "node_new_ext",Ye4 YlFa)].
Lemma YlFo:@specs_ok F leaf_table.
Proof.
apply specs_cons;[exact YlFe|apply specs_cons;[exact YlFn|apply specs_cons;[|apply specs_cons;[|apply specs_nil]]]].
- exact YlFl.
- apply YlFc;vm_compute;reflexivity.
Qed.
Definition YlFp:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n);_;_]=>w2n n<=64/\(forall k,k<=leaf_fee ->kx k) /\forall v w' k,k<=leaf_fee ->kr v w' k|_=>False end.
Lemma YlFq:@spec_ok F(strlit "_insert_into_leaf")YlFp.
Proof.
refine(body_ok F leaf_table 40 _ _ _ _ _ YlFo leaf_decl eq_refl _).
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|[[d]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
let e:=eval vm_compute in YkOs in change YkOs with e.
unfold leaf_body,guestFn__insert_into_leaf,leaf_table,YlFd,Ye4,priced,third,fourth;open_step.
walk.
all:cbn[third fourth];unfold after in*.
all:unfold leaf_fee,YlFb,YkP2,branch_fee,YlFa in*.
all:try solve[apply Hx;lia].
all:try solve[apply Hr;lia].
all:try exact Le.
all:match goal with G:(if word_cmp asm.Equal ?x ?y then _ else _)<>_|- w2n ?x<=64=>apply Ytt in G;cbn[word_cmp]in G;apply bool_decide_spec in G;rewrite G;exact Le end.
Qed.
End LeafPrice.
End Qdah.
Module Qdai.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN QQ Qds Qg3 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Q23 Qqj Qdag QNL QaX Qaf QA0 QJ QG QdJ1 Qdah.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section LeafReach.
Context(F:Type).
Theorem YlFr(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YbZ QG.entry_call start leaf_body leaf_fee.
Proof.
intros M B s r t k At Ms E Nt W.
destruct(YcFF _ _ _ leaf_body start s leaf_single_call eq_refl(proj1 M)At)as(u&args&ls&rt&Site& (_&A) & (vs&Args&Look&Tick) & ->).
destruct(YeX _ _ _ _ _ _ leaf_call_route(proj1 M)Site)as(row&Row&Path).
rest_by Path(YkOg start row M B Row)along_rest.
change(leaf_args=args)in A;subst args.
change(OPT_MMAP(eval u)[Var Local(strlit "node");Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];YkOt;Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args.
destruct(eval u(Var Local(strlit "node")))as[a|];[|discriminate Args].
destruct(eval u(Op asm.Add _))as[b|];[|discriminate Args].
destruct(eval u YkOt)as[c|]eqn:Rest;[|discriminate Args].
destruct(eval u(Var Local(strlit "vptr")))as[d|];[|discriminate Args].
destruct(eval u(Var Local(strlit "vlen")))as[e|];[|discriminate Args].
injection Args as<-;destruct(YkOu u c along_rest Rest)as(w& -> &Len).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),leaf_decl in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh.
lazymatch type of E with evaluate(_,?en)=_=>set(y:=en)in*end.
assert(Shapes:List.map snd YkOs=List.map shape_of[a;b;ValWord w;d;e]).
{ let e:=eval vm_compute in YkOs in change YkOs with e in Sh|- *.
repeat match goal with H:LIST_REL _(_::_) (_::_) |- _=>inversion H;subst;clear H end.
cbn[List.map snd];cbn in*;congruence. }
assert(In:YlFp[a;b;ValWord w;d;e] {|wm:=memory y;wg:=FLOOKUP(globals y)|} (fun j=>j<=leaf_fee) (fun _ _ j=>j<=leaf_fee)).
{ cbn[map List.map]in Shapes;unfold YlFp;split;[exact Len|split;[intros j J;exact J|intros v z j J;exact J]]. }
pose proof(YlFq F _ _ _ leaf_decl y _[a;b;ValWord w;d;e]_ _ Ms(YB4 _ y)eq_refl Shapes In r t k E Nt W)as Run.
destruct r as[[]|];try exact Run;destruct Run as(z&_&Run);exact Run.
Qed.
End LeafReach.
End Qdai.
Module Qdaj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN QQ Qbn Qds Qg3 Qbx Qa8 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Q23 Qqj Qdag QA0 QJ QG Qns QdJ1 QdJ3 Qdah Qdai Qpq QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Theorem YlFs {F}:@Yb1 F YA(Yh guestFn_node_new_branch)YlFg.
Proof.
refine(Ypa F YlFf 40 _[]_ _ _).
{ apply specs_cons;[exact(QnR.YKj F)|apply specs_cons;[exact(YkQJ F)|apply specs_nil]]. }
intros vs w L;destruct vs as[|? ?];[|discriminate L].
unfold guestFn_node_new_branch,YlFf,Ye4,guarded,priced;open_step;walk.
all:rewrite ?YlFh in*;unfold after in*;unfold YlFg,clear_fee in*.
all:first[apply YlFi|lia].
Qed.
Definition YlFt:=insert_row_table|+ (strlit "node_new_branch",YlFg).
Definition YlFu:=YaI YlFt.
Definition split_body:prog 64:=Yh guestFn__split_extension.
Definition YlFv:N:=Eval vm_compute in match normal_quote_using(fun _ _=>None)YlFu split_body with Some n=>n|None=>0 end.
Print YlFv.
Lemma split_checked:normal_quote_using(fun _ _=>None)YlFu split_body=Some YlFv.
Proof. vm_compute;reflexivity. Qed.
Lemma YlFw:exists ps,FLOOKUP Yi(strlit "node_new_branch")=Some(ps,(Yh guestFn_node_new_branch,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YlFx:exists ps,FLOOKUP Yi(strlit "_split_extension")=Some(ps,(split_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Definition short_rows:=YlFt|+ (strlit "_split_extension",YlFv) |+ (strlit "_insert_into_leaf",leaf_fee).
Definition YlFy:=YaI short_rows.
Definition YlFz:=normal_quote_using(fun _ _=>None)YlFy.
Definition last_row:=Eval vm_compute in match YlFz Ydi with Some n=>n|None=>0 end.
Print last_row.
Lemma last_row_checked:YlFz Ydi=Some last_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque insert_row_table YaI.
Section Row.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Theorem YlG0:Yhi root start YlFu.
Proof.
unfold YlFu,YlFt;destruct YlFw as(ps&D).
exact(YXE root start _ _ _ _ _ _(insert_row_env start M0 B0)D(Ydr root start _ _ YlFs)).
Qed.
Lemma YlG1 p:reached_loops root start(fun _ _=>None)p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Theorem YkUk:YbZ root start split_body YlFv.
Proof. exact(YUL root start(fun _ _=>None)YlFu YlG0 split_body YlFv(YlG1 _)split_checked). Qed.
Theorem YlG2:Yhi root start YlFy.
Proof.
unfold YlFy,short_rows;destruct YlFx as(ps&D).
refine(YXE root start _ _ _ _ _ _(YXE root start _ _ _ _ _ _ YlG0 D YkUk)leaf_decl _).
exact(YlFr F start M0 B0).
Qed.
Theorem last_row_price:YbZ root start Ydi last_row.
Proof. exact(YUL root start(fun _ _=>None)YlFy YlG2 Ydi last_row(YlG1 _)last_row_checked). Qed.
End Row.
End Qdaj.
Module Qdak.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qns QoO QaM QJ QcQ QU QoM Qjb QN.
Import Ast.
Import QT Qa3C.
Import list.
Import QgX QaP QQ Qao Qay.
Import finite_map.
Import QN QT Qns Qjb QoO Qa6O QcQ QU QbT QMo QQ QJ Qao QgX QoM QZH QaFp QaFs QaFt Qab Qay QaP.
Import FunctionalExtensionality.
Import QaKH QaG0 QaKE QaKI Qa7n QG Qbn QdKE QdJ3 QdJ1 QaR7 Qir QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydi.
  Import Qdac Qdaa Qdaj.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):YZo s u ->exists w,eval u Yd1=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yd1 Yvt eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition heap_walk(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->YlFH(YcDA u "node")) /\ forall u v,I u ->reached root start(While Yd1 Ydi)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Ydi,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:heap_walk s ->reached root start(While Yd1 Ydi)s ->mapped s ->YZo s s ->QbT.Ybq s(While Yd1 Ydi)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While Yd1 Ydi)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydi(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yd1 Ydi u w G Nz ltac:(lia))). }
refine(Qdac.priced_descent s extra 64 last_row next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yd1 Ydi a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(Ycaf start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOd start s(proj1 M0)At)as(len&L&Small).
unfold YMh at 1 in Rest;unfold YvP in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->QbT.Ybq(set_var key v s)q n) ->QbT.Ybq s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPX;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yd1 Ydi)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QbT.Ybq s(While Yd1 Ydi) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YA(While Yd1 Ydi)+(YA(While Yd1 Ydi)+last_row)*1).
{ eapply(Yos YA Yd1 Ydi(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yd1 Ydi s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbwA _ _ Rn)|exact(Bad(YcCz(dec_clock s)u Rn))]. }
change(YA(While Yd1 Ydi))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yd1 Ydi) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:heap_walk(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->QbT.Ybq s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbH5 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yd1 Ydi)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIR(While Yd1 Ydi) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:YbvR Y9A entry).
{ intros key In;cbn[Y9A List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybv6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End Qdak.
Module Qdal.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qar QgM.
Import QaX QAT Qao QbX QAr QR5 QgM QaMZ QdH QgL QaUU QaTk QbM QaL8 QaM0.
Local Opaque guestAst Yi evaluate.
Import Qac Qdaf Qdak Qar Qay Qao.
Theorem insert_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->YZ s ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ys5,s)=(None,t) ->source_work YA Ys5 s=Some k ->k<=YA Ys5+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Ys5 in change(source_work YA p s=Some k)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YB6 _ _ _ _ _ E)),Run in W.
destruct(Yaz YA pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)vp vl)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(YlFK start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YA Ys5+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YA Ys5+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdal.
Module Qdam.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU QvA QaTw Qan QaL8 QaM0 QZr QgL QaM QQ QJ QAr QG QaTk QgX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdal Qdak Qar QbM Qay Qao.
Definition arm_fee:=YA YxP+(YA Ys5+capped_insertion).
Theorem arm_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YL7 s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yni h ptr len ->len<>n2w 0 ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->YZ s ->evaluate(YxP,s)=(None,t) ->source_work YA YxP s=Some k ->k<=arm_fee.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ynk _ _ _ _ G)in Run.
rewrite YaO in W.
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(work_layer YA(source_work YA) (If guard YzH Ys5)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?YaO in W.
destruct(Yaz YA Ys5 s)as[j J].
pose proof(insert_return_price start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(Yix(YA YxP) (source_work YA Ys5 s)=Some k)in W;rewrite J in W;change(Some(YA YxP+j)=Some k)in W.
assert(Eq:YA YxP+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdam.
Module Qdan.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaB QU QvA QaTw QaM0 QZr QgL QaTl QbN QaM QQ QaUq Qaf Qwi QJ Qa1 QAr QaU3 QaU4 QKX QGF QG QaTk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdak Qar QbM Qay Qao Qdam.
Definition setter_internal_bound `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s YQ2 en/\ eval en YcGK=Some(ValWord old) /\ let row:=set_var(strlit "root")(ValWord old)en in evaluate(YxP,row)=(None,before) /\ forall j,source_work YA YxP row=Some j ->j<=arm_fee.
Theorem setter_internal_price `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YxP st ->YZ st) ->setter_internal_bound start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIr _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKi start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycgj start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Yg2 out<=w2n arr)by(unfold Yg2;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaG p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YL7(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(arm_return_price start row before h arr n old ptr len j M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKh row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End Qdan.
Module Qdao.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ QJ QG QaT Qlc QbY Qcc Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QZr.
Definition insert_mark(p:prog 64):=match p with If _ _(panLang.Call _ f _)=>bool_decide(f=strlit "_mpt_insert_node")|_=>false end.
Theorem YlG3 {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YxP u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yld insert_mark start u YxP lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdao.
Module Qdap.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU QvA QaTw QZr QgL QbN QaM QQ Qaf Qwi QJ QAr QKX QG QaTk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdak QbM Qay Qao Qdam Qak QbA QT Qdan Q0k Qac.
Definition nibble_body:=Yh guestFn_mpt_nibble_key.
Definition setter_fee(a:N):=YA setter_body+(a+(YA YQ2+(1+(arm_fee+32)))).
Lemma root_work {F}(en before:state 64 F)old k:eval en YcGK=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in evaluate(YxP,row)=(None,before) -> (forall j,source_work YA YxP row=Some j ->j<=arm_fee) ->source_work YA YQ2 en=Some k ->k<=YA YQ2+(1+(arm_fee+32)).
Proof.
intros Read row Step Price W.
change(source_work YA(Dec(strlit "root")One YcGK(Seq YxP YcIn))en=Some k)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(Yix(YA YQ2)(work_layer YA(source_work YA)(Seq YxP YcIn)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?YaO in W.
destruct(Yaz YA YxP row)as[j J].
destruct(Yaz YA YcIn before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcIn in change(source_work YA p before=Some b)in B.
rewrite YaO in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer Yix Yn4 YyZ option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YA YQ2+(1+(j+b)))=Some k)in W.
assert(Eq:YA YQ2+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition setter_returns_at `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YA setter_body s=Some k ->k<=setter_fee a.
Lemma price_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->setter_internal_bound start ->YbZ QG.entry_call start nibble_body a ->setter_returns_at start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YA p s=Some k)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(nibble_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(Yaz YA nibble_body y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(Yaz YA YQ2 mid)as[b B].
pose proof(root_work mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(Yix(YA setter_body)(Yn4(Some j)(source_work YA YQ2 mid))=Some k)in W.
rewrite B in W;change(Some(YA setter_body+(j+b))=Some k)in W.
assert(Eq:YA setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
- change(Some(YA setter_body+(j+0))=Some k)in W.
assert(Eq:YA setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
Qed.
End Qdap.
Module Qdaq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Q23 Qqj Qdag.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section KeyPrice.
Context(F:Type).
Definition short_hash:N:=Eval vm_compute in sharp_steps 32.
Definition YlG4:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=short_hash ->kx k) /\forall v w' k,k<=short_hash ->kr v w' k|_=>False end.
Lemma YlG5:@spec_ok F(strlit "keccak256")YlG4.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:sharp_price[a;panSem.Val(Word n);c]<=short_hash).
{ change short_hash with(sharp_steps 32);unfold sharp_price,sharp_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.Div0.div_le_mono,Le. }
refine(keccak_spec F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition YlG6:specs:=[(strlit "keccak256",YlG4);(strlit "key_to_nibbles",YlBH);(strlit "alloc",Ye4 100)].
Definition key_fee:N:=Eval vm_compute in short_hash+YlBG+300.
Definition YlG7:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>w2n n<=32/\(forall k,k<=key_fee ->kx k) /\forall v w' k,k<=key_fee ->kr v w' k|_=>False end.
Lemma YlG8:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma key_ok:@spec_ok F(strlit "mpt_nibble_key")YlG7.
Proof.
refine(body_ok F YlG6 40 _ _ _ _ _ _ YlG8 eq_refl _).
{ apply specs_cons;[exact YlG5|apply specs_cons;[exact(nib_ok F)|apply specs_cons;[exact(QnR.YKj F)|apply specs_nil]]]. }
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_mpt_nibble_key,YlG6,YlG4,YlBH,Ye4;open_step;walk.
all:unfold after in*;try(split;[first[exact Le|vm_compute;discriminate]|]).
all:try solve[first[apply Hx|apply Hr];unfold key_fee,short_hash,YlBG in*;lia].
all:first[exact Le|vm_compute;discriminate].
Qed.
Theorem YlG9(s t:state 64 F)r k a b n:mapped s ->locals s=FEMPTY|++list.ZIP(List.map fst[(strlit "m",One);(strlit "key",One);(strlit "klen",One)],[ValWord a;ValWord b;ValWord n]) ->w2n n<=32 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_mpt_nibble_key)s=Some k ->k<=key_fee.
Proof.
intros M L Le E Nt W.
pose proof(key_ok _ _ _ YlG8 s _[ValWord a;ValWord b;ValWord n](fun k=>k<=key_fee)(fun _ _ k=>k<=key_fee)M(YB4 _ s)L eq_refl(conj Le(conj(fun k K=>K)(fun _ _ k K=>K)))r t k E Nt W)as R.
destruct r as[[]|];try exact R;destruct R as(? &_&R);exact R.
Qed.
End KeyPrice.
End Qdaq.
Module Qdar.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition item_split:spec:=fun vs w kx kr=>(forall k,k<=item_cost ->kx k) /\ forall a b c d w' k,k<=item_cost ->(a=n2w 1 \/k<=1500) ->kr(panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d])w' k.
Lemma item_decl:Yky(strlit "rlp_item") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item)quad.
Proof. look_up. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_split_ok F:@spec_ok F(strlit "rlp_item")item_split.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[apply Hx;unfold item_cost,count_steps,count_base in*;lia].
all:try solve[apply Hr;[unfold item_cost,count_steps,count_base in*;lia|first[left;reflexivity|right;lia]]].
all:tests;numbers;lia.
Qed.
Local Transparent Yi guestAst.
Lemma fixed_item_decl:Yky(strlit "tx_fixed_bytes") [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One.
Proof. look_up. Qed.
Lemma scalar_item_decl:Yky(strlit "tx_scalar_item") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma list_item_decl:Yky(strlit "tx_list_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma scalar_word_decl:Yky(strlit "tx_scalar_word") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One.
Proof. look_up. Qed.
Lemma scalar_wide_decl:Yky(strlit "tx_scalar_u256") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
  Definition slot_read(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word arr)::panSem.Val(Word i)::_=>ordinaryDomain(arr+i*n2w 16)%w/\ordinaryDomain(arr+(i*n2w 16+n2w 8))%w|_=>False end.
Definition field(dear cheap:N) (P:panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall v w' k,k<=cheap ->slot_read vs ->P v ->kr v w' k.
Definition field_cost:N:=item_cost+20000.
Definition item_specs:specs:=[(strlit "rlp_item",item_split)].
Lemma item_specs_ok F:@specs_ok F item_specs.
Proof. apply specs_cons;[apply item_split_ok|apply specs_nil]. Qed.
Ltac field_pay Hx Hr:=unfold after,field_cost in*;first[apply Hx;lia|apply Hr;[lia|first[assumption|split;assumption]|first[exact I|idtac]]].
Ltac iwalk:=repeat first[progress lwalk|progress unfold item_split,field].
Lemma kind_cheap(a:word 64)k:(a=n2w 1 \/k<=1500) ->(if word_cmp NotEqual a(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->k<=1500.
Proof. intros[->|L]H;[vm_compute in H;discriminate H|exact L]. Qed.
Ltac kinds:=repeat match goal with H:?a=n2w 1 \/_,G:(if word_cmp NotEqual ?a(n2w 0)then _ else _)=n2w 0|- _=>pose proof(kind_cheap _ _ H G);clear H end.
Theorem fixed_item_ok F:@spec_ok F(strlit "tx_fixed_bytes") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)fixed_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_fixed_bytes,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem list_item_ok F:@spec_ok F(strlit "tx_list_item") (field field_cost field_cost(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)list_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
iwalk;field_pay Hx Hr.
Qed.
Definition scalar_field(dear cheap:N):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall p n w' k,k<=cheap ->slot_read vs ->kr(panSem.RStruct[ValWord p;ValWord n])w' k.
Theorem scalar_item_ok F:@spec_ok F(strlit "tx_scalar_item") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_item,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "tx_scalar_item",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YST(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YhxN|apply specs_nil]]. Qed.
Theorem scalar_wide_ok F:@spec_ok F(strlit "tx_scalar_u256") (field field_cost 12000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_wide_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YST]in*;field_pay Hx Hr.
Qed.
Theorem scalar_word_ok F:@spec_ok F(strlit "tx_scalar_word") (field field_cost 5000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_word_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field];try solve[field_pay Hx Hr].
match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(m:=w2n n)in*;clearbody m;rename H into M8 end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "j") (strlit "v")m 60 4000))end.
{ exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,field_cost in*;lia|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[field_pay Hx Hr].
exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
- lwalk;field_pay Hx Hr.
Qed.
End Qdar.
Module Qdas.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QdJL QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma slices_decl:Yky(strlit "rlp_list_to_slices") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_to_slices) (Comb[One;One]).
Proof. look_up. Qed.
Lemma hashes_decl:Yky(strlit "decode_blob_hashes") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_blob_hashes) (Comb[One;One]).
Proof. look_up. Qed.
Lemma access_decl:Yky(strlit "decode_access_list") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_access_list) (Comb[One;One]).
Proof. look_up. Qed.
Lemma authorizations_decl:Yky(strlit "decode_authorizations") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_authorizations) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition walk_state(E:env)x p c a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(16*i) /\l=upd x(ValWord(n2w i))E/\a<=a0+c*i.
Definition slots_most:N:=1944059872.
Lemma few_slots p i:inside p(16*i) ->i+1<slots_most.
Proof. intro In;pose proof(Y3t _ _ In)as Top;unfold YgD,slots_most in*;lia. Qed.
Lemma pair_words(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Ltac pairs:=match goal with H:shape_of ?v=Comb[One;One] |- _=>let E:=fresh "E" in destruct(pair_words v H)as(? & ? &E);first[is_var v;subst v|injection E as E;subst];clear H;cbv iota beta end.
Definition copy_most:N:=Eval vm_compute in copy_price[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 32)].
Ltac short_copy:=match goal with H:_<=copy_price ?v|- _=>closed_last v;change(copy_price v)with copy_most in H end.
Definition list_specs:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_list_to_slices",Ye4 slices_cost);(strlit "alloc",Ye4 84);(strlit "memcpy",guarded fits copy_price YkQF); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_list_item",field field_cost field_cost(fun _=>True)); (strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
apply specs_cons;[apply item_split_ok|].
apply specs_cons;[exact(Yt8 F _ _ _ _ _ slices_decl(slices_price F))|].
apply specs_cons;[apply(QA0.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQI|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply list_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]]].
Qed.
Ltac mwalk:=repeat first[pairs|progress iwalk|open_guard|settle|short_copy].
Ltac take Hx:=apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx|reduce;split;intro G].
Ltac walk_array name i c:=match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(name,panSem.RStruct[panSem.Val(Word ?x);_])]=>apply(Ye2(walk_state E i x c a));[exists 0;split;[left;reflexivity|split;[reflexivity|lia]]|]end end.
Ltac next_element In i:=exists(i+1);split;[first[match goal with S:slot_read(panSem.Val(Word ?x)::panSem.Val(Word(n2w i))::_) |- inside ?x _=>exact(next_slice x i In(proj1 S) (proj2 S))end|match goal with A:ordinaryDomain(?x+n2w i*n2w 16)%w,B:ordinaryDomain(?x+(n2w i*n2w 16+n2w 8))%w|- inside ?x _=>exact(next_slice x i In A B)end] |split;[rewrite(plus_one i);reflexivity|]].
Local Opaque item_cost slices_cost.
Definition hash_step:N:=2600+copy_most.
Definition hashes_price:N:=slices_cost+field_cost+3000+hash_step*slots_most.
Theorem hashes_work F:@Yb1 F YA(Yh guestFn_decode_blob_hashes)hashes_price.
Proof.
refine(Ypa F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=hashes_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=hashes_price).
assert(Hx:forall k,k<=hashes_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=hashes_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=hashes_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_blob_hashes,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,hashes_price in*;lia).
walk_array(strlit "lst") (strlit "i")hash_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+hash_step<=slices_cost+1000+hash_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,hashes_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,hashes_price,hash_step in*;lia).
all:try(apply Hr;unfold after,hashes_price,hash_step in*;lia).
next_element In i;unfold after,hash_step in*;lia.
Qed.
Definition record_step:N:=item_cost+2*slices_cost+2*field_cost+10000+hash_step*slots_most.
Definition records_price:N:=slices_cost+3000+record_step*slots_most.
Theorem records_work F:@Yb1 F YA(Yh guestFn_decode_access_list)records_price.
Proof.
refine(Ypa F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=records_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=records_price).
assert(Hx:forall k,k<=records_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=records_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=records_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_access_list,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,records_price in*;lia).
walk_array(strlit "lst") (strlit "i")record_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+record_step<=slices_cost+1000+record_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,records_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,field_cost in*;lia).
all:try(apply Hr;unfold after,records_price,record_step in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=b+item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l u' e(j&In' & -> &Pay');clear G;pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=b+item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,records_price,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,hash_step in*;lia).
1:{ next_element In' j;unfold after,hash_step in*;lia. }
next_element In i;unfold after,record_step,hash_step in*;lia.
Qed.
Definition grant_step:N:=item_cost+slices_cost+field_cost+60000.
Definition grants_price:N:=slices_cost+3000+grant_step*slots_most.
Theorem grants_work F:@Yb1 F YA(Yh guestFn_decode_authorizations)grants_price.
Proof.
refine(Ypa F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grants_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=grants_price).
assert(Hx:forall k,k<=grants_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=grants_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grants_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_authorizations,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,grants_price in*;lia).
walk_array(strlit "lst") (strlit "i")grant_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+grant_step<=slices_cost+1000+grant_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,grants_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,grants_price,grant_step,field_cost in*;lia).
all:try(apply Hr;unfold after,grants_price,grant_step in*;lia).
all:next_element In i;unfold after,grant_step in*;lia.
Qed.
End Qdas.
Module MappedSelectedCopy.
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
Import QAh QaN QbH.
Import asm.
Import Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QbX QQc QaC QZ QeM Qap QxP Qak QCu Qhw Qaj QbP.
Import list.
Import QQ QIs QSl QbQ Qcs QtL Qc8 QGD Qgf QVW QjO QF7 QdP Qbs QY Qa3 Qvm Qdz QbS QRm Qt4 QkJ Qgl Qaj Qab QaC.
Import QaV Qcu Qag QbI Qwl QcI Qkz.
Import Qa9C QpC FrameIterationWork Qbc QaF.
Import Qa9D QDZ.
Import Qbo QGV Qa9F Qa9G Qa9H Q6z Qft Qa9I Qa2 Qiu Qge Qcf Que Qc9 QjK Qea Qbr Qap QaK Qam QbJ.
Import lemmas.
Import Qr7 Qfe Qbe Qakr Qa3C Qdd QmZ QzB QaY QaC Qao Qay QbM QBT QbT Qix QAY.
Lemma normal_bind_grades {F} name sh f es p(s t:state 64 F)k:evaluate(DecCall name sh f es p,s)=(None,t) ->source_work YA(DecCall name sh f es p)s=Some k ->exists vs b ls rt val z u i j,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YA b(set_locals ls(dec_clock s))=Some i/\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ source_work YA p(set_var name val(set_locals(locals s)z))=Some j/\ k=YA(DecCall name sh f es p)+(i+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r as[| | | |val| |]|];try discriminate E.
destruct(_&&_)%bool;try discriminate E;destruct(evaluate(p,_))as[o u]eqn:P in E;injection E as ->End.
destruct(Yaz YA b(set_locals ls(dec_clock s)))as(i&I).
destruct(Yaz YA p(set_var name val(set_locals(locals s)z)))as(j&J).
rewrite I,J in W;injection W as<-;exists vs,b,ls,rt,val,z,u,i,j;repeat split;assumption.
Qed.
Import Qlx QaA Qal6 QaDI QU4 Q9q Qdd.
Import Parameters.
Local Opaque Yi evaluate.
End MappedSelectedCopy.
Module Qdat.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdas QJ Qcg.
  Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).
Local Opaque item_cost slices_cost.
  Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Theorem record_work F:@Yb1 F YA records_round record_step.
Proof.
refine(Ypa F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=record_step).
assert(Hx:forall k,k<=record_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=record_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=record_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,record_step,field_cost in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,record_step,hash_step in*;lia).
next_element In' j;unfold after,hash_step in*;lia.
Qed.
Theorem grant_work F:@Yb1 F YA grants_round grant_step.
Proof.
refine(Ypa F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grant_step).
assert(Hx:forall k,k<=grant_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grant_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=grant_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,grant_step,field_cost in*;lia).
Qed.
  End Qdat.
Module Qdau.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab Qaw Qcy Qb6 Qai QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcn QcR Q7t.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qad Qcc Qar Qcz Qcg QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB Qa4x.
  Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Theorem hashes_heap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YAb u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yld hashes_mark start u YAb 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
unfold Qcz.room,Qet.YoG;rewrite Ph;cbn[ValWord];change(w2n Qad.Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n h)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:YjL YAb hashes_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(YkUs _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
End Qdau.
Module Qdav.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qar QgM.
Import QaX QAT Qao QbX QAr QR5 QgM QaMZ QdH QgL QaUU QaTk QbM QaL8 QaM0.
Local Opaque guestAst Yi evaluate.
Import Qac Qdaf Qdad Qar Qay Qao.
Theorem insert_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->YZ s ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ys5,s)=(None,t) ->source_work YA Ys5 s=Some k ->k<=YA Ys5+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Ys5 in change(source_work YA p s=Some k)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YB6 _ _ _ _ _ E)),Run in W.
destruct(Yaz YA pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)vp vl)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(YlFK start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YA Ys5+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YA Ys5+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdav.
Module Qdaw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU QvA QaTw Qan QaL8 QaM0 QZr QgL QaM QQ QJ QAr QG QaTk QgX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdav Qdad Qar QbM Qay Qao.
Definition arm_fee:=YA YxP+(YA Ys5+capped_insertion).
Theorem arm_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YL7 s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yni h ptr len ->len<>n2w 0 ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->YZ s ->evaluate(YxP,s)=(None,t) ->source_work YA YxP s=Some k ->k<=arm_fee.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ynk _ _ _ _ G)in Run.
rewrite YaO in W.
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(work_layer YA(source_work YA) (If guard YzH Ys5)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?YaO in W.
destruct(Yaz YA Ys5 s)as[j J].
pose proof(insert_return_price start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(Yix(YA YxP) (source_work YA Ys5 s)=Some k)in W;rewrite J in W;change(Some(YA YxP+j)=Some k)in W.
assert(Eq:YA YxP+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdaw.
Module Qdax.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaB QU QvA QaTw QaM0 QZr QgL QaTl QbN QaM QQ QaUq Qaf Qwi QJ Qa1 QAr QaU3 QaU4 QKX QGF QG QaTk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdad Qar QbM Qay Qao Qdaw.
Definition setter_internal_bound `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s YQ2 en/\ eval en YcGK=Some(ValWord old) /\ let row:=set_var(strlit "root")(ValWord old)en in evaluate(YxP,row)=(None,before) /\ forall j,source_work YA YxP row=Some j ->j<=arm_fee.
Theorem setter_internal_price `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YxP st ->YZ st) ->setter_internal_bound start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIr _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKi start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycgj start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Yg2 out<=w2n arr)by(unfold Yg2;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaG p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YL7(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(arm_return_price start row before h arr n old ptr len j M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKh row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End Qdax.
Module Qday.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU QvA QaTw QZr QgL QbN QaM QQ Qaf Qwi QJ QAr QKX QG QaTk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdad QbM Qay Qao Qdaw Qak QbA QT Qdax Q0k Qac.
Definition nibble_body:=Yh guestFn_mpt_nibble_key.
Definition setter_fee(a:N):=YA setter_body+(a+(YA YQ2+(1+(arm_fee+32)))).
Lemma root_work {F}(en before:state 64 F)old k:eval en YcGK=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in evaluate(YxP,row)=(None,before) -> (forall j,source_work YA YxP row=Some j ->j<=arm_fee) ->source_work YA YQ2 en=Some k ->k<=YA YQ2+(1+(arm_fee+32)).
Proof.
intros Read row Step Price W.
change(source_work YA(Dec(strlit "root")One YcGK(Seq YxP YcIn))en=Some k)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(Yix(YA YQ2)(work_layer YA(source_work YA)(Seq YxP YcIn)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?YaO in W.
destruct(Yaz YA YxP row)as[j J].
destruct(Yaz YA YcIn before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcIn in change(source_work YA p before=Some b)in B.
rewrite YaO in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer Yix Yn4 YyZ option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YA YQ2+(1+(j+b)))=Some k)in W.
assert(Eq:YA YQ2+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition setter_returns_at `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YA setter_body s=Some k ->k<=setter_fee a.
Lemma price_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->setter_internal_bound start ->YbZ QG.entry_call start nibble_body a ->setter_returns_at start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YA p s=Some k)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(nibble_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(Yaz YA nibble_body y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(Yaz YA YQ2 mid)as[b B].
pose proof(root_work mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(Yix(YA setter_body)(Yn4(Some j)(source_work YA YQ2 mid))=Some k)in W.
rewrite B in W;change(Some(YA setter_body+(j+b))=Some k)in W.
assert(Eq:YA setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
- change(Some(YA setter_body+(j+0))=Some k)in W.
assert(Eq:YA setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
Qed.
End Qday.
Module Qdaz.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW8 QdZA Qdat Qjy QdW9 Qcz Qcg Q23 QNL Qaq QJ Qfl.
Import QdWV Qcz Qcg QaL3 QaX Qrl Qds Qdag QaW QcT Qdk Qday Qdaq QbN QvA Qav QNL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation root:=QG.entry_call.
Definition callers(marker:prog 64 ->bool)f sites:=YBi marker Ymx(fun n=>bool_decide(n=f)) /\ excludes_site(Yiw marker Ymx)(fun _=>true)root=true/\ marker root=false/\Ye1(invokes_name f)root=sites.
Lemma guest_callers {F} marker f sites body(start en:state 64 F):callers marker f sites ->marker body=true ->code start=Yi ->reached root start body en ->exists site caller args ls rt,List.In site sites/\reached root start site caller/\YJ site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Ygm _ _ _ D Parents root start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc7 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;eauto 12.
Qed.
Definition YlGA(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)(DecCall k _ g _ _)=>bool_decide(f=strlit "keccak256")&&bool_decide(k=strlit "nb2")&&bool_decide(g=strlit "alloc")|_=>false end.
Definition get_mark(p:prog 64):=match p with DecCall k _ f _(DecCall m _ g _ _)=>bool_decide(k=strlit "mark")&&bool_decide(f=strlit "heap_mark")&&bool_decide(m=strlit "nk")&&bool_decide(g=strlit "mpt_nibble_key")|_=>false end.
Definition set_mark(p:prog 64):=match p with DecCall k _ f _(Dec r _ _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(r=strlit "root")|_=>false end.
Definition YqM:=Yh guestFn_mpt_get.
Definition YlGB(p:prog 64):=match p with DecCall k _ f _(DecCall _ _ g _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(g=strlit "trie_walk")|_=>false end.
Definition get_site:=match YqM with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition set_sites:=Eval vm_compute in Ye1(invokes_name(strlit "mpt_set"))root.
Definition short_site(p:prog 64):Prop:=match p with panLang.Call _ _(_::_::Const c::_)=>w2n c<=32|_=>p=indexed_set_call end.
Example nibble_callers:callers YlGA(strlit "mpt_nibble_key")[get_site;setter_body] /\YlGA nibble_body=true.
Proof. Local Transparent Yi guestAst. vm_compute;repeat split;reflexivity. Qed.
Example get_callers:callers get_mark(strlit "mpt_get")[] /\get_mark YqM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_callers:callers set_mark(strlit "mpt_set")set_sites/\set_mark setter_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sites_short:List.Forall short_site set_sites.
Proof. unfold set_sites;repeat constructor;try(vm_compute;discriminate);vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Example get_route:unique_route[binding_tail]YlGB YqM get_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlGC {F}(start s:state 64 F):code start=Yi ->~reached root start get_site s.
Proof.
intros C At;destruct(YeX _ _ _ _ _ _ get_route C At)as(en&R&_).
destruct(guest_callers _ _ _ _ _ _(proj1 get_callers)(proj2 get_callers)C R)as(? & ? & ? & ? & ? & [] &_).
Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma YlGD:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yh guestFn_rlp_encode_word,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlGE:exists ps rt,FLOOKUP Yi(strlit "mpt_set")=Some(ps,(setter_body,rt)) /\List.map fst ps=List.map strlit["m";"key";"klen";"vptr";"vlen"].
Proof. do 2 eexists;split;vm_compute;reflexivity. Qed.
Lemma YlGF {F}(start s:state 64 F):mapped start ->reached root start indexed_set_call s ->exists n,Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(YeX _ _ _ _ _ _ index_encoder_path(proj1 M)At)as(row&Seen&Path).
destruct Path as(b&en& [= <-] &Bind&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
pose proof(path_mapped _ _ _ _ M Seen)as Mr.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(proj1 Mr)Bind)as(body&ls&rt&val&z& (vs&Args&Look&Tick) &Run& ->).
rewrite(proj1 Mr)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ YlGD Look)as(-> &Els&Sh).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yaz YA(Yh guestFn_rlp_encode_word)en)as[k W]end.
assert(Ret:YFX 1 9 val).
{ refine(run_paid F _ _ _ _ _ _ z vs val k(fun v _=>YFX 1 9 v)(Yhx4 F)YlGD _ _ _ _ Run W);[exact Mr|exact Els|exact Sh|].
intros w;split;[intros;exact Logic.I|intros v w' j _ P;exact(proj2 P)]. }
destruct val as[[c]|?|? ?];try contradiction;exists c;split;[|destruct Ret;lia].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YlGG {F}(start s:state 64 F):mapped start ->reached root start setter_body s ->exists a b n,Ya s(strlit "m")a/\Ya s(strlit "key")b/\Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(guest_callers _ _ _ _ _ _(proj1 set_callers)(proj2 set_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
pose proof(path_mapped _ _ _ _ M Rc)as Mc;pose proof(proj1(List.Forall_forall _ _)sites_short _ In)as Short.
assert(Val:exists n,List.nth_error vs 2=Some(ValWord n) /\w2n n<=32).
{ unfold short_site in Short.
assert(Fix:(exists x y e l,args=x::y::Const e::l/\w2n e<=32) \/(site=indexed_set_call/\args=YcIa)).
{ clear Short;unfold set_sites in In;cbn[List.In]in In.
repeat match type of In with _ \/_=>destruct In as[In|In]end;try contradiction;subst site;cbn[YJ]in Call;destruct Call as[_<-];first[left;do 4 eexists;split;[reflexivity|vm_compute;discriminate]|right;split;vm_compute;reflexivity]. }
destruct Fix as[(x&y&e&l& -> &Le)|(-> & ->)].
- cbn[extra.OPT_MMAP]in Args;destruct(eval c x);[|discriminate Args];destruct(eval c y);[|discriminate Args];cbn[eval]in Args;destruct(extra.OPT_MMAP(eval c)l);[|discriminate Args].
injection Args as<-;exists e;split;[reflexivity|exact Le].
- destruct(YlGF start c M Rc)as(n&Kn&Le);exists n;split;[|exact Le].
let a:=eval hnf in YcIa in change(extra.OPT_MMAP(eval c)a=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;repeat(match type of Args with context[eval c ?e]=>lazymatch e with Var Local _=>idtac|Var Global _=>idtac|_=>idtac end;destruct(eval c e)eqn:?;[|discriminate Args]end).
injection Args as<-;cbn[List.nth_error];match goal with H:eval c(Var Local(strlit "klen"))=_|-_=>cbn[eval]in H;unfold Ya in Kn;rewrite Kn in H;symmetry;exact H end. }
destruct YlGE as(ps&r0&D&Names).
rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ D Look)as(_&Els&Sh).
rewrite Names in Els;destruct Val as(n&Vn&Le).
assert(Ps:List.map snd ps=[One;One;One;One;One]).
{ clear -D;assert(E:FLOOKUP Yi(strlit "mpt_set")=Some(List.map(fun k=>(strlit k,One))["m";"key";"klen";"vptr";"vlen"],(setter_body,One)))by(vm_compute;reflexivity).
rewrite E in D;injection D as<- _;reflexivity. }
rewrite Ps in Sh;destruct vs as[|v1[|v2[|v3[|v4[|v5[|? ?]]]]]];try discriminate Sh.
cbn[List.nth_error]in Vn;injection Vn as ->;cbn[List.map]in Sh;injection Sh as S1 S2 _ _.
destruct v1 as[[a]|?|? ?];try discriminate S1;destruct v2 as[[b]|?|? ?];try discriminate S2.
exists a,b,n;unfold Ya;cbn[set_locals locals];rewrite Els;split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Le]]].
Qed.
Theorem YlGH {F}(start:state 64 F):mapped start ->YbZ root start nibble_body key_fee.
Proof.
intros M en r t k At Me E Nt W.
destruct(guest_callers _ _ _ _ _ _(proj1 nibble_callers)(proj2 nibble_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
destruct In as[<-|[<-|[]]];[exfalso;exact(YlGC start c(proj1 M)Rc)|].
destruct(YlGG start c M Rc)as(a&b&n&A1&A2&A3&Le).
let p:=eval hnf in setter_body in change(YJ p(strlit "mpt_nibble_key")args)in Call.
destruct Call as[_<-];unfold Ya in*;cbn[extra.OPT_MMAP eval]in Args;rewrite A1,A2,A3 in Args;injection Args as<-.
pose proof(path_mapped _ _ _ _ M Rc)as Mc;rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _(YlG8)Look)as(_&Els&_).
exact(YlG9 F _ t r k a b n Me Els Le E Nt W).
Qed.
End Qdaz.
Module Qdb0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY QJ Qhj Qcl Qcn Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw Qcy Qb6 QcR QdaY QdaZ Qdan Qdao Qdap QaTw.
  Definition nibble_price:N:=Eval vm_compute in Qdaq.key_fee.
Theorem nibble_budget:YjL(Yh guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(Ya8 _ _ _ Ycn).
intros input ctxt s0 k Facts;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(Qdaz.YlGH _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in setter_fee nibble_price.
Print indexed_fee.
Theorem covered_setter_returns:covered_starts(fun _ _ s0 k=> @setter_returns_at Ycgd _(set_clock k s0)nibble_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
refine(price_setter _ _ M(setter_internal_price _ M B _)Nib).
intros st At;exact(YlG3 _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End Qdb0.
Module Qdb1.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ QgM QoR QbM Qa6P Qe4 Qcn QhS Qfl QdKF QdKK QeC.
Open Scope N_scope.
Import Qwh.
Definition small_table:=(strlit "mpt_nibble_key",Qdb0.nibble_price)::(QdZf.trie_tops++QdZf.trie_layers).
Definition set_price:N:=Eval vm_compute in match Ym4(over small_table)2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Lemma short_keys_ok:YYE small_table.
Proof. refine(YL3 _ _ _ _ _ _ QdZf.trie_env_covered _ Qdb0.nibble_budget). vm_compute;reflexivity. Qed.
Definition top:=[(strlit "mpt_set",set_price)].
Lemma check:layered top small_table=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sharp_set:YjL YkKb set_price.
Proof.
refine(Ya8 _ _ _(Ykam _ short_keys_ok _ check)).
intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb27 eq_refl).
Qed.
End Qdb1.
Module Qdb2.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QxJ Qj2 Qyl QaP QbM.
Import Qys Qzl QJ QyO Qzt QcR Qwh Qzw QdZI Qcg QdYT QdZJ QdYu QdYy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcR QdZN.
Theorem covered_pool_counts:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->YUS replay en QdZO.YlCx).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA YkLD)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(QdZO.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.
Definition sharper:=(strlit "htab_set",QdVR.YJ9)::(strlit "mpt_set",Qdb1.set_price)::(strlit "mpt_root",QdZf.root_price)::cached.
Lemma YlGI:YYE sharper.
Proof.
refine(YL3 _ _ _ _ _ _ _ QdXh.set_declared _).
2:{ unfold YjL,covered_starts;intros;apply Ydr,QdVR.YWs. }
refine(YL3 _ _ _ _ _ _ _ _ Qdb1.sharp_set).
2:{ vm_compute;reflexivity. }
refine(YL3 _ _ _ _ _ _ cached_prices_ok _ QdZf.sharp_root).
vm_compute;reflexivity.
Qed.
Definition frost_witness:=QdZE.from_base.
Definition state_at n:=low_root_calc n QdZO.YlCx rate root_paid(over sharper)frost_witness.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdb2.
Module Qdb3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN QQ.
Open Scope N_scope.
Import QJ.
  Definition ends(r:option(panSem.result 64)):bool:=match r with None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Definition pair_price:=(option N*N)%type.
Definition within(v:pair_price)(r:option(panSem.result 64))k:Prop:=if ends r then match fst v with Some n=>k<=n|None=>False end else k<=snd v.
Definition pair_at {F}(s:state 64 F)p v:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->within v r k.
  Definition pair_budget {F}(valid:prog 64 ->state 64 F ->Prop)p v:=forall s:state 64 F,valid p s ->mapped s ->pair_at s p v.
Definition YlGJ {F}(valid:prog 64 ->state 64 F ->Prop):=forall p s q u,mapped s ->valid p s ->child_run p s q u ->valid q u.
Definition pay n(v:pair_price):pair_price:=(option_map(N.add n)(fst v),n+snd v).
Definition follow(v w:pair_price):pair_price:=match fst v with|Some n=>(option_map(N.add n)(fst w),N.max(snd v)(n+snd w))|None=>(None,snd v)end.
  Fixpoint no_exit(p:prog 64):bool:=match p with|Seq a b|If _ a b=>no_exit a&&no_exit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_exit b|panLang.Return _|panLang.Break|panLang.Continue|While _ _|panLang.Call None _ _=>false|_=>true end.
Definition after(quiet:bool)(v w:pair_price):pair_price:=let o:=follow v w in(match fst o with Some n=>Some n|None=>if quiet then None else fst v end,snd o).
Definition choose(v w:pair_price):pair_price:=(match fst v,fst w with Some a,Some b=>Some(N.max a b)|Some a,None=>Some a|None,o=>o end,N.max(snd v)(snd w)).
  Definition settle(v:pair_price):pair_price:=(fst v,N.max(snd v)(match fst v with Some n=>n|None=>0 end)).
Definition caught(v w:pair_price):pair_price:=choose(settle v)(option_map(N.add(snd v))(fst w),snd v+snd w).
Definition YlGK {A B D}(f:A ->B ->D)(a:option A)(b:option B):option D:=match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.
Section Quote.
Variable marks:prog 64 ->option pair_price.
Variable callee:mlstring ->option pair_price.
Fixpoint pair_quote(p:prog 64):option pair_price:=match marks p with Some v=>Some v|None=>option_map(pay(YA p))(match p with|Dec _ _ _ b=>pair_quote b|Seq a b=>YlGK(after(no_exit a))(pair_quote a)(pair_quote b) |If _ a b=>YlGK choose(pair_quote a)(pair_quote b) |DecCall _ _ f _ b=>YlGK(fun v w=>follow(settle v)w)(callee f)(pair_quote b) |panLang.Call(Some(_,Some(_,(_,b))))f _=>YlGK caught(callee f)(pair_quote b) |panLang.Call _ f _=>option_map settle(callee f) |While _ _=>None|Raise _ _=>Some(None,0) |_=>Some(Some 0,0)end)end.
Fixpoint pair_checks {F}(valid:prog 64 ->state 64 F ->Prop)(p:prog 64):Prop:=match marks p with Some v=>pair_budget valid p v|None=>match p with|Seq a b|If _ a b=>pair_checks valid a/\pair_checks valid b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>pair_checks valid b|_=>True end end.
End Quote.
Definition pair_env {F}(valid:prog 64 ->state 64 F ->Prop)(callee:mlstring ->option pair_price):=forall name args p sh v,FLOOKUP Yi name=Some(args,(p,sh)) ->callee name=Some v ->pair_budget valid p v.
Lemma YlGL n v r k:within v r k ->within(pay n v)r(n+k).
Proof. unfold within,pay;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YlGM v w r k:ends r=false ->within v r k ->within(follow v w)r k.
Proof. unfold within,follow;intros ->;destruct(fst v);cbn;lia. Qed.
Lemma YlGN v w r0 r j h:ends r0=true ->within v r0 j ->within w r h ->within(follow v w)r(j+h).
Proof. unfold within,follow;intros ->;destruct(fst v);[|intros[]];destruct(ends r),(fst w);cbn;lia. Qed.
Lemma YlGO q v w r k:within(follow v w)r k ->within(after q v w)r k.
Proof. unfold within,after;destruct(ends r),(fst(follow v w));cbn;tauto. Qed.
Lemma YlGP v w r k:ends r=true ->within v r k ->within(after false v w)r k.
Proof. unfold within,after,follow;intros ->;destruct(fst v),(fst w);cbn;try lia;tauto. Qed.
Lemma YlGQ v w r k:within v r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YlGR v w r k:within w r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YlGS v r k:within v r k ->within(settle v)r k.
Proof. unfold within,settle;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YlGT v r0 r k:within v r0 k ->ends r=false ->within(settle v)r k.
Proof. unfold within,settle;intros H ->;revert H;destruct(ends r0),(fst v);cbn;lia. Qed.
Lemma YlGU v r0 r k:within v r0 k ->ends r0=true ->ends r=true ->within(settle v)r k.
Proof. unfold within,settle;intros H E1 E2;rewrite E1 in H;rewrite E2;exact H. Qed.
Lemma YlGV v w r k:within(settle v)r k ->within(caught v w)r k.
Proof. exact(YlGQ _ _ r k). Qed.
Lemma YlGW v w r0 r j h:ends r0=false ->within v r0 j ->within w r h ->within(caught v w)r(j+h).
Proof.
intros E V W;unfold caught;apply YlGR;unfold within in*;rewrite E in V;destruct(ends r);cbn[fst snd];[destruct(fst w);cbn;[lia|contradiction]|lia].
Qed.
Lemma YlGX n v r:ends r=false ->within(pay n v)r(n+0).
Proof. unfold within,pay;intros ->;cbn;lia. Qed.
Lemma pay_eq n v r h k:within v r h ->Some(n+h)=Some k ->within(pay n v)r k.
Proof. intros V[= <-];exact(YlGL n v r h V). Qed.
Lemma YlGY n v r h k:within v r h ->Some(n+(h+0))=Some k ->within(pay n v)r k.
Proof. rewrite N.add_0_r;exact(pay_eq n v r h k). Qed.
Lemma YlGZ n v r k:ends r=false ->Some(n+0)=Some k ->within(pay n v)r k.
Proof. intros B[= <-];exact(YlGX n v r B). Qed.
Ltac fail_case W E:=injection E as<- _;refine(YlGZ _ _ _ _ _ W);reflexivity.
Ltac paid_by W:=first[refine(pay_eq _ _ _ _ _ _ W)|refine(YlGY _ _ _ _ _ _ W)].
Local Opaque Yi evaluate source_work.
Lemma YlGa {F} p:no_exit p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(Some r,t) ->ends(Some r)=false.
Proof.
revert p;fix IH 1;intros p N s t r E;destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[no_exit]in N;try discriminate N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match goal with H:(_&&_)%bool=true|-_=>apply Bool.andb_true_iff in H as[? ?]end.
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity].
- destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u]eqn:B;injection E as ->_;exact(IH _ N _ _ _ B).
- destruct(evaluate(p1,s))as[[z|]u]eqn:L;[injection E as<- _;exact(IH _ H _ _ _ L)|exact(IH _ H0 _ _ _ E)].
- destruct(eval s e)as[[[v]| |]|];try solve[injection E as<- _;reflexivity].
destruct(negb _);[exact(IH _ H _ _ _ E)|exact(IH _ H0 _ _ _ E)].
- destruct kind as[[dst[[tag[key b]]|]]|];try discriminate N.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity];destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|injection E as<- _;reflexivity];destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
all:repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x eqn:? end end;try discriminate E;try solve[injection E as<- _;reflexivity].
all:try exact(IH _ N _ _ _ E).
- destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity].
destruct(lookup_code _ _ _)as[[body[ls sh1]]|];[|injection E as<- _;reflexivity].
destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
destruct(andb _ _);[|injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u1]eqn:B1;injection E as ->_;exact(IH _ N _ _ _ B1).
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
Qed.
Ltac call_done E W X:=injection E as<- _;paid_by W;rewrite ?N.add_0_r;first[apply YlGV|idtac];first[apply YlGS;exact X|refine(YlGT _ _ _ _ X _);reflexivity|refine(YlGU _ _ _ _ X _ _);reflexivity].
Theorem YlGb {F}(valid:prog 64 ->state 64 F ->Prop)marks callee:YlGJ valid ->pair_env valid callee ->forall p v,pair_checks marks valid p ->pair_quote marks callee p=Some v ->pair_budget valid p v.
Proof.
intros down prices;fix IH 1;intros p v checked Q s V M r t k E good W.
destruct(marks p)as[m0|]eqn:Mk.
{ assert(m0=v)by(destruct p;cbn[pair_quote]in Q;rewrite Mk in Q;congruence);subst m0.
assert(B:pair_budget valid p v)by(destruct p;cbn[pair_checks]in checked;rewrite Mk in checked;exact checked).
exact(B s V M r t k E good W). }
assert(step:forall q u,child_run p s q u ->valid q u)by(intros q u;exact(down p s q u M V)).
pose proof W as full;rewrite YaO in W.
destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[pair_quote]in Q;rewrite Mk in Q;cbn[pair_checks]in checked;rewrite Mk in checked;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection Q as<-;cbn in W;injection W as<-;unfold within,pay;cbn;destruct(ends r);lia].
- destruct(pair_quote marks callee p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
destruct(eval s e)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[fail_case W E].
rewrite<-?YaO in W.
match type of W with context[source_work _ _ ?entry]=>destruct(Yaz YA p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry(step _ _(dec_run _ _ _ _ _ _ Val(proj1(bool_decide_spec _)Sh)))M _ _ j B good J)as X end.
exact(pay_eq _ _ _ _ _ X W).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L good J)as X;paid_by W.
destruct(ends(Some z))eqn:N;[|exact(YlGO _ _ _ _ _(YlGM _ _ _ _ N X))].
destruct(no_exit p1)eqn:Ne;[pose proof(YlGa _ Ne _ _ _ L);congruence|exact(YlGP _ _ _ _ N X)].
+destruct(Yaz YA p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L ltac:(discriminate)J)as X.
pose proof(IH _ _ right B u(step _ _(seq_right_run _ _ _ _ L))(YI _ _ _ _ L M)_ _ _ E good H)as Y.
paid_by W;exact(YlGO _ _ _ _ _(YlGN _ _ None _ _ _ eq_refl X Y)).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(eval s e)as[[[w]|fs|nm fs]|]eqn:Val;try solve[fail_case W E].
pose proof(step _ _(branch_run _ p1 p2 s w Val))as Branch.
destruct(negb _);rewrite<-?YaO in W;match type of E with evaluate(?q,_)=_=>destruct(Yaz YA q s)as[j J];rewrite J in W end;paid_by W; [exact(YlGQ _ _ _ _(IH _ _ left A s Branch M _ _ _ E good J))|exact(YlGR _ _ _ _(IH _ _ right B s Branch M _ _ _ E good J))].
- discriminate Q.
- unfold YgK in W;destruct(callee f)as[a|]eqn:A;destruct kind as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(pair_quote marks callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E];destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[call_done E W X].
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x end end;call_done E W X].
destruct(bool_decide(m=tag))eqn:Tag;[destruct(FLOOKUP(eshapes s)m)as[sx|]eqn:Shape;[destruct(bool_decide(shape_of v=sx)&&is_valid_value s Local var v)eqn:Valid|]|];try solve[call_done E W X].
apply bool_decide_spec in Tag;subst m;apply Bool.andb_true_iff in Valid as(Sh&Valid);apply bool_decide_spec in Sh.
match type of W with context[source_work _ h ?entry]=>destruct(Yaz YA h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply handler_run;eassumption)mid _ _ _ E good H)as Y end.
paid_by W;exact(YlGW _ _(Some(Exception tag v))_ _ _ eq_refl X Y).
- unfold YgK in W;destruct(callee f)as[a|]eqn:A,(pair_quote marks callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E].
destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YlGM;[reflexivity|first[apply YlGS;exact X|refine(YlGT _ _ _ _ X _);reflexivity]]].
match type of E with context[if ?c then _ else _]=>destruct c eqn:Fit end;[|injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YlGM;[reflexivity|refine(YlGT _ _ _ _ X _);reflexivity]].
apply Bool.andb_true_iff in Fit as(Fit1&Fit2);apply bool_decide_spec in Fit1,Fit2.
match type of W with context[source_work _ p ?entry]=>destruct(Yaz YA p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[r1 u1]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply continuation_run;eassumption)mid _ _ _ T good H)as Y end.
paid_by W;exact(YlGN _ _(Some(panSem.Return v))_ _ _ eq_refl(YlGS _ _ _ X)Y).
- injection Q as<-;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;fail_case W E.
Qed.
Lemma YlGc {F}root(start:state 64 F):YlGJ(reached root start).
Proof. intros p s q u _;exact(reached_child root start p s q u). Qed.
  Lemma YlGd {F}root(start:state 64 F)p n:YbZ root start p n ->pair_budget(reached root start)p(Some n,n).
Proof. intros B s At M r t k E Nt W;pose proof(B s r t k At M E Nt W);unfold within;destruct(ends r);exact H. Qed.
End Qdb3.
Module Qdb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QbC Qf0 Qbn Qao Qay Qbx Qcg.
Import panProps.
Import QbM Q7t QdKm QdZ7.
Import Qc0 Qbn QdZG.
Import extra.
Import list.
Import QrN Qj4 QQ QaM QbTo QdZH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YlGe:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. Local Transparent Yi. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition clear_cost:N:=Eval vm_compute in YA YlCj+scan_steps 36 65 32.
Lemma grade_sum g n k:Yix g(Some n)=Some k ->k=g+n.
Proof. intros[= <-];reflexivity. Qed.
Lemma YlGf {F}(s:state 64 F):mapped s ->upto s YlCj clear_cost.
Proof.
intros M r t k E Nt W;change clear_cost with(YA YlCj+scan_steps 36 65 32).
rewrite YaO in W;unfold YlCj in W,E;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of W with Yix ?g _=_=>change g with(YA YlCj)in W end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|apply grade_sum in W;subst k;lia].
rewrite(proj1 M)in W,E;unfold lookup_code in W,E;rewrite YlGe in W,E.
destruct(andb _ _)eqn:OK;[|apply grade_sum in W;subst k;lia].
destruct(clock s=?0);[apply grade_sum in W;subst k;lia|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?b,?entry)]=>destruct(evaluate(b,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA b entry)as[j J];rewrite J in W;assert(N0:Ya entry(strlit "n")(n2w 32))end.
{ apply andb_true_iff in OK as(_&OK);unfold YlCj in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Op _ _))as[a|]in Args;[|discriminate Args].
change(Some[a;ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "dst",a) |+ (strlit "n",ValWord(n2w 32)))(strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of N0 with Ya ?entry _ _=>pose proof(YhwX entry(n2w 32)(M:mapped entry)N0 ltac:(vm_compute;reflexivity)_ _ _ R ok J)as X end;change(w2n(n2w 32:word 64))with 32 in X.
destruct res as[[]|];cbn beta iota in W;first[apply(grade_sum _(j+0))in W|apply grade_sum in W];subst k;lia.
Qed.
Definition YlGg:N:=Eval vm_compute in 1+(plain(YlCe "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlCk "f1" YkdB 32+plain balance_rest))))))).
Definition YlGh:N:=Eval vm_compute in worth(QkT.region_quote(YlCh None(Some YlGg))no_loops(YaI capped_prices)nonce_rest).
Definition YlGi:N:=Eval vm_compute in 1+(plain(YlCe "f0" 8[panLang.Const(n2w 21)])+(YA(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YA(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlCk "f0" nonce_step 8+YlGh))))).
Lemma YlGj:YlGg=1+(plain(YlCe "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlCk "f1" YkdB 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl YlGg). Qed.
Lemma YlGk:YlGi=1+(plain(YlCe "f0" 8[panLang.Const(n2w 21)])+(YA(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YA(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlCk "f0" nonce_step 8+YlGh))))).
Proof. vm_cast_no_check(eq_refl YlGi). Qed.
Local Opaque quote plain.
Theorem YlGl {F}:@Yb1 F YA(part "f1")YlGg.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite YlGj;fold(upto s(Seq(YlCe "f1" 32[panLang.Const(n2w 22)])(Seq YlCj(Seq restart(Seq(length_loop "f1" YkdB)balance_rest))))(1+(plain(YlCe "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlCk "f1" YkdB 32+plain balance_rest))))))))).
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact M]|intros u E;destruct(YkX7 "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlCc;[exact(YlGf s M)|intros u Z].
pose proof(YI _ _ _ _ Z M)as Mu.
pose proof(YlCf "f1" 32 s u(YeO(strlit "f1")(YlCj,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact Mu]|intros v A].
destruct(Yc5 _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply YlCc.
- refine(YlCg "f1" YkdB 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlCf "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact(YI _ _ _ _ L Mu)].
Qed.
Lemma YlGm {F}:@Yb1 F YA nonce_rest YlGh.
Proof.
refine(YlCr None(Some YlGg)nonce_rest YlGh _ _ _).
- assert(R:QkT.marked_regions(YlCh None(Some YlGg))nonce_rest=[(part "f1",YlGg)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact YlGl.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem YlGn {F}:@Yb1 F YA(part "f0")YlGi.
Proof.
intros s r t k M;revert r t k;rewrite YbF2.
rewrite YlGk;refine(_:upto s _ _).
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact M]|intros u E;destruct(YkX7 "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlCb;intros v V;cbn[eval]in V;injection V as<-.
apply YlCb;intros v V;cbn[eval]in V;injection V as<-.
apply YlCc.
- refine(YlCg "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlCf "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlCa;[exact YlGm|exact(YI _ _ _ _ L M)].
Qed.
  Definition YlGo:prog 64:=match YgGU with Seq g _=>g|_=>panLang.Skip end.
Example YlGp:YgGU=Seq YlGo(part "f0").
Proof. vm_compute;reflexivity. Qed.
Definition YlGq:N:=Eval vm_compute in 1+(worth(quote YlGo)+YlGi).
Print YlGq.
Theorem rest_price {F}(s:state 64 F):mapped s ->upto s YgGU YlGq.
Proof.
intro M;rewrite YlGp;assert(P:YlGq=1+(plain YlGo+YlGi))by(vm_compute;reflexivity).
rewrite P.
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact M]|intros u E].
apply YlCa;[exact YlGn|exact(YI _ _ _ _ E M)].
Qed.
End Qdb4.
Module Qdb5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QaN QdH QaZ Q53 Qa0K Qa7.
Import option.
Import QyP Qaj Qa0M Q0K QU7 Qa0d Qf0.
Local Opaque Yi evaluate YaAa.
Open Scope N_scope.
  Inductive laid {F}(original t:state 64 F)arr(p:word 64)(size:N):N ->N ->nat ->Prop:= |laid_end i:laid original t arr p size i size O|laid_item i off len enc n:descriptor t arr(n2w i)(p+n2w off)%w len ->YaBF original(p+n2w off)%w enc len ->off+YaBH enc<=size ->0<w2n len ->off+w2n len<=size ->laid original t arr p size(i+1)(off+w2n len)n ->laid original t arr p size i off(Datatypes.S n).
Lemma YlGr(arr:word 64)i:w2n arr+(i+1)*16<=dimword 64 ->w2n(YmG arr(n2w i))=w2n arr+i*16/\w2n(YmG arr(n2w i)+n2w 8)%w=w2n arr+i*16+8.
Proof.
intro Space;split.
- rewrite(proj1(YAm arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity.
- rewrite(proj2(YAm arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem YlGs {F} (s t:state 64 F)arr i p off len:code s=Yi ->YaAg s(p+off)%w len ->Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "p")p ->Ya s(strlit "off")off ->evaluate(YaAd,s)=(None,t) ->descriptor t arr(n2w i) (p+off)%w len/\ Ya t(strlit "off") (off+len)%w/\ Ya t(strlit "i") (n2w i+n2w 1)%w/\ globals t=globals s/\ (forall a,a<>YmG arr(n2w i) ->a<>(YmG arr(n2w i)+n2w 8)%w ->memory t a=memory s a).
Proof.
intros C Read A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked") [Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YaAa,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ya7q _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(YaAf _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(YaAa,?u)]=>set(entry:=u)in*end.
destruct(evaluate(YaAa,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yx in MG;injection MG as Mem Glob.
assert(M:memory entry=memory s)by exact Mem.
assert(G:globals entry=globals s)by exact Glob.
assert(AE:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(IE:Ya entry(strlit "i") (n2w i))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(PE:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(OE:Ya entry(strlit "off")off)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(TE:Ya entry(strlit "total")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaAb _ _ _ _ _ _ _ AE IE PE OE TE W)as(Next&Off&Index&Globals&Other).
split;[exact Next|];unfold Ya;cbn[set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change(memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all:destruct(FLOOKUP(locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
Theorem YlGt {F} (original:state 64 F)p size off n:item_layout original p size off n ->forall(s:state 64 F)arr i count hi,code s=Yi ->YSq original s hi ->w2n p+size<=hi ->hi<dimword 64 ->hi<=w2n arr ->w2n arr+count*16<=dimword 64 ->i+N.of_nat n=count ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w count) ->checks s YaBa(fun t=>laid original t arr p size i off n/\ YSq original t hi/\ globals t=globals s/\ forall j a l,j<i ->descriptor s arr(n2w j)a l ->descriptor t arr(n2w j)a l) (fun _=>False).
Proof.
intro Trace;induction Trace as[|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count hi C Mem End Cap Sep Space Count A P I O N r t E;unfold YaBa in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))=Some(ValWord(if i<? count then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(cbn in Count;lia);reflexivity);rewrite G in E.
- cbn in Count;assert(Eq:i=count)by lia;rewrite<-Eq in E;rewrite N.ltb_irrefl in E;injection E as<- <-;split;[constructor|split;[exact Mem|split;[reflexivity|intros;assumption]]].
- rewrite Nat2N.inj_succ in Count;assert(D:(i<? count)=true)by(apply N.ltb_lt;lia).
rewrite D in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAd,dec_clock s))as[out u]eqn:Step.
pose proof(YaBZ YaAd eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as<- <-;exact Logic.I|].
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Addr:w2n(p+n2w off)%w=w2n p+off)by(unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert(Ready:YaAg(dec_clock s) (p+n2w off)%w len)by(apply(YaBb(dec_clock s)_ enc _ C);apply(YaBK original(dec_clock s)hi(p+n2w off)%w enc len Mem Cap ltac:(lia)Seen)).
destruct(YlGs(dec_clock s)u arr i p(n2w off)len C Ready A I P O Step)as(Next&O' &I' &Globals&Other).
assert(Keep:YSq original u hi)by(apply(YaBc original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key YaAd=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Fm;exact(Ybg key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Rows&Final&Gl&Held);split;[|split;[exact Final|split;[exact(eq_trans Gl Globals)|]]].
+exact(laid_item original t arr p size i off len enc n(Held i _ _ ltac:(lia)Next)Seen Head Pos Fit Rows).
+intros j a l Lt Row;apply(Held j a l ltac:(lia));destruct Row as(R1&R2).
destruct(YlGr arr i ltac:(lia))as(V1&V2),(YlGr arr j ltac:(lia))as(V3&V4).
split;(rewrite Other;[first[exact R1|exact R2]|intro Eq;apply(f_equal w2n)in Eq;rewrite ?V1,?V2,?V3,?V4 in Eq;lia..]).
Qed.
End Qdb5.
Module Qdb6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWW Qiw Q5z Qf0 QyP Q0K QtU QaA QFs QU7 Qar Qad QQ QU Qax Qa1 QaN QN QT QeM QHh Qdb5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").
Lemma YlGu {F}(original t u:state 64 F)arr p size i off n:laid original t arr p size i off n ->memory u=memory t ->laid original u arr p size i off n.
Proof.
induction 1 as[|i off len enc n D O H P B L IH];intro E;[constructor|].
refine(laid_item original u arr p size i off len enc n _ O H P B(IH E)).
unfold descriptor in*;rewrite E;exact D.
Qed.
Theorem YlGv {F}(s t:state 64 F)hp fp sp p rem out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count n,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count=N.of_nat n/\ laid(dec_clock s)t hp p(w2n rem)0 0 n/\YSq(dec_clock s)t(w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YbBo s t hp fp sp out Map Arena Ord Run)as(count&Result&CountBound&_).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yh in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&number&counted&u&Args&Look&Check&Allocate& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as<-.
rewrite(proj1 Map)in Look.
destruct(Ycmh(dec_clock s)counted hp fp sp p rem pc ls sh number Map Arena Ord Bound Look Check)as(n& -> &Layout&Small).
set(size:=n2w(N.of_nat n):word 64)in*.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QtU.framed s e hp fp sp)by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YaF8 _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)as(Mapped&_&Pointer&Below&_).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ybd _ _ _ _ _ _ _ _ Allocate)as(ws&b&l&rt&val&allocated&y&Bytes&Lookup&Alloc&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as<-.
assert(C:code start=Yi)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YAE _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)as(-> &Room&_&_&Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&finish& [= <-] &End& ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq YaBa(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)= (Some(panSem.Return out),finish))in End.
destruct(YdO _ _ _ _ _(YaCl _ YaAd eq_refl)End)as(last&Loop&Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybg array_key YaBa eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybg count_key YaBa eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(Yvs _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YSq(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
destruct Below as(D&B&Low).
pose proof Ord as(_&Up&Floor&_).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yac hp(n2w(w2n size*16))));lia. }
pose proof(YlGt(dec_clock s)p(w2n rem)0 n Layout entry hp 0(N.of_nat n) (w2n p+w2n rem)Code Mem(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own&Kept&_).
exists size,n;split;[exact Result|split;[exact Size|]].
pose proof(YbW5 _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
pose proof(f_equal(@memaddrs _ _)Same:memaddrs finish=memaddrs last)as LastDomain.
pose proof(f_equal(@be _ _)Same:be finish=be last)as LastBe.
split;[refine(YlGu _ last _ hp p _ _ _ _ Own _);exact LastMemory|].
destruct Kept as(K1&K2&K3);split;[exact(eq_trans LastDomain K1)|split;[exact(eq_trans LastBe K2)|]].
intros a In;change(memory finish a=memory(dec_clock s)a);rewrite LastMemory;exact(K3 a In).
Qed.
End Qdb6.
Module Qdb7.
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
Import QT QN QU Qa0M QtK.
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
Import QT QN QU Qa0M QtK Qa0Z.
Import Qa0Z Qa0d Qa0b.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Ltac descend:=cbv beta;lazymatch goal with| |- checks _(panLang.Seq _ _)_ _=>apply Ya7z;descend| |- checks _(panLang.If _ _ _)_ _=>apply Ya80;[intros ? ? ?|intro];descend| |- checks _(panLang.Dec _ _ _ _)_ _=>apply Ya84;intros ? ?;descend| |- checks _(panLang.DecCall _ _ _ _ _)_ _=>apply Ya85;intros ? ? ?;descend| |- checks _(panLang.Call _ _ _)_ _=>first[apply Ya82;cbn[set_var set_locals code]in*;congruence|apply YaAi;intros ? ?;descend] | |- checks _ panLang.Skip _ _=>apply Ya81;descend| |- checks _(panLang.Return _)_ _=>apply Ya83;intros result Val end.
Lemma YlGw {F}(s:state 64 F)c es f r:eval s(panLang.RStruct(panLang.Const c::es))=Some(panSem.RStruct(ValWord f::r)) ->c=f.
Proof. cbn[eval extra.OPT_MMAP];destruct(extra.OPT_MMAP _ _);[|discriminate];intros[= ->_];reflexivity. Qed.
Lemma YlGx {F}(s:state 64 F)e0 e1 e2 e3 f a n t:eval s(panLang.RStruct[e0;e1;e2;e3])=Some(panSem.RStruct[f;a;n;t]) ->eval s e2=Some n.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e0),(eval s e1),(eval s e2),(eval s e3);cbn;try discriminate;intros[= -> -> -> ->];reflexivity.
Qed.
Lemma one_nonzero:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.
Lemma YlGy {F}(s:state 64 F)e n:eval s e=Some(ValWord n) ->eval s(panLang.Cmp asm.NotLower(panLang.Const(n2w 55))e)=Some(ValWord(n2w 0)) ->w2n n<=55 ->False.
Proof.
intros V G Le;cbn[eval]in G;rewrite V in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 55:word 64))with 55 in G.
destruct(55<?w2n n)eqn:Q;[apply N.ltb_lt in Q;lia|change(Some(ValWord(n2w 1:word 64))=Some(ValWord(n2w 0)))in G;exact(one_nonzero(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 1 end)G))].
Qed.
Definition YlGz b(v:panSem.v 64):Prop:=forall f a n t,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->exists len,YaAr b=Some len/\w2n len<=1+w2n n.
Lemma YlH0 {F}(s:state 64 F)p b:code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->checks s(Yh guestFn_rlp_item)(fun _=>False)(YlGz b).
Proof.
intros C P Pre;pose proof(YaAv _ _ _ P Pre)as B.
unfold Yh;cbn[guestFn_rlp_item body];descend.
all:intros f a n t ->Tag Small.
all:pose proof(YlGw _ _ _ _ _ Val)as Hf;rewrite Tag in Hf;try(destruct(one_nonzero Hf)).
all:clear Hf;pose proof(YlGx _ _ _ _ _ _ _ _ _ Val)as Vn;clear Val.
all:short_guards B;unfold YaAr.
all:cbn[word_cmp]in*;repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y)|-_=>injection G as G end;repeat match goal with G:(if _ then n2w 1 else n2w 0) = ?w|- _=>is_var w;subst w end.
all:destruct(b<+n2w 128)%w eqn:C1;try congruence;try destruct(n2w 183<+b)%w eqn:C2;cbn[negb]in*;try congruence.
all:try solve[cbn in Vn;injection Vn as<-;exists(n2w 1);split;[reflexivity|vm_compute;discriminate]].
all:try solve[exfalso;match goal with G:eval ?u(panLang.Cmp _(panLang.Const(n2w 55))_)=_|-_=>exact(YlGy u _ _ Vn G Small)end].
all:eexists;split;[reflexivity|].
all:match goal with G:eval _(Op Sub _)=Some ?v|-_=>cbn[eval extra.OPT_MMAP set_var set_locals locals]in G,Vn;rewrite !FLOOKUP_UPDATE in G,Vn;change(Some(ValWord(b-n2w 128)%w)=Some v)in G;injection G as<-;change(Some(ValWord(b-n2w 128)%w)=Some(ValWord n))in Vn;injection Vn as<- end.
all:unfold word_add;rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|];change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Local Transparent Yi.
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem YlH1 {F}(s u:state 64 F)p enc len f a n t v:code s=Yi ->Ya s(strlit "p")p ->YaBF s p enc len ->evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),u) ->v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n.
Proof.
intros C P Obs E V Tag Small.
destruct enc as[b|b width bs];cbn[YaBF]in Obs.
- destruct Obs as(Pre&Sh);destruct(YlH0 s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&Le);rewrite Sh in S1;injection S1 as<-;exact Le.
- destruct Obs as(Pre&Wd&_);exfalso;destruct(YlH0 s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&_).
unfold YaAr,YaB8 in*;repeat match type of S1 with context[if ?c then _ else _]=>destruct c end;congruence.
Qed.
End Qdb7.
Module Qdb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ QtU Qa12.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QaZ Qf0 Qay Qcg.
Import panProps.
Import QbM Q7t.
Import extra.
Import list.
Import QrN QQ QaM QaB QbTp QbTo QbTq QdZH Qdb4 QJf Qss QcL QaN QdWV QJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition Y3e {F}(s:state 64 F)f g a n t:=FLOOKUP(locals s)(strlit f)=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord t]).
Lemma YlH2(g:word 64):(if negb(bool_decide(g=n2w 0))then n2w 1 else n2w 0)=(n2w 0:word 64) ->g=n2w 0.
Proof. destruct(bool_decide(g=n2w 0))eqn:D;[intros _;apply bool_decide_spec in D;exact D|cbn[negb];intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E]. Qed.
Lemma YlH3 {F}(s u:state 64 F)g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:code s=Yi ->Y3e s "f0" g0 a0 n0 t0 ->Y3e s "f1" g1 a1 n1 t1 ->Y3e s "f2" g2 a2 n2 t2 ->Y3e s "f3" g3 a3 n3 t3 ->evaluate(YlGo,s)=(None,u) ->u=s/\g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0.
Proof.
intros C F0 F1 F2 F3 E.
change YlGo with(panLang.If(Cmp asm.NotEqual(Op asm.Or[RField 0(Var Local(strlit "f0"));RField 0(Var Local(strlit "f1"));RField 0(Var Local(strlit "f2"));RField 0(Var Local(strlit "f3"))])(panLang.Const(n2w 0))) (panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip:prog 64)in E.
destruct(YeTp _ _ _ _ C E)as(-> &G);split;[reflexivity|].
unfold Y3e in*;cbn[eval extra.OPT_MMAP]in G;rewrite F0,F1,F2,F3 in G.
change(Some(ValWord(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
assert(Z:(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0)by exact(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 0 end)G).
apply YlH2 in Z.
apply YaSZ in Z as(Z0&Z);apply YaSZ in Z as(Z1&Z);apply YaSZ in Z as(Z2&Z);apply YaSZ in Z as(Z3&_);auto.
Qed.
Lemma YlH4 {F}(s t:state 64 F)off f absent c g a n x:code s=Yi ->Y3e s f g a n x ->evaluate(YgGY off(strlit f)absent c,s)=(None,t) ->w2n n<=32.
Proof.
intros C Fd E;unfold YgGY in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Vn:eval s(RField 2(Var Local(strlit f)))=Some(ValWord n))by(cbn[eval];rewrite Fd;reflexivity).
assert(G1:w=if bool_decide(n=n2w 0)then n2w 1 else n2w 0).
{ cbn[eval]in G,Vn;rewrite Vn in G;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
exact(eq_sym(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>w end)G)). }
destruct(bool_decide(n=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst n;vm_compute;discriminate|subst w].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with(negb(bool_decide((n2w 0:word 64)=n2w 0)))in E;rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(?q,s)]=>destruct(evaluate(q,s))as[[r|]u]eqn:Q end;[discriminate E|].
destruct(YeTp _ _ _ _ C Q)as(_&G2).
cbn[eval]in G2,Vn;rewrite Vn in G2;change(Some(ValWord(if negb(bool_decide(n=n2w 32))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(n=n2w 32))eqn:Y;[apply bool_decide_spec in Y;subst n;vm_compute;discriminate|].
pose proof(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w2n w|_=>0 end)G2)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Definition YlH5:=map strlit["f1";"f2";"f3"].
Example to_f1:prefix_target(starts "f1")YlH5(part "f0")=Some(part "f1").
Proof. vm_compute;reflexivity. Qed.
Example to_f2:prefix_target YgGb(map strlit["f2";"f3"])(part "f1")=Some YgGa.
Proof. vm_compute;reflexivity. Qed.
Example guard_ends:falls_through YlGo=true/\falls_through(YlCe "f0" 8[panLang.Const(n2w 21)])=true/\falls_through(YlCe "f1" 32[panLang.Const(n2w 22)])=true.
Proof. vm_compute;repeat split. Qed.
Lemma YlH6 {F}(s:state 64 F)f cap g a n x:Y3e s f g a n x ->length_ok f cap s ->w2n n<=cap.
Proof. intros Fd Ok;apply Ok;unfold YlCd;cbn[eval];rewrite Fd;reflexivity. Qed.
Theorem YlH7 {F}(s t:state 64 F)out g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:mapped s ->Y3e s "f0" g0 a0 n0 t0 ->Y3e s "f1" g1 a1 n1 t1 ->Y3e s "f2" g2 a2 n2 t2 ->Y3e s "f3" g3 a3 n3 t3 ->evaluate(YgGU,s)=(Some(panSem.Return out),t) -> (g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0) /\w2n n0<=8/\w2n n1<=32/\w2n n2<=32/\w2n n3<=32.
Proof.
intros M F0 F1 F2 F3 E;destruct guard_ends as(E0&E1&E2);rewrite YlGp in E.
destruct(YaG _ _ _ _ _ E0 E)as(u&Gd&Part0).
destruct(YlH3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 M)F0 F1 F2 F3 Gd)as(-> &Tags);split;[exact Tags|].
pose proof Part0 as Sites;rewrite YbF2 in Sites.
destruct(YaG _ _ _ _ _ E1 Sites)as(u&L0&_).
destruct(YkX7 "f0" 8 _ s u ltac:(reflexivity)M L0)as(-> &Ok0).
split;[exact(YlH6 _ _ _ _ _ _ _ F0 Ok0)|].
destruct(Yhh _ _ _ _ to_f1 _ _ _ _ _(reached_root _ s)Part0)as(v&last&_&Rv&Kv&Part1).
pose proof(QdWV.path_mapped _ _ _ _ M Rv)as Mv.
assert(V1:Y3e v "f1" g1 a1 n1 t1)by(unfold Y3e;rewrite Kv;[exact F1|cbn;auto]).
assert(V2:Y3e v "f2" g2 a2 n2 t2)by(unfold Y3e;rewrite Kv;[exact F2|cbn;auto]).
assert(V3:Y3e v "f3" g3 a3 n3 t3)by(unfold Y3e;rewrite Kv;[exact F3|cbn;auto]).
pose proof Part1 as Sites1;rewrite balance_shape in Sites1.
destruct(YaG _ _ _ _ _ E2 Sites1)as(u&L1&_).
destruct(YkX7 "f1" 32 _ v u ltac:(reflexivity)Mv L1)as(-> &Ok1).
split;[exact(YlH6 _ _ _ _ _ _ _ V1 Ok1)|].
destruct(Yhh _ _ _ _ to_f2 _ _ _ _ _(reached_root _ v)Part1)as(z&lz&_&Rz&Kz&Tail).
pose proof(QdWV.path_mapped _ _ _ _ Mv Rz)as Mz.
assert(Z2:Y3e z "f2" g2 a2 n2 t2)by(unfold Y3e;rewrite Kz;[exact V2|cbn;auto]).
assert(Z3:Y3e z "f3" g3 a3 n3 t3)by(unfold Y3e;rewrite Kz;[exact V3|cbn;auto]).
unfold YgGa in Tail.
destruct(YaG(YgGY 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&D2&Rest).
destruct(YaG(YgGY 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&D3&_).
split;[exact(YlH4 _ _ _ _ _ _ _ _ _ _(proj1 Mz)Z2 D2)|].
pose proof(YI _ _ _ _ D2 Mz)as Mx.
refine(YlH4 x _ _ _ _ _ g3 a3 n3 t3(proj1 Mx)_ D3).
unfold Y3e;rewrite(QaN.Ybg(strlit "f3")(YgGY 40(strlit "f2")(strlit "empty_trie_root")23)eq_refl _ _ _ D2 Logic.I);exact Z3.
Qed.
End Qdb8.
Module Qdb9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0Z QaWT QyP QtU QAE Qsg Qar QQ QN QT QU QU7 QaN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf0 QyP QtU QU7 Qar QQ QU QaN QN QT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa0Z QyP QQ QZ Qdd QU QaWT QbTo Qf0 Qa0d Qay QbM Qao QBQ Qd1 QcL QJf QdZ4 Qdb5 Qdag Qdb7 QdZH Qdb4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YlH8 {F}g args tail(s t:state 64 F)out k:code s=Yi ->evaluate(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->source_work YA(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail)s=Some k ->exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t) /\source_work YA tail s=Some h/\k=3+operand_steps g+h.
Proof.
intros C E W.
destruct(YaaS _ _ _ _ _ _(fun a b v=>YiM _(eq_refl:falls_through(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)=true)_ _ _)E W)as(u&j&h&G&J&Tail&H& ->).
destruct(YeTp _ _ _ _ C G)as(-> &Z);exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
rewrite YaO in J;cbn[work_layer]in J;rewrite Z in J;cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J;cbn[negb]in J.
first[apply(grade_sum _(1+0))in J|apply(grade_sum _ 1)in J];rewrite J;unfold YA;lia.
Qed.
Lemma YlH9 {F}cost dst f args tail(s t:state 64 F)out k:code s=Yi ->evaluate(Seq(YagK cost dst f args)tail,s)=(Some(panSem.Return out),t) ->source_work YA(Seq(YagK cost dst f args)tail)s=Some k ->exists vs pc ls rt v z j h,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code Yi f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\source_work YA pc(set_locals ls(dec_clock s))=Some j/\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t) /\ source_work YA tail(set_var dst v(set_locals(locals s)z))=Some h/\k=1+(YA(YagK cost dst f args)+j+h).
Proof.
intros C E W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YagK cost dst f args,s))as[r u]eqn:Q;rewrite<-!YaO in W.
destruct(Yaz YA(YagK cost dst f args)s)as[a A];rewrite A in W.
unfold YagK in Q,A;rewrite evaluate_eqn in Q;cbn[evaluate_body]in Q.
rewrite YaO in A;cbn[work_layer]in A;unfold YgK in A.
match type of A with Yix ?g _=_=>change g with(YA(YagK cost dst f args))in A end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Q as<- <-;discriminate E].
rewrite C in Q,A;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection Q as<- <-;discriminate E].
destruct(clock s=?0);[injection Q as<- <-;discriminate E|];rewrite ?fix_clock_evaluate in Q.
destruct(evaluate(pc,_))as[res z]eqn:R;rewrite<-?YaO in A.
destruct(Yaz YA pc(set_locals ls(dec_clock s)))as[j J];rewrite J in A.
destruct res as[[ | | | |v|tg v|ff]|];try solve[injection Q as<- <-;discriminate E].
- destruct(negb _);[injection Q as<- <-;discriminate E|];destruct(is_valid_value _ _ _ _);[|injection Q as<- <-;discriminate E].
injection Q as<- <-;match type of W with context[source_work YA tail ?x]=>destruct(Yaz YA tail x)as[h H];rewrite H in W end.
exists vs,pc,ls,rt,v,z,j,h;split;[reflexivity|split;[exact L|split;[exact R|split;[exact J|split;[exact E|split;[exact H|]]]]]].
apply(grade_sum _(j+0))in A;apply(grade_sum 1(a+h))in W;rewrite W,A;lia.
- exfalso;destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try solve[injection Q as<- <-;discriminate E].
destruct(_&&_)%bool;[|injection Q as<- <-;discriminate E].
destruct r as[r|];[injection E as ->_|];match type of Q with evaluate(_,?x)=_=>exact(Y5S x _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Q I)end.
Qed.
Lemma YlHA {F}(s t:state 64 F)hi hi':hi'<=hi ->YSq s t hi ->YSq s t hi'.
Proof. intros Le(A&B&Mm);split;[exact A|split;[exact B|intros a In;apply Mm;lia]]. Qed.
Lemma below_trans {F}(s t u:state 64 F)hi:YSq s t hi ->YSq t u hi ->YSq s u hi.
Proof. intros(A&B&Mm)(A1&B1&M1);split;[congruence|split;[congruence|intros a In;rewrite M1,Mm by exact In;reflexivity]]. Qed.
Lemma YlHB {F}(orig s t:state 64 F)name i tail hp fp sp arr src len enc hi out k:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->name<>strlit "arr" ->i<4 ->w2n arr+64<=w2n hp ->hi<=w2n arr ->YSq orig s hi ->descriptor s arr(n2w i)src len ->YaBF orig src enc len ->w2n src+YaBH enc<=hi ->evaluate(YgGS name i tail,s)=(Some(panSem.Return out),t) ->source_work YA(YgGS name i tail)s=Some k ->exists(entry last:state 64 F)g a n x h,mapped entry/\YaH entry hp fp sp/\Ya entry(strlit "arr")arr/\YSq s entry(w2n hp) /\ FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord x]) /\ (forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\ (g=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n) /\ evaluate(tail,entry)=(Some(panSem.Return out),last) /\source_work YA tail entry=Some h/\k<=1040+YlFN g n+h.
Proof.
intros Map Arena Ord A AN Index Span Low Old Desc Obs Fits Run W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ Run W)as(vs&b&ls&sh&v&mid&last&j&h&Args&Look&Exec&J&Next&H& ->).
destruct Desc as(Ptr&Len);destruct(YcmX s(strlit "arr")arr i A)as(P&L).
unfold YcmW in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(YcmV(strlit "arr")i 0)))as[p0|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(YcmV(strlit "arr")i 8)))as[q0|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(YgT _ _ _ R)as(p& ->);destruct(YgT _ _ _ S)as(n& ->).
pose proof(YlY _ _ _ _ P R)as Wp;rewrite Ptr in Wp;injection Wp as<-.
pose proof(YlY _ _ _ _ L S)as Wn;rewrite Len in Wn;injection Wn as<-.
rewrite(proj1 Map)in Look;pose proof Look as Known.
unfold lookup_code in Known;rewrite Qdb7.item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
match type of Exec with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(run_paid F _ _ _ _ _ en mid[ValWord src;ValWord len]v j(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+YlFN f n) (YlFS F)Qdb7.item_known Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Exec J)as(g&a&n&x&Result&Jb).
assert(Pre:QtU.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(Y0d _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M&_&Pm&Below&_).
match type of Next with evaluate(_,?x)=_=>set(entry:=x)in*end.
exists entry,last,g,a,n,x,h;split;[exact M|split;[exact Pm|split;[|split;[|split;[|split;[|split;[|split;[exact Next|split;[exact H|]]]]]]]]].
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=strlit "arr"));[contradiction|exact A].
- apply(YlHA _ _(w2n fp));[destruct Ord as(_&Up&Lw&_);lia|exact Below].
- unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction].
- intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
- intros Tag Small;refine(YlH1 en mid src enc len g a n x v(proj1 Map)_ _ Exec Result Tag Small).
+unfold en,Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord src) |+ (strlit "len",ValWord len))(strlit "p")=Some(ValWord src));rewrite !FLOOKUP_UPDATE;reflexivity.
+refine(YaBK orig en hi src enc len Old _ Fits Obs);pose proof(w2n_lt arr);lia.
- assert(Steps:YA(YgGS name i tail)<=40)by(unfold YgGS,YcmW,YcmV;cbn;lia).
unfold YgGS in Steps;lia.
Qed.
Lemma YlHC {F}(orig t:state 64 F)arr p size:laid orig t arr p size 0 0 4 ->exists l0 l1 l2 l3 e0 e1 e2 e3,let o1:=0+w2n l0 in let o2:=o1+w2n l1 in let o3:=o2+w2n l2 in o3+w2n l3=size/\ (descriptor t arr(n2w 0)(p+n2w 0)%w l0/\YaBF orig(p+n2w 0)%w e0 l0/\0+YaBH e0<=size) /\ (descriptor t arr(n2w 1)(p+n2w o1)%w l1/\YaBF orig(p+n2w o1)%w e1 l1/\o1+YaBH e1<=size) /\ (descriptor t arr(n2w 2)(p+n2w o2)%w l2/\YaBF orig(p+n2w o2)%w e2 l2/\o2+YaBH e2<=size) /\ (descriptor t arr(n2w 3)(p+n2w o3)%w l3/\YaBF orig(p+n2w o3)%w e3 l3/\o3+YaBH e3<=size).
Proof.
intro H.
inversion H as[|i0 f0 l0 e0 m0 D0 O0 H0 P0 B0 T0];subst.
inversion T0 as[|i1 f1 l1 e1 m1 D1 O1 H1 P1 B1 T1];subst.
inversion T1 as[|i2 f2 l2 e2 m2 D2 O2 H2 P2 B2 T2];subst.
inversion T2 as[|i3 f3 l3 e3 m3 D3 O3 H3 P3 B3 T3];subst.
inversion T3;subst.
exists l0,l1,l2,l3,e0,e1,e2,e3;cbv zeta;split;[congruence|].
repeat split;try eassumption;first[exact(proj1 D0)|exact(proj2 D0)|exact(proj1 D1)|exact(proj2 D1)|exact(proj1 D2)|exact(proj2 D2)|exact(proj1 D3)|exact(proj2 D3)].
Qed.
End Qdb9.
Module QdbA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0a Qa0Z QyP Q5z QtU QAE Qa1B Qar Qad QQ QN QT QU QU7 QaN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q5z Qf0 QyP QtU QU7 Qar Qad QQ QU QaN QN QT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa0Z QyP QQ QU QbTn QbTo Qf0 Qa0d Qay QbM Qao Qy1 QBQ QJf QdZ4 Qdb5 Qdb6 Qdag Qdb7 QdZG QdZH Qdb4 Qdb8 Qdb9.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition YlHD:prog 64:=Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))YgGQ.
Definition YlHE(e:exp 64)n q:prog 64:=Seq(panLang.If(Cmp asm.NotEqual e(panLang.Const(n2w n)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip)q.
Definition YlHF:list(exp 64):=[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))].
Definition quad:=Comb[One;One;One;One].
Definition zeros:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Example leaf_shape:leaf_body=Dec(strlit "it")quad zeros(Dec(strlit "e")One(panLang.Const(n2w 0)) (Seq(YagK 20(strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")]) (YlHE(RField 0(Var Local(strlit "it")))1(DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")YlHF(YlHE(RField 1(Var Local(strlit "sl")))4 YlHD))))).
Proof. vm_compute;reflexivity. Qed.
Example fields_shape:YgGQ=YgGS(strlit "f0")0(YgGS(strlit "f1")1(YgGS(strlit "f2")2(YgGS(strlit "f3")3 YgGU))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlHG f n:YlFN f n<=count_steps(w2n n).
Proof. unfold YlFN;destruct(decide _);lia. Qed.
Lemma YlHH {F}(s u:state 64 F)arr i src len fence:i<4 ->w2n arr+64<=fence ->fence<=dimword 64 ->YSq s u fence ->descriptor s arr(n2w i)src len ->descriptor u arr(n2w i)src len.
Proof.
intros I Room Cap(_&_&Keep)(A&B);destruct(YlGr arr i ltac:(lia))as(V1&V2).
split;rewrite Keep;try assumption;lia.
Qed.
Lemma YlHI n0 n1 n2 n3 l0 l1 l2 l3 size:n0<=8 ->n1<=32 ->n2<=32 ->n3<=32 ->l0<=1+n0 ->l1<=1+n1 ->l2<=1+n2 ->l3<=1+n3 ->0+l0+l1+l2+l3=size ->size<=108.
Proof. lia. Qed.
Definition YlHJ:N:=4*1040+YlGq.
  Theorem YlHK {F}(orig s t:state 64 F)hp fp sp arr(p size:word 64)hi out k:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+64<=w2n hp ->w2n p+w2n size<=hi ->hi<=w2n arr ->YSq orig s hi ->laid orig s arr p(w2n size)0 0 4 ->evaluate(YgGQ,s)=(Some(panSem.Return out),t) ->source_work YA YgGQ s=Some k ->w2n size<=108/\k<=YlHJ.
Proof.
intros M0 A0 Ord R0 Room Hi Low U0 Laid E0 W0.
destruct(YlHC _ _ _ _ _ Laid)as(l0&l1&l2&l3&e0&e1&e2&e3&Sum& (D0&O0&H0) & (D1&O1&H1) & (D2&O2&H2) & (D3&O3&H3));cbv zeta in*.
pose proof(w2n_lt arr)as Ar;pose proof(w2n_lt hp)as Hr.
assert(At:forall o,o<=w2n size ->w2n(p+n2w o)%w=w2n p+o)by(intros o Le;unfold word_add;rewrite !w2n_n2w,(N.mod_small o),N.mod_small by lia;reflexivity).
assert(Hh:hi<=w2n hp)by lia;assert(Hc:w2n hp<=dimword 64)by lia.
rewrite fields_shape in E0,W0.
destruct(YlHB orig s t(strlit "f0")0 _ hp fp sp arr _ l0 e0 hi out k M0 A0 Ord R0 ltac:(discriminate)ltac:(lia)Room Low U0 D0 O0 ltac:(rewrite At by lia;lia)E0 W0)as(s1&r1&g0&a0&n0&x0&h1&M1&A1&R1&K1&F0&L1&B0&E1&W1&C0).
pose proof(below_trans _ _ _ _ U0(YlHA _ _ _ hi Hh K1))as U1.
destruct(YlHB orig s1 r1(strlit "f1")1 _ hp fp sp arr _ l1 e1 hi out h1 M1 A1 Ord R1 ltac:(discriminate)ltac:(lia)Room Low U1(YlHH _ _ _ 1 _ _ _ ltac:(lia)Room Hc K1 D1)O1 ltac:(rewrite At by lia;lia)E1 W1)as(s2&r2&g1&a1&n1&x1&h2&M2&A2&R2&K2&F1&L2&B1&E2&W2&C1).
pose proof(below_trans _ _ _ _ K1 K2)as J2;pose proof(below_trans _ _ _ _ U1(YlHA _ _ _ hi Hh K2))as U2.
destruct(YlHB orig s2 r2(strlit "f2")2 _ hp fp sp arr _ l2 e2 hi out h2 M2 A2 Ord R2 ltac:(discriminate)ltac:(lia)Room Low U2(YlHH _ _ _ 2 _ _ _ ltac:(lia)Room Hc J2 D2)O2 ltac:(rewrite At by lia;lia)E2 W2)as(s3&r3&g2&a2&n2&x2&h3&M3&A3&R3&K3&F2&L3&B2&E3&W3&C2).
pose proof(below_trans _ _ _ _ J2 K3)as J3;pose proof(below_trans _ _ _ _ U2(YlHA _ _ _ hi Hh K3))as U3.
destruct(YlHB orig s3 r3(strlit "f3")3 _ hp fp sp arr _ l3 e3 hi out h3 M3 A3 Ord R3 ltac:(discriminate)ltac:(lia)Room Low U3(YlHH _ _ _ 3 _ _ _ ltac:(lia)Room Hc J3 D3)O3 ltac:(rewrite At by lia;lia)E3 W3)as(s4&r4&g3&a3&n3&x3&h4&M4&A4&R4&K4&F3&L4&B3&E4&W4&C3).
assert(V0:Y3e s4 "f0" g0 a0 n0 x0)by(unfold Y3e;rewrite L4,L3,L2 by discriminate;exact F0).
assert(V1:Y3e s4 "f1" g1 a1 n1 x1)by(unfold Y3e;rewrite L4,L3 by discriminate;exact F1).
assert(V2:Y3e s4 "f2" g2 a2 n2 x2)by(unfold Y3e;rewrite L4 by discriminate;exact F2).
destruct(YlH7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M4 V0 V1 V2 F3 E4)as((G0&G1&G2&G3) &S0&S1&S2&S3).
pose proof(rest_price s4 M4 _ _ _ E4 ltac:(discriminate)W4)as Last.
rewrite G0,YlFQ in C0;rewrite G1,YlFQ in C1;rewrite G2,YlFQ in C2;rewrite G3,YlFQ in C3.
split;[refine(YlHI _ _ _ _ _ _ _ _ _ S0 S1 S2 S3(B0 G0 _)(B1 G1 _)(B2 G2 _)(B3 G3 _)Sum);lia|unfold YlHJ;lia].
Qed.
Lemma YlHL(a b c d a' b' c' d':word 64):panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d]=panSem.RStruct[ValWord a';ValWord b';ValWord c';ValWord d'] ->a=a' /\c=c'.
Proof. intros[= -> -> -> ->];auto. Qed.
Lemma YlHM(a b a' b':word 64):panSem.RStruct[ValWord a;ValWord b]=panSem.RStruct[ValWord a';ValWord b'] ->b=b'.
Proof. intros[= -> ->];auto. Qed.
Definition YlHN:N:=Eval vm_compute in 200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+YlHJ.
Print YlHN.
Lemma YlHO j1 j2 j3 size c:j1<=1100+count_steps size ->j2<=1000+count_steps size+540*4 ->j3<=YlHJ ->size<=108 ->c<=200 ->c+j1+j2+j3<=YlHN.
Proof.
intros A B D E G;change YlHN with(200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+YlHJ).
unfold count_steps,count_base,count_rate in*;lia.
Qed.
Theorem YlHP {F}(s t:state 64 F)hp fp sp ptr rem out k:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->w2n ptr+w2n rem<=w2n hp ->evaluate(leaf_body,s)=(Some(panSem.Return out),t) ->source_work YA leaf_body s=Some k ->k<=YlHN.
Proof.
intros Map Arena Ord P N Bound Run W;rewrite leaf_shape in Run,W.
destruct(YXL _ _ _ _ _ _ _ _ Run W)as(it&z1&w1&_&Run1&W1& ->).
destruct(YXL _ _ _ _ _ _ _ _ Run1 W1)as(er&z2&w2&_&Run2&W2& ->).
lazymatch type of Run2 with evaluate(_,?x)=_=>set(start:=x)in*end.
destruct(YlH9 _ _ _ _ _ _ _ _ _(proj1 Map:code start=Yi)Run2 W2)as(vs&pc&ls&sh&value&parsed&j1&w3&Args&Look&Parse&J1&Run3&W3& ->).
assert(Vs:vs=[ValWord ptr;ValWord rem]).
{ unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,N;change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "p");FLOOKUP(locals s)(strlit "n")]=Some vs)in Args.
rewrite P,N in Args;injection Args as<-;reflexivity. }
subst vs;set(entry0:=set_locals ls(dec_clock start))in Parse,J1.
assert(Was:QtU.framed s entry0 hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaHR _ _ _ _ Look s entry0 parsed hp fp sp value Was Parse)as(Mp&_&Hp&_).
destruct(YaAq ptr rem value(YaAp ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&size&Shape&Lower&End).
pose proof Look as Known;unfold lookup_code in Known;rewrite YlFT in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
pose proof(run_paid F _ _ _ _ _ entry0 parsed[ValWord ptr;ValWord rem]value j1(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1100+YlFN f n) (YlFV F)YlFT Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Parse J1)as(f0&a0&n0&x0&Result&Jb).
rewrite Shape in Result;destruct(YlHL _ _ _ _ _ _ _ _ Result)as(<- & <-).
pose proof(YlHG tag size)as Lp;subst value.
set(before:=set_var(strlit "it")_(set_locals(locals start)parsed))in Run3,W3.
destruct(YlH8 _ _ _ before _ _ _(proj1 Mp)Run3 W3)as(w4&_&Run4&W4& ->).
destruct(YaZ8 _ _ _ _ _ _ _ _ _ Run4 W4)as(vs&b&l&rt&rv&sliced&q&j2&w5&A&Lookup&Slice&J2&Run5&W5& ->).
unfold YlHF in A;cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as<-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
pose proof Lookup as Known;unfold lookup_code in Known;rewrite YlFW in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in*end.
pose proof(run_paid F _ _ _ _ _ entry sliced[ValWord data;ValWord size]rv j2(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n) (YlFX F)YlFW Mp eq_refl eq_refl(fun w=>conj(fun _=>I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Slice J2)as(a1&n1&Result1&Jc).
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:w2n data+w2n size<=w2n hp)by lia.
destruct(YlGv entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len Fits Slice)as(count&m&Rv&Cm&Laid&Kept).
destruct(YbBo entry sliced hp fp sp _ Mp Hp Ord Slice)as(other&Eq&_&Frame).
rewrite Rv in Eq,Result1;pose proof(YlHM _ _ _ _ Eq);subst other;pose proof(YlHM _ _ _ _ Result1);subst n1 rv.
set(after:=set_var(strlit "sl")_(set_locals(locals before)sliced))in Run5,W5.
pose proof(YI _ _ _ _ Slice Mp)as Mc.
destruct(YlH8 _ _ _ after _ _ _(proj1 Mc)Run5 W5)as(w6&Four&Run6&W6& ->).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span&Ptr' &Ord' &_&_).
destruct(YXL _ _ _ _ _ _ _ _ Run6 W6)as(arr&finish&w7&V&Fields&W7& ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as<-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ar:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(m=4%nat)by(change(w2n(n2w 4:word 64))with 4 in Cm;lia);subst m.
destruct(YlHK(dec_clock entry)en finish(Yac hp(n2w(4*16)))fp sp hp data size(w2n data+w2n size)out w7 Mc Ptr' Ord' Ar Span(N.le_refl _)Fits Kept(YlGu _ sliced en _ _ _ _ _ _ Laid eq_refl)Fields W7)as(Small&Cost).
change(w2n(n2w 4:word 64))with 4 in Jc.
refine(N.le_trans _ _ _ _(YlHO j1 j2 w7(w2n size)200 ltac:(lia)Jc Cost Small(N.le_refl _))).
clear;unfold YA,YagK,YlHF,zeros;cbn[operand_steps List.fold_right];lia.
Qed.
End QdbA.
Module QdbB.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem Qar.
Import Qfl Qyl QaP Qot QbM.
Import QJ QdZH QdZG Qwh.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ QU Qay QbM Qao QT QN QQ Qds QrN.
Import QdJS QrN Q8A Qar Qdb3 QdZH QdZI QdbA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Fixpoint calm(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>false|Seq a b|If _ a b=>calm a&&calm b|Dec _ _ _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>calm q|_=>true end.
Definition jumps(r:option(panSem.result 64)):bool:=match r with Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Lemma YlHQ {F} e q:forall(s t:state 64 F)r,evaluate(While e q,s)=(r,t) ->jumps r=false.
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t r E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try(injection E as<- <-;reflexivity);destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;reflexivity|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try(injection E as<- <-;reflexivity);pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Lemma YlHR {F}:forall p,calm p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->jumps r=false.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[calm]in C;try solve[exact(YlHQ _ _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try apply andb_true_iff in C as[C1 C2].
all:repeat match type of E with|evaluate _=_=>eapply IH;[|exact E];assumption|(let(_,_):=evaluate _ in _)=_=>let R:=fresh "R" in match type of E with context[evaluate ?x]=>destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R end;cbv beta iota zeta in E|context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R end.
all:try solve[injection E as<- <-;first[reflexivity|eapply IH;[|eassumption];assumption]]. all:unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;reflexivity.
Qed.
Fixpoint surely(p:prog 64):bool:=match p with panLang.Return _=>true|Seq a b=>surely a||surely b|Dec _ _ _ q|DecCall _ _ _ _ q=>surely q|_=>false end.
Lemma YlHS {F}:forall p,surely p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->r<>None.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[surely]in C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match type of E with|evaluate _=_=>eapply IH;[|exact E];first[assumption|apply orb_true_iff in C as[C|C];[exfalso;eapply(IH _ C);[eassumption|reflexivity]|exact C]] |context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R end.
all:try solve[injection E as<- <-;first[discriminate|eapply IH;[|eassumption];assumption]].
Qed.
Example leaf_exits:calm leaf_body=true/\surely leaf_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YlHT {F}(s t:state 64 F)r:evaluate(leaf_body,s)=(r,t) ->ends r=true ->exists out,r=Some(panSem.Return out).
Proof.
intros E Ok;pose proof(YlHR _(proj1 leaf_exits)_ _ _ E)as J;pose proof(YlHS _(proj2 leaf_exits)_ _ _ E)as N0.
destruct r as[[]|];try discriminate Ok;try discriminate J;[eexists;reflexivity|contradiction].
Qed.
  Definition YlHU {F}(u:state 64 F):Prop:=exists hp fp sp ptr rem,YaH u hp fp sp/\YbD hp fp sp/\ Ya u(strlit "p")ptr/\Ya u(strlit "n")rem/\w2n ptr+w2n rem<=w2n hp.
Definition YlHV:pair_price:=(Some YlHN,YlCn).
Lemma leaf_paid {F}(valid:prog 64 ->state 64 F ->Prop):(forall u,valid leaf_body u ->mapped u ->YlHU u) ->pair_budget valid leaf_body YlHV.
Proof.
intros Ready s V M r t k E Nt W;unfold within;destruct(ends r)eqn:Ok.
- destruct(YlHT s t r E Ok)as(out& ->);destruct(Ready s V M)as(hp&fp&sp&ptr&rem&A&O&P&N0&B).
exact(YlHP s t hp fp sp ptr rem out k M A O P N0 B E W).
- exact(YlCt s r t k M E Nt W).
Qed.
Definition two_of(l:list(mlstring*pair_price))(f:mlstring):option pair_price:=match List.find(fun x=>bool_decide(fst x=f))l with Some x=>Some(snd x)|None=>option_map(fun n=>(Some n,n))(over cached f)end.
Definition YlHW l p:pair_price:=match pair_quote(fun _=>None)(two_of l)(Yh p)with Some v=>v|None=>(None,0)end.
Definition YlHX:=[(strlit "decode_account_from_leaf",YlHV)].
Definition YlHY:pair_price:=Eval vm_compute in YlHW YlHX guestFn_ws_get_account_optional.
Definition YlHZ:=(strlit "ws_get_account_optional",YlHY)::YlHX.
Definition YlHa:pair_price:=Eval vm_compute in YlHW YlHZ guestFn_ws_storage_root_of.
Definition YlHb:=(strlit "ws_storage_root_of",YlHa)::YlHZ.
Definition YlHc:pair_price:=Eval vm_compute in YlHW YlHb guestFn_cache_get_root.
Definition YlHd:=(strlit "cache_get_root",YlHc)::YlHb.
Print YlHY.
Print YlHa.
Print YlHc.
Print optional_cost.
Print root_cost.
Print cache_cost.
  Lemma YlHe {F}(valid:prog 64 ->state 64 F ->Prop)l f args p sh v:pair_env valid(two_of l) ->FLOOKUP Yi f=Some(args,(p,sh)) ->pair_budget valid p v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros E D B g args' q sh' w D' Q;unfold two_of in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;cbn[snd]in Q;injection Q as<-;exact B.
- exact(E _ _ _ _ _ D' Q).
Qed.
Lemma YlHf {F}(valid:prog 64 ->state 64 F ->Prop)l f d v:YlGJ valid ->pair_env valid(two_of l) ->FLOOKUP Yi f=Some(match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end,(Yh d,One)) ->pair_quote(fun _=>None)(two_of l)(Yh d)=Some v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros Dn E D Q;refine(YlHe valid l f _ _ _ v E D(YlGb valid _ _ Dn E _ v _ Q)).
generalize(Yh d);fix IH 1;intros p;destruct p;cbn;auto.
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;auto.
Qed.
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Rows:Yhi root start(over cached).
Hypothesis Ready:forall u,reached root start leaf_body u ->mapped u ->YlHU u.
Theorem YlHg:pair_env(reached root start)(two_of YlHd).
Proof.
assert(E0:pair_env(reached root start)(two_of[])).
{ intros f args p sh v D Q;cbn in Q;destruct(over cached f)as[n|]eqn:L;[|discriminate Q];injection Q as<-;exact(YlGd root start p n(Rows _ _ _ _ _ D L)). }
assert(E1:pair_env(reached root start)(two_of YlHX))by exact(YlHe _ _ _ _ _ _ _ E0 account_decl(leaf_paid _ Ready)).
assert(E2:pair_env(reached root start)(two_of YlHZ))by(refine(YlHf _ _ _ guestFn_ws_get_account_optional _(YlGc root start)E1 _ _);vm_compute;reflexivity).
assert(E3:pair_env(reached root start)(two_of YlHb))by(refine(YlHf _ _ _ guestFn_ws_storage_root_of _(YlGc root start)E2 _ _);vm_compute;reflexivity).
refine(YlHf _ _ _ guestFn_cache_get_root _(YlGc root start)E3 _ _);vm_compute;reflexivity.
Qed.
  Definition failing(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma YlHh p n m extra:pair_budget(reached root start)p(Some n,m) ->m<=n+extra ->calm p=true ->surely p=true ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=n+failing r extra.
Proof.
intros B Le C1 C2 s r t k At M E Nt W;pose proof(B s At M r t k E Nt W)as H;unfold within in H.
pose proof(YlHR _ C1 _ _ _ E)as J;pose proof(YlHS _ C2 _ _ _ E)as N0.
destruct r as[[]|];cbn in*;try discriminate J;try contradiction;lia.
Qed.
Definition normal(v:pair_price):N:=match fst v with Some n=>n|None=>0 end.
Theorem YlHi name d v extra:List.In(name,d,v)[(strlit "ws_get_account_optional",guestFn_ws_get_account_optional,YlHY);(strlit "ws_storage_root_of",guestFn_ws_storage_root_of,YlHa);(strlit "cache_get_root",guestFn_cache_get_root,YlHc)] ->snd v<=normal v+extra ->forall s r t k,reached root start(Yh d)s ->mapped s ->evaluate(Yh d,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh d)s=Some k ->k<=normal v+failing r extra.
Proof.
intros In Le.
assert(B:pair_budget(reached root start)(Yh d)v).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]].
- refine(YlHg(strlit "ws_get_account_optional")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlHg(strlit "ws_storage_root_of")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlHg(strlit "cache_get_root")_ _ One _ _ _);vm_compute;reflexivity. }
assert(S:v=(Some(normal v),snd v) /\calm(Yh d)=true/\surely(Yh d)=true).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]];vm_compute;repeat split. }
destruct S as(S&C1&C2);rewrite S in B;exact(YlHh _ _ _ extra B Le C1 C2).
Qed.
End Readers.
End QdbB.
Module QdbC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qhj Qem Qzm Qm0.
Local Opaque root_lookup.
Import QJ QeQ Qao Qg2 QaP Qm0.
Local Opaque root_lookup.
Import QdYQ.
Import QdZ0 Qdb2 Qwh.
Definition reserve:N:=160000000000000.
Definition readers a b c:=fast_price(strlit "cache_get_root")c(fast_price(strlit "ws_storage_root_of")b(fast_price(strlit "ws_get_account_optional")a(over sharper))).
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:Yhi root start(over sharper).
Definition on_return p a:=forall(s:state 64 F)v t k,reached root start p s ->mapped s ->evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YA p s=Some k ->k<=a.
Lemma YlHj price name ps p sh n high:YlCW root start reserve price ->FLOOKUP Yi name=Some(ps,(p,sh)) ->over sharper name=Some high ->high<=reserve ->on_return p n ->YlCW root start reserve(fast_price name n price).
Proof.
intros Base D A Fits Cost f args body rt a L Q;unfold fast_price in Q.
destruct(bool_decide(f=name))eqn:H;[|exact(Base _ _ _ _ _ L Q)].
apply bool_decide_spec in H;subst f;rewrite D in L;injection L as<- <- <-;injection Q as<-.
intros s r t k R M E Nt W.
pose proof(Env _ _ _ _ _ D A s _ _ _ R M E Nt W)as B.
destruct r as[[]|];cbn[YlCV];try lia.
exact(N.le_trans _ _ _(Cost _ _ _ _ R M E W)(N.le_add_r _ _)).
Qed.
Lemma YlHk a b c:on_return(Yh guestFn_ws_get_account_optional)a ->on_return(Yh guestFn_ws_storage_root_of)b ->on_return(Yh guestFn_cache_get_root)c ->YlCW root start reserve(readers a b c).
Proof.
intros A B C;unfold readers.
refine(YlHj _ _[(strlit "cache",One);(strlit "addr",One)]_ One _ QdZI.cache_cost _ _ _ _ C).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(YlHj _ _[(strlit "addr",One)]_ One _ QdZI.root_cost _ _ _ _ B).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(YlHj _ _[(strlit "addr",One)]_ One _ QdZI.optional_cost _ _ _ _ A).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
exact(YlCX _ _ reserve _ Env).
Qed.
Hypothesis Rows:Yhi root start(over QdZI.cached).
Hypothesis Ready:forall u,reached root start(Yh guestFn_decode_account_from_leaf)u ->mapped u ->QdbB.YlHU u.
Definition shade:=readers 10446082076238 10446082076252 11701944753454.
Lemma readers_ready:YlCW root start reserve shade.
Proof.
apply YlHk.
- intros s v t k R M E W.
refine(QdbB.YlHi root start Rows Ready(strlit "ws_get_account_optional")guestFn_ws_get_account_optional QdbB.YlHY reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdbB.YlHi root start Rows Ready(strlit "ws_storage_root_of")guestFn_ws_storage_root_of QdbB.YlHa reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdbB.YlHi root start Rows Ready(strlit "cache_get_root")guestFn_cache_get_root QdbB.YlHc reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;right;left;reflexivity.
+vm_compute;discriminate.
Qed.
End Readers.
End QdbC.
Module QdbD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3 Qlw QrN Q8A.
Import IRBackCapDecoderItems QMo QvH Qab Qk7 Q7t.
Import QdYV QdYW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTu.
Import Qad QaQ Q23 QAr Qr9 QbTi QAT QdYX.
  Definition YlHl(m:YxU) (kinds:word 64->trie_block_kind) (live:word 64->Prop):Prop:=forall x,live x ->kinds x=extension_block ->theWord(m(x+n2w 48)%w)=n2w 0 \/live(theWord(m(x+n2w 48)%w)) /\theWord(m(theWord(m(x+n2w 48)%w)))<>n2w 2.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(Q23.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(Q23.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(Ylx kinds live)(memory s).
Hypothesis Key:YzC s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+Yc6(kinds x)<=w2n Yy.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kinds a)<=w2n b \/w2n b+Yc6(kinds b)<=w2n a.
Hypothesis Edge:YlHl(memory s)kinds live.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YZF YBy).
Lemma graph_step pos node f r t k:w2n pos<=L ->YfX live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YA loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\YfX live node' /\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YA loop(set_clock f' (placed s pos' node'))=Some h/\h+4<=k/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YQb+4+h/\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YA loop)with 4 in*.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YA loop)with 4 in W.
destruct(eval st YZF)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YBy,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA YBy(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(Q23.placed_env F s pos node nibs n E).
destruct(YlB8 F _ _ W0 pos node nibs n res j M' (YB4 F s)E' Le B nt J)as[Cap Next].
rewrite<-YaO,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIN YaIA YBy eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Ykh]in W;destruct(Yaz YA loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIH YQh YBy eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,Q23.placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YQh(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yam YZF u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaO in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YTH)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIL;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YTH(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold Q23.placed;rewrite<-YaIJ;apply YaIK;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIE x(dec_clock st)u N0 P0 B).
unfold st,Q23.placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:YfX live node').
{ assert(Cu:YgFp(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,Q23.placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split; [exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgG1(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x&y&Nx&Lx&_).
unfold Ya in Nx;change(strlit "node")with YTH in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|split;[lia|]]]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Local Abbreviation C:=(YQb+4).
Definition flag(x:word 64):N:=if bool_decide(theWord(memory s x)=n2w 2/\x<>n2w 0)then 0 else C.
Lemma YlHm x:flag x<=C.
Proof. unfold flag;destruct(bool_decide _);[apply N.le_0_l|apply N.le_refl]. Qed.
Lemma YlHn node node':YfX live node ->ordinaryDomain node ->three_cells W0 node node' ->flag node=0/\flag node'=C.
Proof.
intros Lv D(_&_&_&Tag&_&Next);destruct Lv as[->|Lv];[exfalso;exact(YlBK D)|].
destruct(Graph node Lv)as(Tg&_);unfold YgM,Q23.W0 in Tag,Next;cbn[wm]in Tag,Next.
change(theWord(memory s node)=n2w 2)in Tag;change(theWord(memory s(node+n2w 48)%w)=node')in Next.
assert(K:kinds node=extension_block).
{ assert(Same:Ynl(kinds node)=n2w 2)by(rewrite<-Tg;exact Tag);destruct(kinds node);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)]. }
pose proof(Edge node Lv K)as Rule;rewrite Next in Rule;unfold flag;split.
- destruct(bool_decide _)eqn:B;[reflexivity|exfalso].
assert(Q:theWord(memory s node)=n2w 2/\node<>n2w 0)by(split;[exact Tag|intros ->;exact(YlBK D)]).
apply(proj2(bool_decide_spec _))in Q;rewrite Q in B;discriminate B.
- destruct(bool_decide _)eqn:B;[exfalso|reflexivity];apply bool_decide_spec in B as(T&Z);destruct Rule as[R|(_&R)];[exact(Z R)|exact(R T)].
Qed.
Definition graph_total:N:=8+P+(1000+C)*L+C.
Definition onward(x:word 64*word 64):N:=(1000+C)*w2n(snd x)+flag(fst x).
Theorem graph_loop_work pos node f r t k:w2n pos<=L ->YfX live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YA loop(set_clock f(placed s pos node))=Some k ->k<=graph_total.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YA loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L/\YfX live(fst x)) (fun _=>False)graph_total 0 onward)with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&_&St&Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed Edge;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold ProofBatch0163.QdYW.YlB9 in*;cbn[fst snd]in*.
pose proof(YlHm nd)as Fn.
destruct(graph_step ps nd g o v h Fits Lv Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lv' &Lt&Run' &W' &More&Pay)].
{ left;unfold onward,graph_total;cbn[fst snd].
assert((1000+C)*w2n ps<=(1000+C)*L)by(apply N.mul_le_mono_l;exact Fits);lia. }
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
left;unfold onward;cbn[fst snd];destruct Pay as[Pay|(-> &Pay&T)].
+assert(Q:w2n ps+1<=w2n pos')by lia.
assert((1000+C)*(w2n pos')=(1000+C)*(w2n ps)+(1000+C)*(w2n pos'-w2n ps))by(rewrite<-N.mul_add_distr_l;f_equal;lia).
assert(C<=C*(w2n pos'-w2n ps))by(rewrite<-(N.mul_1_r C)at 1;apply N.mul_le_mono_l;lia).
rewrite(N.mul_add_distr_r 1000 C(w2n pos'-w2n ps))in*;lia.
+destruct(YlHn nd node' Lv D0 T)as(F0&F1);rewrite F0,F1;lia.
- destruct path as[|x path];[cbn[List.length]in Cost;lia|exfalso;exact(St x(or_introl eq_refl))].
Qed.
End Loop.
Definition graph_price(L:N):N:=20+(8+walk_round L+(1000+(YQb+4))*L+(YQb+4)).
Theorem graph_walk_work(s:state 64 F)nb n L kinds live root:YlBJ(memory s)kinds live ->YlHl(memory s)kinds live ->YfX live root ->Ya s(strlit "node")root ->YzC s nb(w2n n) ->mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->QbT.Ybq s(Yh guestFn_trie_walk) (graph_price L).
Proof.
intros(Graph&Below&Apart)Edge Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YQh One(panLang.Const(n2w 0)) (Seq(While YZF YBy) (panLang.Return YaIQ)))in E,W.
set(total:=8+walk_round(w2n n)+(1000+(YQb+4))*w2n n+(YQb+4)).
assert(Mono:total<=8+walk_round L+(1000+(YQb+4))*L+(YQb+4)).
{ unfold total;clear -Le.
assert(A:walk_round(w2n n)<=walk_round L)by(unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le).
assert(B:(1000+(YQb+4))*w2n n<=(1000+(YQb+4))*L)by(apply N.mul_le_mono_l;exact Le).
revert A B;generalize(walk_round(w2n n)) (walk_round L) ((1000+(YQb+4))*w2n n) ((1000+(YQb+4))*L)YQb;intros;lia. }
enough(H:k<=2+(1+total+5)).
{ unfold graph_price;revert Mono;generalize(8+walk_round L+(1000+(YQb+4))*L+(YQb+4));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIQ))).
eapply Ypt;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIR;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YQh(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Yc8 x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(Yc8 x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YTH=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold Q23.placed;rewrite<-YaIJ;apply YaIK;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(graph_loop_work st nb n kinds live M Env Fx Graph Key Edge(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition graph_64:N:=Eval vm_compute in graph_price 64.
Print graph_64.
End QdbD.
Module QdbE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr Qr9 QAT.
Import alist finite_map.
Import QdYX QnR Qqj QcB Qc1 Qbe.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qan Qaa QaSw QJe QdbD.
Open Scope N_scope.
  Definition slab_forest {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaF=Some(ValWord nib) /\ Yb5 s YcZ YcY YG/\ memory s(ws+n2w 24)%w=Word child/\holds(Ylx kinds live)(memory s) /\ ((YfX live child/\YlHl(memory s)kinds live) /\(forall n,live n ->w2n ws+40<=w2n n/\w2n n+Yc6(kinds n)<=w2n top) /\ (forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kinds a)<=w2n b \/w2n b+Yc6(kinds b)<=w2n a) /\ w2n ws+40<=w2n top/\w2n top<=w2n Yy/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws).
Lemma slab_move {F}(s t:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live -> (forall key,List.In key YiO ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->slab_forest t ws top child nib kinds live.
Proof.
intros(W&N& (K1&K2&K) &C&G&R)Gl Me.
pose proof R as((Lc&Edge) &Fit&_&Room&_);pose proof(w2n_lt top)as T.
assert(In:forall n(a:word 64),live n ->w2n n<=w2n a ->w2n a+8<=w2n n+Yc6(kinds n) ->memory t a=memory s a).
{ intros n a Lv A B;destruct(Fit n Lv)as(F1&F2);apply Me;lia. }
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yq by lia;lia|rewrite Yq by lia;lia]|split;[|split;[split;[exact Lc|]|exact(proj2 R)]]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(Lo&Hi);destruct(YlBV kinds live top a n Lv Hi At)as(X&Y);apply Me;lia.
intros x Lx Kx;pose proof(proj2(Fit x Lx))as Fx;rewrite Kx in Fx;cbn[Yc6]in Fx.
assert(Ex:memory t(x+n2w 48)%w=memory s(x+n2w 48)%w).
{ apply(In x _ Lx);rewrite Yq by lia;[lia|rewrite Kx;cbn[Yc6];lia]. }
rewrite Ex;destruct(Edge x Lx Kx)as[Z|(Lv&Tag)];[left;exact Z|right;split;[exact Lv|]].
set(c:=theWord(memory s(x+n2w 48)%w))in*;pose proof(YkQ(kinds c))as Mc.
rewrite(In c c Lv ltac:(lia)ltac:(lia));exact Tag.
Qed.
Lemma slab_graph {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlBJ(memory s)kinds live.
Proof.
intros(_&_&_&_&G&_&Fit&Apart&_&Lim&_);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
Lemma YlHo {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlHl(memory s)kinds live.
Proof. intros(_&_&_&_&_& (_&E) &_);exact E. Qed.
End QdbE.
Module QdbF.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw Qg3 QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3 QaY QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab QKp Q7t.
Import Qaj Qam Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qc1 Q9k Qbe QVE.
Import Qad QbIt QCw QVE QaY Qbe Q9k QAT Q23 QdYX QdYY QJe QdbD QdbE Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Local Abbreviation kept:=(@QaY.discard).
Lemma work_most(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma flat_return(s:state 64 F)e:work s(panLang.Return e) (YA(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl. Qed.
Lemma look_known:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookb,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma nibs_known:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma steps_known:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  Lemma entered(s:state 64 F)f args body ls rt ps b sh vs:panSem.code s=Yi ->FLOOKUP Yi f=Some(ps,(b,sh)) ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->body=b/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof.
intros C D Ev(vs0&Args&L&_);rewrite Ev in Args;injection Args as<-;rewrite C in L;unfold lookup_code in L;rewrite D in L.
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma loaded_field(u:state 64 F)ws v:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) ->eval u(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]))=Some v ->v=panSem.Val(memory u(ws+n2w 24)%w).
Proof.
intros W E.
assert(A:eval u(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)])=Some(ValWord(ws+n2w 24)%w)).
{ exact(YdQ u(strlit "ws")ws 24 W). }
cbn[eval]in E;cbn[eval]in A;rewrite A in E;cbn in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition look_price:N:=Eval vm_compute in YlBG+graph_64+100.
Theorem look_forest_work(e:state 64 F)ws top child nib kinds live key:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb look_price.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lim&Fr&Nw).
pose proof(w2n_lt ws)as Tw.
refine(work_most e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(YlBT(strlit "key_to_nibbles")_ e _ body ls rt YlBG(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaF)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as<-;cbn[YlBH].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaF);rewrite N0;reflexivity. }
destruct(Qjy.call_none _ _ _ _ Eu)as(b&ls&rt&v&z&En&Run&Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)nibs_known Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YaGK e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz&Mz).
pose proof(YcEO e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:YzC u nib 64).
{ rewrite Back;exact Pz. }
pose proof(slab_move e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaF);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)steps_known Args2 En2)as(-> & ->).
match goal with|- QbT.Ybq ?x _ _=>set(e2:=x)end.
exact(graph_walk_work F e2 nib(n2w 64)64 kinds live child(slab_graph u ws top child nib kinds live Fu) (YlHo u ws top child nib kinds live Fu) (proj1 Lc)eq_refl Pu Mu eq_refl eq_refl ltac:(vm_compute;discriminate)).
- vm_compute;discriminate.
Qed.
Lemma alloc_known:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Definition leaf_price:N:=Eval vm_compute in look_price+hash_steps+1000.
Lemma globals_step(s z:state 64 F):Yx z=Yx s ->memory z=memory s/\globals z=globals s.
Proof. intro E;split;[exact(f_equal fst E)|exact(f_equal snd E)]. Qed.
Theorem leaf_forest_work(e:state 64 F)ws top child nib kinds live hp addr:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "addr")addr ->Yn e hp ->w2n top<=w2n hp ->w2n hp<=w2n Yy ->work e leafb leaf_price.
Proof.
intros M Fo Ad Hp Top Lim.
pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lt&Fr&Nw).
refine(work_most e _ _ _(flat_bind e _ _ _ _ _ _ _ _ _)_).
{ intros body ls rt En;exact(YlBU(strlit "heap_mark")e _ body ls rt 100(YhxL F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_&Mg);destruct(globals_step e z Mg)as(Mz&Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YI _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YlBU(strlit "alloc")s1 _ b1 l1 r1 100(YKj F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)alloc_known eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(Yd8 e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p&Hp1&Grow&Q1& -> &Mz1&Gz1).
assert(p=hp)as ->.
{ change(FLOOKUP(globals s1)(strlit "heap_ptr")=Some(ValWord p))in Hp1;rewrite G1 in Hp1;unfold Yn in Hp;rewrite Hp in Hp1;now injection Hp1. }
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
set(s2:=set_var _(ValWord hp) (set_locals(locals s1)z1)).
assert(M2:mapped s2)by exact(YI _ _ _ _ Run1 M1).
assert(E2:memory s2=memory e)by(transitivity(memory z1);[reflexivity|rewrite Mz1;exact E1]).
assert(G2:forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals s2)key=FLOOKUP(globals e)key).
{ intros key Ne;change(globals s2)with(globals z1);rewrite Gz1,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;apply Ne;congruence|].
change(FLOOKUP(globals s1)key=FLOOKUP(globals e)key);now rewrite G1. }
assert(F2:slab_forest s2 ws top child nib kinds live).
{ refine(slab_move e s2 ws top child nib kinds live Fo _(fun a _ _=>f_equal(fun m=>m a)E2)).
intros key I;apply G2;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(A2:FLOOKUP(locals s2)(strlit "addr")=Some(ValWord addr)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "addr")=Some(ValWord addr)).
rewrite !FLOOKUP_UPDATE;repeat destruct(decide _)as[Bad|_];try discriminate Bad;exact Ad. }
assert(H2:FLOOKUP(locals s2)(strlit "h")=Some(ValWord hp)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "h")=Some(ValWord hp)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction]. }
refine(flat_seq s2 _ _ _ _(flat_call s2 _ _ _ _(or_intror eq_refl)_)_).
{ intros b3 l3 r3 En3.
refine(YlBT(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as<-;unfold priced;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ YlBS)). }
intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M2).
pose proof(YfP0 s2 u _ _(proj1 M2)Eu)as Gu.
destruct(Qjy.call_none _ _ _ _ Eu)as(_&_&_&_&zu&_&_&Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2&_& (Ks&Kp&Als&Alp&Sp1&Sp2) &_).
assert(Fu:slab_forest u ws top child nib kinds live).
{ refine(slab_move s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(Ybnh s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);pose proof(w2n_lt Yy);lia. }
pose proof Fu as(Wu&_&_&Cu&_).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4&Av&_);cbn[extra.OPT_MMAP]in Av|- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(loaded_field u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)look_known Args4 En4)as(-> & ->).
match goal with|- QbT.Ybq ?x _ _=>set(e4:=x)end.
refine(look_forest_work e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YI _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YlBU(strlit "heap_release")s5 _ b5 l5 r5 100(YhxM F)M5 En5). }
intros u5 _;apply flat_return. }
vm_compute;discriminate.
Qed.
End Leaf.
Print look_price. Print leaf_price.
End QdbF.
Module QdbG.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qyl QaP QbT QbM.
Import QJ QdZH QdZG Qwh.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds QrN.
Import QdJS QrN Q8A Qdb3 QdZH QdZI QdbB.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition YlHp:pair_price:=(Some QdbF.leaf_price,QdbF.leaf_price).
Definition YlHq:=[(strlit "ws_account_leaf",YlHp);(strlit "decode_account_from_leaf",YlHV)].
Definition YlHr:pair_price:=Eval vm_compute in YlHW YlHq guestFn_ws_get_account_optional.
Definition YlHs:=(strlit "ws_get_account_optional",YlHr)::YlHq.
Definition YlHt:pair_price:=Eval vm_compute in YlHW YlHs guestFn_ws_storage_root_of.
Definition YlHu:=(strlit "ws_storage_root_of",YlHt)::YlHs.
Definition YlHv:pair_price:=Eval vm_compute in YlHW YlHu guestFn_cache_get_root.
Definition YlHw:=(strlit "cache_get_root",YlHv)::YlHu.
Print YlHr.
Print YlHt.
Print YlHv.
  Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Rows:Yhi root start(over cached).
Hypothesis Ready:forall u,reached root start leaf_body u ->mapped u ->YlHU u.
Hypothesis Looks:forall u,reached root start(Yh guestFn_ws_account_leaf)u ->mapped u ->QbT.Ybq u(Yh guestFn_ws_account_leaf)QdbF.leaf_price.
Theorem YlHx:pair_env(reached root start)(two_of YlHw).
Proof.
assert(E0:pair_env(reached root start)(two_of[])).
{ intros f args p sh v D Q;cbn in Q;destruct(over cached f)as[n|]eqn:L;[|discriminate Q];injection Q as<-;exact(YlGd root start p n(Rows _ _ _ _ _ D L)). }
assert(D1:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
assert(E1:pair_env(reached root start)(two_of YlHq)).
{ refine(YlHe _ _ _ _ _ _ _(YlHe _ _ _ _ _ _ _ E0 account_decl(leaf_paid _ Ready))D1 _).
exact(YlGd root start(Yh guestFn_ws_account_leaf)QdbF.leaf_price(fun s r t k At M=>Looks s At M r t k)). }
assert(E2:pair_env(reached root start)(two_of YlHs))by(refine(YlHf _ _ _ guestFn_ws_get_account_optional _(YlGc root start)E1 _ _);vm_compute;reflexivity).
assert(E3:pair_env(reached root start)(two_of YlHu))by(refine(YlHf _ _ _ guestFn_ws_storage_root_of _(YlGc root start)E2 _ _);vm_compute;reflexivity).
refine(YlHf _ _ _ guestFn_cache_get_root _(YlGc root start)E3 _ _);vm_compute;reflexivity.
Qed.
  Theorem YlHy name d v extra:List.In(name,d,v)[(strlit "ws_get_account_optional",guestFn_ws_get_account_optional,YlHr);(strlit "ws_storage_root_of",guestFn_ws_storage_root_of,YlHt);(strlit "cache_get_root",guestFn_cache_get_root,YlHv)] ->snd v<=normal v+extra ->forall s r t k,reached root start(Yh d)s ->mapped s ->evaluate(Yh d,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh d)s=Some k ->k<=normal v+failing r extra.
Proof.
intros In Le.
assert(B:pair_budget(reached root start)(Yh d)v).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]].
- refine(YlHx(strlit "ws_get_account_optional")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlHx(strlit "ws_storage_root_of")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlHx(strlit "cache_get_root")_ _ One _ _ _);vm_compute;reflexivity. }
assert(S:v=(Some(normal v),snd v) /\calm(Yh d)=true/\surely(Yh d)=true).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]];vm_compute;repeat split. }
destruct S as(S&C1&C2);rewrite S in B;exact(YlHh root start _ _ _ extra B Le C1 C2).
Qed.
End Readers.
End QdbG.
Module QdbH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QbT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm QbT QJ QeQ Qg2 QaP Qm0 QdYQ QdZ0 Qdb2 Qwh.
Import QdbC QdbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
  Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:Yhi root start(over sharper).
Hypothesis Rows:Yhi root start(over QdZI.cached).
Hypothesis Ready:forall u,reached root start(Yh guestFn_decode_account_from_leaf)u ->mapped u ->QdbB.YlHU u.
Hypothesis Looks:forall u,reached root start(Yh guestFn_ws_account_leaf)u ->mapped u ->QbT.Ybq u(Yh guestFn_ws_account_leaf)QdbF.leaf_price.
Definition YlHz:=readers 331898 331912 1255863009114.
Lemma YlI0:YlCW root start reserve YlHz.
Proof.
apply(YlHk root start Env).
- intros s v t k R M E W.
refine(QdbG.YlHy root start Rows Ready Looks(strlit "ws_get_account_optional")guestFn_ws_get_account_optional QdbG.YlHr reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdbG.YlHy root start Rows Ready Looks(strlit "ws_storage_root_of")guestFn_ws_storage_root_of QdbG.YlHt reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdbG.YlHy root start Rows Ready Looks(strlit "cache_get_root")guestFn_cache_get_root QdbG.YlHv reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;right;left;reflexivity.
+vm_compute;discriminate.
Qed.
End Readers.
End QdbH.
Module QdbI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT Qcb Qai QJ QY QN QG QkP.
Import words.
Import QkP Qby QaH Qai.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import QG QaA Qak QQ QY Qdi QaX Qac Qah QaT QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qcb Qat QfS QaE Qa9 QbX Qq9 QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qc4 QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas Qcb QaE Qat Qby Qai QN QT QJ QU QG QQ QY QaX Qac Qah QaT Qab QbX Qq9.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qc4 Qq9 QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qcb Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import QsO Qj5 Qgr Qgy.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qd5 Qb8 QaH QT QU QaA Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb Qdi QzZ Qah QfF QUk QgM QbX Qq9 Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu QyS QaE Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab QaA Qak QU.
Import Qap FrameIterationWork.
Import QY QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import Q8q.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj Qc4 QfS QLA QFD QdO QEC QMa QaM Qdi QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qac Qah QU.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj QaA Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak QaA Qpd Qgs QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QsO Qgr Qsm Qgy Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII QkP Qh5.
Import Qcpy Qq5.
Import Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qak Qac QeV QeP QdO Qab Qdi QdK QaQ QT QU Qcb QQ QJ QN QaA QED Qat QiN QaE Qas QG QY Qai QaT Qtp Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Qhv QSB Qe8 Qd5 Qc4 QbY Qp1 QlG QSa QxA QXq QPz QcqK Qsj.
Import QQb QcqP QaE QG QJ QN QT QU QQ Qac QY Qah Qai Qak QdK QbY Qp1 QlG Qc4 Qcb QtR QAV QeV QxA Qh5 QcqL QcqM.
Import QAV QtR QY9 QcqI QaX QeV Qd5 QdK Qc4 QaYu QlG.
Import QaYw.
Import Qc3m.
Import Qc3o QaZc QiE QaYF Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3c Qc3q Qc3p QQb.
Import Qa9.
Import QcK QaQ QU Qdi QaA Qah QED QT4 QY Qak Qdc Qlc QaoK QsO QdO Qqh QJ Qab QQ QG QN QT Qac QeP QaT QcvS QcvU Qctd Qcb Qat QdE8 Qr5 QaE QcqK QPz QcqJ QcJ QdEE QcvM QdDs QdDt QdDu.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal.
Import Qc3x Qc3k.
Import SiteTracker Qq2 QXq Qp1.
Import Qyj Qsj Qhv QSa QkP QdE9 QdDo QdEF Qai QaM Qgy QdE7 QdEB QdEC QdEG QdEH QdEP QdEe QdF0 QdFw.
Import QdG0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yae:=(Yh guestFn_process_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation rootbody:=(Yh guestFn_compute_state_root).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example list_after_requests:let f:=strlit "build_block_access_list_rlp" in QdDo.mentions f Yuh||QdDo.mentions f YuT=true/\QdDo.mentions f YjF=false/\QdDo.mentions f YCB=false/\QdDo.mentions f Ygk=false/\ QdDo.mentions f Qc4.fresh_tx_call=false/\QdDo.mentions f YpM=false/\QdDo.mentions f Yeb=false/\QdDo.mentions f YDJ=false/\ QdDo.mentions f Yh8=false/\QdDo.mentions f Yuh=false.
Proof. repeat split;vm_compute;reflexivity. Qed.
  Theorem YlI1 input ctxt s0 k high b caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=QG.entry_call in YC root start high ->YB root start high ->YbI start high ->Yfe start(high+1) ->transaction_low_words start(high+1) ->reached root start YaM b ->lreach YaM b list_site caller ->high+1<=clock caller ->exists bo arr pl rows n bs cell log,beacon_entered b(high+1) /\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\Ya b(strlit "pl")pl/\w2n cell+8<=w2n bs/\ YbR caller bo arr pl rows n bs cell/\FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\w2n log+YP<=w2n bo/\ low_kept start cell b caller/\YjA start caller/\Ylr start caller bo arr pl rows n bs cell.
Proof.
intros D start root U0 P0 Seeds Txs TxLow Rb L Tc;pose proof YkB5 as Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC root start(high+1)).
{ intros p st f args0 bd ls sh Full R Call Entry Time A0;exact(U0 p st f args0 bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB root start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as BeaconLow.
pose proof(Yk4D input ctxt s0 k high D U0 P0 Seeds)as Inputs.
destruct list_after_requests as(N0&N1&N2&N3&N4&N5&N6&N7&N8&N9).
destruct(request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b list_site caller _[]Rb L Here Tc N0 N1 N2 N3 N4 N5 N6 N7 N8)as(Entered&w&bo&arr&pl&rows&n&bs&cell& (Plb&Places&_) &Rw& (Cw&LowW) &Lw).
pose proof Places as(_&_&_&_&_&_&CellBs&_&KeyLo&BlockLow).
change request_site with(Seq Yuh YuT)in Lw,Rw.
destruct(Yza _ _ _ _ _ _ _ Lw Here N9)as(y&Req&Ly).
assert(Rroot:reached YaM b Yuh w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Rb Rroot)as Rq.
pose proof(path_mapped _ _ _ _ M Rq)as Mw.
destruct(YbP _ _ _ _ _ Req Logic.I)as(vs1&pc1&ls1&rt1&rv1&mid&Vals1&Look1&Body1&_&Ey).
assert(Fr:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yg5,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mw)Fr Look1)as ->.
assert(Entry1:QJ.entry_call w(strlit "process_general_purpose_requests")[]Yg5 ls1 rt1)by(exists vs1;exact(conj Vals1(conj Look1(YkD _ _ _ _ Req)))).
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rroot(conj eq_refl eq_refl)Entry1)as Act1.
pose proof(Qsj.count_frame start bo arr pl rows n bs cell BlockLow KeyLo w(set_locals ls1(dec_clock w))Mw eq_refl Cw)as(Se&Ze).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_&_&_&LogBo&_) &_).
pose proof(list_site_state y caller list_site[]Ly Here)as ->.
assert(Tm:high+1<=clock mid)by(rewrite Ey in Tc;exact Tc).
pose proof Places as(b1&Rb1&_&Ws0&Bsb&_).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
destruct(witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws0 Bsb Entered)as(Room&Top).
destruct(Yk4R input ctxt s0 k high b _ mid rv1 bo arr pl rows n bs cell log(w2n cell+24)D U0 P0 Seeds Inputs Places Rb Act1 Body1 Tm ltac:(lia)Top Ze Se Log)as(Sm&Keep).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Act1))as Me.
pose proof(YI _ _ _ _ Body1 Me)as Mm.
pose proof(request_state_frame start mid y bo arr pl rows n bs cell KeyLo Mm ltac:(rewrite Ey;reflexivity)Sm)as Sy.
assert(LowM:low_kept start cell b mid).
{ refine(low_kept_trans start b _ mid cell LowW _);intros a Spot Le;exact(Keep a(proj1 Spot)ltac:(lia)). }
assert(Journal:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(journal_run Yg5 _ mid _(proj1 Me)ltac:(vm_compute;reflexivity)Body1);exact Log. }
assert(Whole:YjA start mid).
{ destruct(ProofBatch0152.QdEF.YfCR Yg5 ltac:(right;right;now left))as(_&_&_&C4&C5).
pose proof Sm as((CatM&_&LinkM&_) &_).
refine(Yk4W input ctxt s0 k b high _ mid Yg5 rv1 bo arr pl rows n bs cell cell D U P Rb Entered Act1 Body1 C4 C5 Ws0 LowM _ CatM LinkM).
exact(Yk4V input ctxt s0 k(high+1)Yuh w _[]Yg5 ls1 rv1 mid D U P Rq(conj eq_refl eq_refl)ltac:(right;right;now left)(reached_trans _ _ _ _ _ _ Rb Act1)ltac:(right;right;now left)Body1 Tm). }
exists bo,arr,pl,rows,n,bs,cell,log;split;[exact Entered|split;[exact Ws0|split;[exact Bsb|split;[exact Plb|split;[exact CellBs|split;[|split;[|split;[exact LogBo|split]]]]]]]].
- exact(proj1(proj1 Sy)).
- rewrite Ey;exact Journal.
- rewrite Ey;exact LowM.
- rewrite Ey;split;[exact(Yu3 start mid(set_locals(locals w)mid)eq_refl Whole)|rewrite<-Ey;exact Sy].
Qed.
End QdbI.
Module QyD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ Qce.
Import alist.
Import Qhf.
Import QpU QiA QlQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list YbJ.
Variable R:list YbJ.
Fixpoint lwalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match(if lethal p then Some 0 else if special(YkZb::R)p then match p with|Seq a b=>if YM7 a then plus(Some 1) (plus(Ywm T X l a) (option_map(fun n=>n-C) (lwalk fuel(stay a l)b)))else plus(Some 1) (plus(lwalk fuel l a) (if gone l a then Some 0 else lwalk fuel(behind a l)b)) |If e a b=>let g:=flat(range l e)in plus(Some(YA p)) (if snd g=?0 then lwalk fuel(refine e false l)b else if 1<=?fst g then lwalk fuel(refine e true l)a else match lwalk fuel(refine e true l)a,lwalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end) |Dec x _ e q=>plus(Some(YA p)) (lwalk fuel(setr x(range l e)l)q) |DecCall x sh f args q=>plus(Some(YA p)) (match Ybh R f(List.map(range l)args)with Some n=>plus(Some n) (lwalk fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (lwalk fuel(rdrop x l)q))else None end) |panLang.Call kind f args=>if negb(YkZc kind)then walk C T X P fuel l p else if Yg8 p then plus(Some(YA p)) (plus(Ybh R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>lwalk fuel[]h|_=>Some 0 end))else None|_=>Ywm T X l p end else Ywm T X l p)with Some n=>Some n|None=>Ywm T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YtU root start f args out.
Hypothesis Xs:YAs root start X.
Local Abbreviation Ybs:=(QlQ.Ybs C root start).
Hypothesis Ps:List.Forall(Yb2 C root start)P.
Hypothesis Rs:List.Forall Ybs R.
Lemma row_live f es n vs body ls sh(s:state 64 F)l:Ybh R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->Ycl C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ybh]in Q;[discriminate Q|].
destruct(Yc8 f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(QeC.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_live l p n(s:state 64 F):Ywm T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Ycl C s p n.
Proof. intros Q Re M H K;destruct(YJN T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(YoA C s p n Fl M H B). Qed.
Theorem lwalk_ok fuel:forall p l n(s:state 64 F),lwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Ycl C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[lwalk]in Q].
lazymatch type of Q with(match ?w with Some _=>_|None=>_ end)=_=>destruct w as[m0|]eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(leaf_live l p n s Q Re M H K)]end.
destruct(lethal p)eqn:Le.
{ injection Q as<-;destruct p;try discriminate Le;apply YkZ8;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special(YkZb::R)p)eqn:Sp;[|exact(leaf_live l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_live l _ n s Q Re M H K).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply YVe;intros v V Shp.
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YM7 p1)eqn:Cp;apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
+destruct(lwalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YJN T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply YkZ7;[exact M|exact H|exact Fl|exact B|intros u E;exact(YkUz s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkV5 p1 l s u K E)).
+apply YiA;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkV6 p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply YkZ6;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(lwalk fuel _ p1)as[a|];[|discriminate Q];destruct(lwalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YiT C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(lwalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(lwalk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
exact(YiT C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(YkZc kind)eqn:Hk;cbn[negb]in Q;[|exact(YkZ4 C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
apply alive_call;[exact M| |exact Pure| |].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd ->;cbn[YkZc]in Hk;destruct(Yc8 tag evm_tag);[assumption|discriminate Hk].
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,lwalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Ycl C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ybh R _ _)as[a0|]eqn:Rt.
+apply plus_some in Q as(a&b& [= <-] &Qb& ->);apply YuU;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(lwalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply Yzn;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YEH root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
*intros body ls rt v z En E Fr;unfold gap_of.
destruct(Yc8 f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
  Definition next_live fuel(a:mlstring*list rng):list YbJ:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match lwalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma next_live_ok fuel a:List.Forall Ybs(next_live fuel a).
Proof.
unfold next_live;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(lwalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(lwalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_live C T X P fuel l R:list YbJ:=List.fold_left(fun R a=>next_live C T X P R fuel a)l R.
Lemma fold_live_ok {F:Type} root(start:state 64 F)C T X P fuel l:(forall f args out,T f args=Some out ->YtU root start f args out) ->YAs root start X ->List.Forall(Yb2 C root start)P ->forall R,List.Forall(Ybs C root start)R ->List.Forall(Ybs C root start) (fold_live C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as[|a l IH];intros R E;[exact E|unfold fold_live in*;cbn[List.fold_left];apply IH;exact(next_live_ok C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End QyD.
Module QlM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QeO Qc7 Qas QT QU QQ Qnz QO5 Qkt QJ QgY Qab Qnu QaJ QN QaT.
Import words alignment.
Import list.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QaJ Qat QiA QlQ QpZ QaL Qae QM3 Q6t QRV QVC Qbm QbE QyD QnC Qhf QeC.
Import SourceSemantics.
Import Qad QdH Qak Qvg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Read.
Context {F:Type}.
Variable C:N.
Hypothesis Rate:12<=C.
Variables(root:prog 64)(start:state 64 F).
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first key:word 64.
Definition marks(stage:option bool)(x:state 64 F):Prop:=Yak x bs pl rows n bo arr tx log builder msg fence first/\ match stage with Some b=>account_key_phase b x tx key \/Yfp x tx 8 20 key|None=>True end/\Ya x(strlit "addr")key.
Lemma marks_frame i(s t:state 64 F):marks i s ->Yj t=Yj s ->Ya t(strlit "addr")key ->marks i t.
Proof.
intros(R&K&_)E A;split;[exact(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[|exact A].
destruct i as[b|];[|exact I].
destruct K as[K|K];[left;exact(Q6t.account_key_phase_frame b s t tx key E K)|right;exact(YoZ s t tx 8 20 key E K)].
Qed.
  Definition YlI2(s:state 64 F)base off:Prop:=exists hp row,Yn s hp/\w2n hp<=w2n Yy/\Yan s base off(Yo row) /\Ybl s hp row.
Lemma YlI3(s:state 64 F):Yak s bs pl rows n bo arr tx log builder msg fence first ->YlI2 s tx 8/\YlI2 s bs 72.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
split.
- destruct(Ybv _ _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybv _ _ _ _ YaL Block ltac:(apply List.in_or_app;right;now left))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Definition mark_at(nm:string)off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[YcQV(strlit nm)off;Var Local(strlit "addr");panLang.Const(n2w 1)].
Lemma mark_alive nm base off(s:state 64 F):FLOOKUP(globals s)(strlit nm)=Some(ValWord base) ->YlI2 s base off ->Ya s(strlit "addr")key ->mapped s ->has_heap s ->Ycl C s(mark_at nm off) (YA(mark_at nm off)+(YmN+0)).
Proof.
intros G(hp&row&Ptr&Lim&Slot&Ready)A M H.
apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt(vs&Args&L&Z).
pose proof(YZf s(strlit nm)base off _ G Slot)as Loaded.
cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args.
change(eval s(panLang.Const(n2w 1)))with(Some(ValWord(n2w 1:word 64)))in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(YkbU C en hp row(Word(n2w 1))Rate _ H _);[|reflexivity].
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yv5 s en hp row E Ready).
Qed.
Variables(T:mlstring ->list rng ->option(N*rng))(X:renv ->exp 64 ->prog 64 ->option N)(P R:list YbJ).
Hypothesis Ts:forall f args out,T f args=Some out ->YtU root start f args out.
Hypothesis Xs:YAs root start X.
Hypothesis Ps:List.Forall(Yb2 C root start)P.
Hypothesis Rs:List.Forall(Ybs C root start)R.
Lemma walk_alive p j(s:state 64 F):lwalk C T X P R 200[]p=Some j ->reached root start p s ->mapped s ->has_heap s ->Ycl C s p j.
Proof. intros Q Re M H;exact(lwalk_ok C T X P R root start Ts Xs Ps Rs 200%nat p[]j s Q Re M H(knows_none F s)). Qed.
Lemma YUe i(s:state 64 F):marks i s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx).
Proof. intros((hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts0&_) &_);exact(conj Bs Ts0). Qed.
  Definition YSm(d:bool):word 64:=if d then tx else bs.
Definition YTB(d:bool):=if d then "ts" else "bs".
Definition Yoa(d:bool):list(exp 64):=[YcQV(strlit(YTB d))16;Var Local(strlit "addr")].
Lemma YlI4(d:bool) (s:state 64 F):Yak s bs pl rows n bo arr tx log builder msg fence first ->YlI2 s(YSm d)16.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
destruct d;cbn[YSm].
- destruct(Ybv _ _ _ _(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybv _ _ _ _(Build_record_table 16 20 24 128)Block ltac:(apply List.in_or_app;left;unfold block_rows;cbn[List.In];auto 8))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Local Abbreviation get_fee:=QdUs.get_60.
Lemma YlI5 i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)(YA(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply YuU;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlI4 d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(YTB d))=Some(ValWord(YSm d)))by(destruct(YUe i s K);destruct d;assumption).
pose proof(YZf s(strlit(YTB d)) (YSm d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold Yoa in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(QdUs.YP1 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yv5 s en hp row E Ready).
- intros en Cr Me He Keep;refine(Q en _(reached_child _ _ _ _ _ _ At Cr)Me He).
assert(A:Ya en(strlit "addr")key)by(unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K))).
refine(marks_frame i s en K _ A).
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(Ysl st u v(proj1 M)E)end.
Qed.
Lemma skip_none e r(s u:state 64 F):evaluate(If e(panLang.Return r)panLang.Skip,s)=(None,u) ->u=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|congruence].
destruct(eval s r);[destruct(_<=?_)in E|];discriminate E.
Qed.
Definition after(b:bool):option bool:=if b then Some false else None.
Lemma YlI6 b(s u:state 64 F):marks(Some b)s ->mapped s ->evaluate(mark_at "ts" 8,s)=(None,u) ->marks(after b)u.
Proof.
intros(Rm&K&A)M E;change(mark_at "ts" 8)with(Yep 8 "addr")in E.
pose proof(YFZ s u key A E)as Au.
destruct K as[K|K].
- destruct(Q6t.account_mark_step b s u bs pl rows n bo arr tx log builder msg fence first key Rm K M A E)as(Ru&Next).
exact(conj Ru(conj(match b as b0 return(b0=true ->account_key_phase false u tx key) ->match after b0 with Some b1=>account_key_phase b1 u tx key \/Yfp u tx 8 20 key|None=>True end with true=>fun N0=>or_introl(N0 eq_refl)|false=>fun _=>I end Next)Au)).
- destruct(Yg83 s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Rm K A E)as(Ru&Ku).
exact(conj Ru(conj(match b as b0 return match after b0 with Some b1=>account_key_phase b1 u tx key \/Yfp u tx 8 20 key|None=>True end with true=>or_intror Ku|false=>I end)Au)).
Qed.
Definition mark_fee:N:=YA(mark_at "ts" 8)+(YmN+0).
Lemma YlI7 i(s:state 64 F):marks i s ->mapped s ->has_heap s ->Ycl C s(mark_at "ts" 8)mark_fee.
Proof. intros K M H;exact(mark_alive "ts" tx 8 s(proj2(YUe i s K))(proj1(YlI3 s(proj1 K)))(proj2(proj2 K))M H). Qed.
  Definition YU8:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition record_body:prog 64:=Seq(mark_at "bs" 72)YU8.
Definition record_call:prog 64:=panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")].
Variable zero_fee:N.
Hypothesis Zero:lwalk C T X P R 200[]YU8=Some zero_fee.
Definition record_fee:N:=YA record_call+(1+(YA(mark_at "bs" 72)+(YmN+0)+zero_fee)+0).
Lemma one_argument f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros D M A(vs&Args&L&_);cbn[OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite D in L;destruct body0 as[b0 sh0];destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma YlI8 i(s:state 64 F):marks i s ->reached root start record_call s ->mapped s ->has_heap s ->Ycl C s record_call record_fee.
Proof.
intros K At M H;apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt En.
destruct(one_argument(strlit "record_pre_state_read") (record_body,One)s body ls rt ltac:(vm_compute;reflexivity)M(proj2(proj2 K))En)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ En))as Rb;cbn[fst]in Eb;subst body.
set(en:=set_locals ls(dec_clock s))in*.
assert(Kn:marks i en)by exact(marks_frame i s en K eq_refl A).
apply YiA;[exact(mark_alive "bs" bs 72 en(proj1(YUe i en Kn))(proj2(YlI3 en(proj1 Kn)))A M H)|].
intros u E Hu;exact(walk_alive _ _ u Zero(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)Hu).
Qed.
  Definition YtQ:prog 64:=match Yh guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition block_index:list(exp 64):=match Yh guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition YlI9:list(exp 64):=match Yh guestFn_get_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition pair_shape:shape:=Comb[One;One].
Definition YeZ:prog 64:=DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition YlIA:prog 64:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition pre_program:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index(Seq YtQ(Seq record_call YeZ))).
Definition YlIB:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")YlI9(Seq YtQ YlIA)).
Example read_shapes:pre_program=Yh guestFn_get_pre_state_account_optional/\YlIB=Yh guestFn_get_account_optional/\ block_index=Yoa false/\YlI9=Yoa true/\exists e r,YtQ=If e(panLang.Return r)panLang.Skip.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|do 2 eexists;reflexivity]]]]. Qed.
Variables test_fee witness_fee back_fee:N.
Hypothesis Test:lwalk C T X P R 200[]YtQ=Some test_fee.
Hypothesis Witness:lwalk C T X P R 200[]YeZ=Some witness_fee.
Hypothesis Back:lwalk C T X P R 200[] (panLang.Return(Var Local(strlit "a")))=Some back_fee.
Definition pre_fee:N:=1+(mark_fee+(YA(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index panLang.Skip)+(get_fee+(1+(test_fee+(1+(record_fee+witness_fee))))))).
Definition Yl6:N:=1+(mark_fee+(YA(DecCall(strlit "w")pair_shape(strlit "htab_get")YlI9 panLang.Skip)+(get_fee+(1+(test_fee+(YA YlIA+(pre_fee+back_fee))))))).
Lemma YlIC i d q b(s:state 64 F):marks(Some i)s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q))) (1+(mark_fee+(YA(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K At M H Q;apply YiA;[exact(YlI7 _ s K M H)|].
intros u E Hu;pose proof(YlI6 i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
refine(YlI5(after i)pair_shape d(Seq YtQ q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Ae Me He;apply YiA;[exact(walk_alive _ _ en Test(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Theorem YlID(s:state 64 F):marks(Some false)s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_pre_state_account_optional)pre_fee.
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K At M H;unfold pre_program in*;rewrite Rg in*.
refine(YlIC false false(Seq record_call YeZ)_ s K At M H _).
intros en Ke Ae Me He;apply YiA;[exact(YlI8 None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros u E Hu;exact(walk_alive _ _ u Witness(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu).
Qed.
Theorem account_alive(s:state 64 F):marks(Some true)s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_account_optional)Yl6.
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K At M H;unfold YlIB in*;rewrite Rg in*.
refine(YlIC true true YlIA _ s K At M H _).
intros en Ke Ae Me He;apply YuU;[exact Me| |].
- intros body ls rt Enter.
destruct(one_argument(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(YlID _(marks_frame(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive _ _ z Back(reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
End QlM.
Module QgD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qtt QQ Qac Qab Qaj Qaf QJ QN Qc5 Qae Qby Qak Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagp QT QDz QU QbMv Q6h QaE QaM QQ Qba Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qc5 Qaz Qbz Qak.
Import QblN QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Import Qab QPD QcVb QVM QJE QcP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ QWt QblO QDl QEU Qas QT QDz QU Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B QG2 QHj QdF QcK QSs QD3 Qf1 QFj QAL Q06 QEp QhE QFk Q6t Q2T QbMz QbK Qav QlM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition YlIE {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e.
Definition Yod {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->YlIE e.
Definition read_mark(p:prog 64):bool:=Yj2 p optional.
Theorem YlIF {F} names allow root(s:state 64 F):forallb(YqG names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->Yod b(set_locals ls(dec_clock x))) ->Yod root s.
Proof.
intros Closed Ok C All e At.
destruct(YmO names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YJ p getting args ->YcR move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->YQc site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(YdbM en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0156.QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0156.QAL.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0156.QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0156.QAL.move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlIG input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya1 start ws ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yod move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycb en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->YQc site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(YUY x y bs tx(f_equal fst Same)Domain Byte))].
apply(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yrx x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(Y1A x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfv z bs key \/Yfp z tx 8 20 key/\Yfp z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yet z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QWt.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygo z bs tx key Ix Look).
- right;exact(Y2g z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(Yej en x z bs tx eq_refl Snap) (YVO input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(Y8H input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiV5 input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(Ycv bs key \/YgS u bs tx msg fence first key)).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Ynu tx key \/YgS u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgyI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiV4 bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(YfuA en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(_&Tables&Word).
pose proof(Yd0 caller e bs pl rows n bo arr tx log builder msg fence first ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)Tables)as Te.
assert(Oe:Ycb en e bs tx msg fence first).
{ intros X V;exact(Ya0 caller e _ _ _ _ _ ltac:(subst e;reflexivity)X(Word X V)). }
assert(Case:exists key,Ya e(strlit "addr")key/\ (Ycv bs key \/YgS e bs tx msg fence first key)).
{ destruct(YfuG en e sender recipient(proj1 M)At Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en e _ _ _ _ _ _ Oe K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en e _ _ _ _ _ _ Oe K)]. }
destruct Case as(key&A&Safe);pose proof Te as(Rm&Ix&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;split;[exact Rm|split;[|exact A]].
destruct Safe as[Sep|NewKey].
- assert(Look:Yet e bs tx key).
{ destruct Sep as[Small|Hi];[exact(QWt.transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Ygo e bs tx key Ix Look)).
- right;exact(proj1(Y2g e bs tx msg fence first key NewKey Ix)).
Qed.
End Move.
End QgD.
Module Q76.
Import lemmas.
Import asm.
Import HostMemory.
Import Qdl Qll QDe.
Import SiteTracker Qab QpG QpI Qdx Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ QzM QGJ QbZ QDl QfK QeA Qas QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QQ QbF Qba Qac Qai Qbr Qdf QdI QyB Qaf Qsi QJ QbR QEp QY QN Qau Qc5 QG Qaz Qbz QkF QiM Qat Qra QlS QiX QGm Qoj QFj Qf1 QAL QFk QhE QJu Qav QlM QgD.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qav.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(YqG[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qav.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->Yod prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(YlIF[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Y6f en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YcU cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya1 start ws ->Step en ->late_run lower prologue en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/YgS en bs tx anchor fence first sender) -> (Ycv bs recipient \/YgS en bs tx anchor fence first recipient) ->Yod prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(YlIF[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YN _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,Ycv block key \/YgS en block tx anchor fence first key ->Ycv block key \/YgS m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YmF en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:YcU cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YtI cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YpC j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(YlIG input ctxt s0 k ws item inner m lower buf address(YpT tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End Q76.
Module Qsz.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx Qav QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN Qc5 QG Qae Qbb Qoj QD3 QFj QJd QH8 Qag Qca QcK Qxd QbZ QCp Qaf Qhw QzN Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QiX QbF.
Import QuF QJC QJu Qf1 QhE QAM Qav QlM QgD Q76.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaD read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->Yod b(set_locals ls(dec_clock x))) ->Yod root s.
Proof.
intros C O All e At.
destruct(Yh9 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready(entry:S):code entry=Yi -> (forall p,reached YfO entry prologue p ->Yj p=Yj entry ->Yod prologue p) ->Yod YfO entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]YfO entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qca.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached YeQ z prologue p ->open_facts z p m child ->Yod prologue p) ->Yod YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]YeQ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YfO)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiP z m ->Yod YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yg07 p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yl in*;rewrite Upper;[exact Flag|rewrite Yq by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeQ z ->late_run lower YeQ z ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Ycp bs tx msg fence first z sender ->Ycp bs tx msg fence first z recipient ->Yod YeQ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfr z op p _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:YcU cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YGn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YBn _ _ _ _ _ _ _(YgB z p _ _ _ _ _ sender Pass Sender)) (YBn _ _ _ _ _ _ _(YgB z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qsz.
Module Quo.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC Qlk Qkm QjJ Quk QB7 QzN QIw Qq8 QAM.
Import Quk QB7 QzN QIw Qq8 QAM QS4 QxZ QlM QgD Q76 Qsz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Lemma read_start_one(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->Yod YeQ(YhZ e)) ->Yod child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->Yod YeQ z) ->Yod Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->Yod Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Yod Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Quo.
Module Qut.
Import byte.
Import Qll QDe QpG QpI Qdx Qav QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QU QJj Qap QmG QJ Qab QN QG QFj QH8 QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QJu QAM Qav QlM Q76 QJg Qjr Qoj QhE Qsz QgD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Lemma YlIH {F} bs pl rows n bo arr tx log builder msg fence first key(e:state 64 F):marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e ->YlIE e.
Proof. intro M;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact M. Qed.
Lemma YlII(e:state 64 HostMemory.HostMemory):Yi44 e ->YlIE e.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&Rm&Ix&A&Look).
refine(YlIH bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj(or_introl _)A))).
exact(proj1(Ygo e bs tx key Ix Look)).
Qed.
Lemma YlIJ {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->YlIE s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\YlIE(set_locals ls(dec_clock s)).
Proof.
intros C D(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K) (vs&Args&L&_).
pose proof(proj2(proj2 K))as A;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
apply(YlIH bs pl rows n bo arr tx log builder msg fence first key).
refine(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some true)s(set_locals _(dec_clock s))K _ _);reflexivity.
Qed.
Lemma YlIK {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->YlIE z ->Yod body0 z) ->YlIE e ->Yod(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(YlIJ e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaR _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem YlIL {F}(e:state 64 F):code e=Yi ->YlIE e ->Yod optional e.
Proof.
intros C R u At;rewrite(proj2(YmM(YjQ optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlIM {F}(e:state 64 F):code e=Yi ->YlIE e ->Yod(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(YlIK _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>YlIL z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlIN {F}(e:state 64 F):code e=Yi ->YlIE e ->Yod(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(YlIK _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>YlIL z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_ready {F}(e:state 64 F):code e=Yi ->YlIE e ->Yod(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(YlIK _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>YlIM z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlIO {F}(e:state 64 F):code e=Yi ->YlIE e ->Yod(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(YlIK _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_ready z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
End Qut.
Module QKE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qjr QfZ QaG Qf8 QYI Qll QZX Qnu QZP Q0V.
Import QIF QrE Qaf Q0B Q0A QZO Qav QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf QbZ Qb2 QT QU QaF Qft QbD Qpf QbF Qbu Qac Qai Qec Qab QX7 QlZ Q09 Qfb QY QaJ Qg7 Qar Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qak Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QVs QKv QWt QlS QKi QFJ QCM QzG QuM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlIP mark(p target:prog 64):prefix_target mark[]p=Some target ->forall(s:S)c x f args,lreach p s c x ->YJ c f args -> (exists c',reached(before_mark mark p)s c' x/\YJ c' f args/\ (c'=c \/exists k sh q,c=DecCall k sh f args q/\c'=DecCall k sh f args(before_mark mark q))) \/exists v,lreach target v c x.
Proof.
revert target;induction p;intros tg T st c x fn xs L Here;cbn[prefix_target]in T;cbn[before_mark];match type of T with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection T as<-;right;exists st;exact L];try discriminate T.
- destruct(YSR _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
cbn[existsb]in T;inversion E;subst.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ys6 _ _ _ _(l_dec _ _ _ _ _ _ Ev eq_refl)))R).
- destruct(_&&_)%bool in T;[|discriminate T].
destruct(YSR _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
inversion E;subst.
+left;exists c;split;[|split;[exact Here|now left]].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ys6 _ _ _ _(l_seql _ _ _))) (Y8 _ _ _ _ Later)).
+match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ys6 _ _ _ _(l_seqr _ _ _ _ Ev)))R).
- destruct(YSR _ _ _ _ L)as[(-> & ->)|(a&v&E&Later)].
+destruct Here as(<- & <-);left;eexists;split;[apply reached_root|split;[split;reflexivity|right;do 3 eexists;split;reflexivity]].
+cbn[existsb]in T;inversion E;subst.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ys6 _ _ _ _ _))R).
eapply l_cont;eassumption||reflexivity.
Qed.
Definition YMD:list funname:=[strlit "get_account";strlit "is_account_alive";strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation small_call:=(YjC YMD).
Local Abbreviation other_getter:=(fun q=>YjC[strlit "get_account"]q&&negb(sender_site q)).
Example small_checked:prefix_target Yb8[](Yh(Yax 241))=Some YLX/\prefix_target Yb8[](Yh(Yax 242))=Some YL0/\ excludes_site small_call(fun _=>true)YLX=true/\excludes_site small_call(fun _=>true)YL0=true/\ excludes_site other_getter(fun _=>true)(Yh(Yax 241))=true/\excludes_site other_getter(fun _=>true)(Yh(Yax 242))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlIQ(e:S)bs pl rows n bo arr tx log builder msg fence first key:Yak e bs pl rows n bo arr tx log builder msg fence first ->Yb0 e bs tx ->Ycp bs tx msg fence first e key ->Ya e(strlit "addr")key ->YlIE e.
Proof.
intros Rm Ix[Sep|New]A;refine(YlIH bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj _ A))).
- assert(Look:Yet e bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Ygo e bs tx key Ix Look)).
- destruct New as(Al&_&Own).
right;exact(proj1(Y2g e bs tx msg fence first key(conj Al Own)Ix)).
Qed.
Theorem YlIR {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->List.In f YMD ->lreach(Yh(Yax op))h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->Yod b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(Ykkp input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
pose proof(Y8 _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct small_checked as(T1&T2&X1&X2&G1&G2).
assert(At:exists c',reached(YeM op)h c' x/\YJ c' f args/\ (c'=c \/exists k0 sh q,c=DecCall k0 sh f args q/\c'=DecCall k0 sh f args(before_mark Yb8 q))).
{ assert(Tg:exists target,prefix_target Yb8[](Yh(Yax op))=Some target/\excludes_site small_call(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlIP _ _ _ T _ _ _ _ _ L Here)as[A|(v&Lv)];[exact A|exfalso].
pose proof(YUb small_call small_call _(YUc small_call small_call _ _ _ _ X Lv))as No.
rewrite(YrK YMD _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs&Img).
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- assert(Yes:sender_site site=true).
{ assert(X:excludes_site other_getter(fun _=>true)(Yh(Yax op))=true)by(destruct Op as[->| ->];assumption).
pose proof(YUb other_getter other_getter _(YUc other_getter other_getter _ _ _ _ X L))as No;cbv beta in No.
rewrite(YrK[strlit "get_account"]_ _ _ Here eq_refl)in No;apply Bool.negb_false_iff in No.
destruct Img as[->|(k0&sh&q& -> & ->)];exact No. }
destruct(Ykl0 input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Buf At Yes Hs)as(Ix&Keep&Reg).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(Yi6G op h x ev bs pl rows n bo arr tx log builder msg fence first site args b ls rt Op Mh Fr Ev At Yes Hs Enter Ix(YLy op s h x ev bs pl rows n bo arr tx log builder msg fence first Fr Eq RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first s x addr Reg Key)))as(key&Key&Arg).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlIM;[exact(proj1 Mx)|].
refine(YlIQ en bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
destruct Key as[SeparateKey|New];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya0 x en _ _ _ _ _ eq_refl)New).
- assert(op=241)as ->.
{ destruct Op as[->| ->];[reflexivity|exfalso].
pose proof(YaR _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
destruct site;cbn[YJ]in Hs;try contradiction;destruct Hs as[->_];discriminate No. }
assert(Mk:alive_call site=true)by(destruct site;cbn[YJ]in Hs;try contradiction;destruct Hs as[->_];reflexivity).
destruct(Yi7l input ctxt s0 k lower 241 h x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U P(or_introl eq_refl)Mh Fr Floor Order J Cbk Root At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 Mh)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(Rm&_&Id).
pose proof(YYU 241 h ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mh Fr(proj1 J)site x args b ls rt At Hs Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlIN;[exact(proj1 Mx)|].
exact(YlIQ inner bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- assert(Sd:YlIE(set_locals ls(dec_clock x))).
{ apply YlII;exact(Yi7I input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(code_ready(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlIE(set_locals ls(dec_clock x))).
{ apply YlII;exact(Yi7I input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlIO(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QKE.
Module QEm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QuF QtI QyF QLQ QAO Qav QlM QgD Q76 Qsz Quo QKE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlIS:=strlit "generic_call"::YMD.
Example read_paid_closed:forallb(YaD read_mark read_safe)(functions guestAst)=true/\ excludes_site read_mark(fun f=>in_list YlIS f||read_safe f)(Yh guestFn_op_call)=true/\ excludes_site read_mark(fun f=>in_list YlIS f||read_safe f)(Yh guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(YjC[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Section TrackCache.
Context(cacheTag:YfQ).
Theorem YlIT {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Yod Ybn g) ->Yod(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlIS f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Yh9 read_mark(in_list YlIS)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ exact(YlIR input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first c caller f args b ls rt D Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ Small L Here Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QEm.
