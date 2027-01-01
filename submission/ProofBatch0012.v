From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
Module QkN.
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
Import QT QU QN Qap Qaz QAZ Qsv Qek QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QaA Qam QN QT Qa6 Qbe QaZ Qao Qbb QpB Qgn Qsv Qes QoE.
Lemma YTn {F} (s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists x,v=Val x.
Proof.
cbn[eval];destruct(eval s a)as[[[p]| | ]|];try discriminate;cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);destruct(is_wf_shape _ _);intro E;try discriminate E;injection E as<-;eauto.
Qed.
Lemma Yac7 {F} (s t:state 64 F)a e addr x:eval s a=Some(ValWord addr) ->eval s e=Some(Val x) ->evaluate(Store a e,s)=(None,t) ->forall p,p<>addr ->memory t p=memory s p.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord flatten mem_stores]in E.
unfold mem_store in E;destruct(classical_dec _);[injection E as<-|discriminate E].
intros p Diff;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma Yac8 {F} (s t:state 64 F)tab ret field:field<64 ->Ya s(strlit "t")tab ->evaluate(Yabd,s)=(Some(panSem.Return ret),t) ->Yl t tab field=Yl s tab field.
Proof.
intros Below T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(n&u&Read&Run& ->).
destruct(YTn _ _ _ Read)as(x& ->).
set(st:=set_var(strlit "n") (Val x)s)in*.
assert(T1:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(YcV _ _ _ _ _ _ Run)as(v&Put&End).
destruct(Yuq _ _ _ _ Put)as(value&V).
destruct(Qgn.Yxx _ _ _ _ V)as(w& ->).
pose proof(Yac7 _ _ _ _ _ _(Ybg _ _ _(n2w 64)T1)V Put)as O.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(O(tab+n2w field)%w);intro Eq;apply YdC in Eq;[lia|change(field<18446744073709551616);lia|reflexivity].
Qed.
Lemma Yac9 {F} (s t:state 64 F)tab ret:Ya s(strlit "t")tab ->evaluate(Yabd,s)=(Some(panSem.Return ret),t) ->Yl t tab 0=Yl s tab 0.
Proof. apply(Yac8 s t tab ret 0);reflexivity. Qed.
Lemma YacA {F} (s t:state 64 F)tab ret:Ya s(strlit "t")tab ->evaluate(Yabc,s)=(Some(panSem.Return ret),t) ->Yl t tab 0=Yl s tab 0.
Proof.
intros T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(nodes&u&_&Run& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(nf&v&Read&Writes& ->).
destruct(YTn _ _ _ Read)as(x& ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(T0:Ya start(strlit "t")tab)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(N:eval start(Var Local(strlit "nf"))=Some(Val x))by(unfold start;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcV _ _ _ _ _ _ Writes)as(z&Put&End).
pose proof(Yac7 _ _ _ _ _ _(Ybg _ _ _(n2w 72)T0)N Put)as O.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(O(tab+n2w 0)%w);intro Eq;apply YdC in Eq;try reflexivity;discriminate.
Qed.
Definition YZQ {F} (s:state 64 F)tab heap cap stride:=Yn s heap/\ memaddrs s(tab+n2w 80)%w/\ Yl s tab 80=panSem.Word(n2w cap) /\ memaddrs s(tab+n2w 8)%w/\ Yl s tab 8=panSem.Word(n2w stride).
Lemma YacB {F} (s t:state 64 F)tab heap cap stride field: (field=0 \/field=8 \/field=64 \/field=72 \/field=80) ->code s=Yi ->Ya s(strlit "t")tab ->YZQ s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->Yac0 s t tab cap field.
Proof.
intros Field C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yt2 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Yac6 entry u tab heap cap stride field _ Field C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma YacC {F} (s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZQ s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->Yl t tab 0=Yl s tab 0.
Proof. apply(YacB s t tab heap cap stride 0);auto. Qed.
Theorem YacD {F} (s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->YZQ s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->Yl t tab 0=Yl s tab 0.
Proof.
intros C T Head Low Lim Fit Large E;rewrite Yabf in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(f&u&_&Run& ->).
set(st:=set_var(strlit "f")f s)in*.
assert(Ts:Ya st(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval st YGG)as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(Yabc,st))as[[r|]v]eqn:FRun;[injection Run as -> ->;exact(YacA _ _ _ _ Ts FRun)|exact(False_ind _(Yabi _ _ FRun))].
- rewrite(evaluate_eqn panLang.Skip)in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(next&v&_&Tail& ->).
set(pre:=set_var(strlit "next")next st)in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact Ts]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy7 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(z&Guard&End).
assert(Post:Yl z tab 0=Yl pre tab 0/\ Ya z(strlit "t")tab).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval pre Yy7)as[[[test]| | ]|]in Guard;try discriminate Guard;destruct(negb _)in Guard.
- split;[exact(YacC pre z tab heap cap stride C Tp Head Low Lim Fit Large Guard)|].
unfold Ya;rewrite(proj1(YyI _ _ _ _ Guard));exact Tp.
- rewrite evaluate_eqn in Guard;injection Guard as<-;auto. }
destruct Post as(Eq&Tz);exact(eq_trans(Yac9 _ _ _ _ Tz End)Eq).
Qed.
Definition YacE free next cap stride size:=131+Yabj free next cap stride+96*YrA size.
Theorem YacF {F} (s t:state 64 F)tab heap free next cap stride size ret k:mapped s ->Ya s(strlit "t")tab ->Ydj s tab free next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_new_leaf)s=Some k ->k<=YacE free next cap stride size.
Proof.
intros Map T Header Hp Low Lim D Len Small Size Fits Large E W.
rewrite Y1R in E,W;unfold YacE.
replace(131+Yabj free next cap stride+96*YrA size)with(2+Yabj free next cap stride+(129+96*YrA size))by lia.
eapply(Yabo s t tab free next cap stride Y1Q ret k _ Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Head:YZQ entry tab heap cap stride).
{ destruct(Header 80(n2w cap) (or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Header 8(n2w stride) (or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
unfold YZQ,Yn,Yl in*;rewrite Gl,Dom,Mem;auto. }
pose proof(YacD _ _ _ _ _ _ _(proj1 M)Te Head Low Lim Fits Large Run)as Equal.
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yl cont tab 0=panSem.Word(n2w size))by(change(Yl z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yl;rewrite Mem;exact Len).
exact(YaZE cont tab size(YI _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
End QkN.
Module QqH.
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
Import QT QU QN Qsv Qek Qil Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QaI QaN Qa1 QaA Qam QN QT QsX Qa6 Qbe QaZ Qao Qbb QpB Qgn Qsv Qes QoE QkN.
Lemma YacG {F} (s t:state 64 F)tab next cap stride ret:Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->evaluate(Yabd,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ Ydj t tab(n2w 0) (next+n2w 1)%w cap stride.
Proof.
intros T Head Run;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(Dn&N).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Writes& ->).
change(eval s(Ye3 64)=Some v)in Read;rewrite(Ydt _ _ _ _ T Dn N)in Read;injection Read as<-.
set(pre:=set_var(strlit "n") (ValWord next)s)in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Np:Ya pre(strlit "n")next)by apply YaT.
destruct(YcV _ _ _ _ _ _ Writes)as(z&Put&End).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _(n2w 64)Tp) (Ybg _ _ _(n2w 1)Np)Put)as(_&Slot&Other).
destruct(Ybm _ _ _ _ Put)as(L&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Np in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|intros off w Case];change(memaddrs z(tab+n2w off)%w/\ memory z(tab+n2w off)%w=panSem.Word w).
change(memaddrs z=memaddrs s)in Dom;rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:try(split;[exact Dn|exact Slot]).
all:rewrite Other by(intro Eq;apply YdC in Eq;try reflexivity;discriminate);apply Head;auto.
Qed.
Definition YacH(next:word 64)cap:=if cap<?w2n next then 2*cap else cap.
Lemma YacI {F} (s t:state 64 F)tab heap next cap stride:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "next")next ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(If Yy7 Yt2 panLang.Skip,s)=(None,t) ->Ya t(strlit "t")tab/\ Ydj t tab(n2w 0)next(YacH next cap)stride.
Proof.
intros Code T N Head Hp Low Lim Small Fit Large Run.
destruct(Head _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval s Yy7=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yy7;cbn[eval];rewrite(Ydt s tab 80 _ T Dc C),N;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Test in Run.
unfold YacH;destruct(cap<?w2n next).
2:{ change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;auto. }
change(evaluate(Yt2,s)=(None,t))in Run.
assert(G:YZQ s tab heap cap stride)by(unfold YZQ;auto).
pose proof(fun field Which=>YacB s t tab heap cap stride field Which Code T G Low Lim Fit Large Run)as Post.
split;[unfold Ya;rewrite(proj1(YyI _ _ _ _ Run));exact T|].
intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));first[exact Dc|exact Ds|exact(proj1(Head 72 _(or_introl eq_refl)))|exact(proj1(Head 64 _(or_intror(or_introl eq_refl))))]|].
all:unfold Yac0 in Post;rewrite Post by auto;try reflexivity;first[exact S|exact(proj2(Head 72 _(or_introl eq_refl)))|exact(proj2(Head 64 _(or_intror(or_introl eq_refl))))].
Qed.
Theorem YacJ {F} (s t:state 64 F)tab heap next cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ Ydj t tab(n2w 0) (next+n2w 1)%w(YacH next cap)stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yabf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydt _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YGG=Some(ValWord(n2w 0)))by(unfold one;cbn[YGG eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye3 64)=Some n)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy7 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(YacI two u tab heap next cap stride Code T2(YaT _ _ _)Head Hp Low Lim Small Fit Large Guard)as(Tu&Hu).
exact(YacG u finish tab next(YacH next cap)stride ret Tu Hu End).
Qed.
End QqH.
Module QBM.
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
Import QT QU QN Qax Qap Qaz QAZ Qsv Qek QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT Qa6 QaZ Qao Qbb Qgn Qsv Qes QoE QkN QqH Qzu.
Definition YacK f:=f=8 \/f=64 \/f=72 \/f=80.
Definition YacL {F} (s:state 64 F)tab idx:=forall(entry z pre fin:state 64 F)ret,evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return(ValWord idx)),z) ->code entry=code s ->Ya entry(strlit "t")tab ->memaddrs entry=memaddrs s ->memory entry=memory s ->globals entry=globals s ->pre=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z) ->evaluate(Y1Q,pre)=(Some(panSem.Return ret),fin) ->forall field,YacK field ->Yl fin tab field=Yl pre tab field.
Lemma YacM {F} (s t:state 64 F)tab heap next cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->YacL s tab next ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Ydj t tab(n2w 0) (next+n2w 1)%w(YacH next cap)stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Frame Run.
rewrite Y1R in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&idx&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YacJ entry z tab heap next cap stride idx Code eq_refl Head Hp Low Lim Small Fit Large Node)as(-> &After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
intros off val Case;destruct(After off val Case)as(D&V);split.
- change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact D.
- change(Yl fin tab off=panSem.Word val);rewrite(Frame entry z pre fin ret Node eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Tail);[exact V|].
unfold YacK;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];auto.
Qed.
Definition YacN next cap stride size:=4+YacE(n2w 0)next cap stride size+Yabs(n2w 0) (next+n2w 1)%w(YacH next cap)stride.
Definition YacO {F} (s:state 64 F)tab next:=forall vs ls,extra.OPT_MMAP(eval s) [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs ->lookup_code(code s) (strlit "htab_new_leaf")vs=Some(Yh guestFn_htab_new_leaf,(ls,One)) ->YacL(set_locals ls(dec_clock s))tab next.
Theorem YacP {F} (s t:state 64 F)tab heap next cap stride size ret k:mapped s ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yi9 cap stride ->YjM cap stride ->Yi9(YacH next cap)stride ->YacO s tab next ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->source_work YE YjI s=Some k ->k<=YacN next cap stride size.
Proof.
intros M T Head Hp Low Lim D Cell Small Size Fit Large Fit2 Disjoint E W.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in E,W.
destruct(YaZF _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H& ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")),(FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YacF entry z tab heap(n2w 0)next cap stride size val j M eq_refl Head Hp Low Lim D Cell Small Size Fit Large Call J)as Leaf.
pose proof(YacM entry z tab heap next cap stride val(proj1 M)eq_refl Head Hp Low Lim Small Fit Large(Disjoint _ _ Args Lookup)Call)as After.
assert(Cap2:YacH next cap<dimword 64).
{ pose proof(Large 32(or_intror(or_introl eq_refl)));unfold YacH;destruct(cap<?w2n next);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof(Yabt cont u tab(n2w 0) (next+n2w 1)%w(YacH next cap)stride ret h(YI _ entry _ _ Call M)Tc After Cap2 Fit2 Tail H)as Internal.
change(4+(j+h)<=YacN next cap stride size);unfold YacN;lia.
Qed.
Lemma YacQ next cap stride size:2<=cap ->next<=cap+1 ->cap+2<dimword 64 ->YacN(n2w next)cap stride size=356+96*YrA size+(if next<?cap then 0 else 1+Yaac cap stride).
Proof.
intros Low Bound Fit;unfold YacN,YacE,Yabs,Yabj,YacH.
change(bool_decide((n2w 0:word 64)=n2w 0))with true;rewrite word_add_n2w,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec cap next), (N.ltb_spec(2*cap) (next+1)), (N.ltb_spec cap(next+1)), (N.ltb_spec next cap);lia.
Qed.
End QBM.
Module QaL.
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
Import QT QU QN QAZ Qil QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QaI QaN Qa1 Qam QN QT QsX Qa6 Qbe QaZ Qao Qbb Qgn QkN Qe2 QeM.
Definition header_frame {F} (s t:state 64 F)tab:=locals t=locals s/\ memaddrs t=memaddrs s/\ forall off,off<88 ->Yl t tab off=Yl s tab off.
Lemma YacR {F} (s t:state 64 F)tab a e addr value:eval s a=Some(ValWord addr) ->eval s e=Some(Val value) ->w2n tab+88<=w2n addr ->evaluate(Store a e,s)=(None,t) ->header_frame s t tab.
Proof.
intros A V Below Run;split;[exact(proj1(Ybm _ _ _ _ Run))|split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|]].
intros off Low;unfold Yl;apply(Yac7 _ _ _ _ _ _ A V Run);intro Eq.
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt addr);lia);lia.
Qed.
Lemma YacS {F} (s t:state 64 F)tab nodes order idx cap off e value:YmX tab nodes order cap ->w2n idx<=cap ->w2n off<32 ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->eval s e=Some(Val value) ->evaluate(Store(YIE(strlit "n")off)e,s)=(None,t) ->header_frame s t tab.
Proof.
intros(Low&Nodes&End)I O B Id V Run.
apply(YacR _ _ _ _ _ _ _(YDC _ _ _ _ off B Id)V);[|exact Run].
rewrite(Ysb _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact I|exact O].
Qed.
Lemma YacT {F} (s t:state 64 F)tab nodes order idx pos cap:YmX tab nodes order cap ->w2n pos<=cap ->eval s(Ye3 48)=Some(ValWord order) ->Ya s(strlit "pos")pos ->Ya s(strlit "n")idx ->evaluate(Store YaYm(Var Local(strlit "n")),s)=(None,t) ->header_frame s t tab.
Proof.
intros(Low&Nodes&End)P O Pos I Run.
apply(YacR _ _ _ _ _ _ _(YaYo _ _ _ O Pos) (I:eval s(Var Local(strlit "n"))=Some(ValWord idx)));[|exact Run].
unfold YfR,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in End;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma YacU {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:YmX tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yl s tab 48=panSem.Word order ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->forall off,off<88 ->off<>24 ->Yl t tab off=Yl s tab off.
Proof.
intros Layout Ix Bound T B I K P Dom Old Run off Low Diff;rewrite YaYn in Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YacS s u tab nodes order idx cap(n2w 24)_ _ Layout Ix ltac:(reflexivity)B I Bits Mark)as(L1&D1&H1).
assert(Ord:eval u(Ye3 48)=Some(ValWord order)).
{ apply(Ydt u tab);[unfold Ya;rewrite L1;exact T|rewrite D1;exact Dom|rewrite H1 by reflexivity;exact Old]. }
destruct(YcV _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YacT u v tab nodes order idx pos cap Layout Bound Ord ltac:(unfold Ya;rewrite L1;exact P)ltac:(unfold Ya;rewrite L1;exact I)Index)as(L2&D2&H2).
destruct(YcV _ _ _ _ _ _ Tail2)as(z&Count&End).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite L2,L1;exact T).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite L2,L1;exact P).
destruct(YbQ _ _ _ _ _ _(Ybg v _ _(n2w 24)Tv) (Ybg v _ _(n2w 1)Pv)Count)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
change(memory z(tab+n2w off)%w=Yl s tab off);rewrite Other;[change(Yl v tab off=Yl s tab off);rewrite H2,H1 by exact Low;reflexivity|].
intro Eq;apply YdC in Eq;[lia|change(off<18446744073709551616);lia|reflexivity].
Qed.
Definition Yao {F} (s:state 64 F)tab off value:=memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word value.
Lemma YacV {F} (s t:state 64 F)tab pos ret:Ya s(strlit "t")tab ->Ya s(strlit "pos")pos ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->Yao t tab 24(pos+n2w 1)%w.
Proof.
intros T P Run;rewrite YaYn in Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&First&Tail).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Next&Tail2).
destruct(YcV _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(Ybm _ _ _ _ First)as[Lu _];destruct(Ybm _ _ _ _ Next)as[Lv _].
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv,Lu;exact T).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv,Lu;exact P).
destruct(YbQ _ _ _ _ _ _(Ybg v _ _(n2w 24)Tv) (Ybg v _ _(n2w 1)Pv)Count)as(Dom&New&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Count))as Dz.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
split;[change(memaddrs z(tab+n2w 24)%w);rewrite Dz;exact Dom|exact New].
Qed.
Theorem YacW {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:YmX tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yao s tab 40 nodes ->Yao s tab 24 pos ->Yao s tab 48 order ->evaluate(YaZD,s)=(Some(panSem.Return ret),t) ->Yao t tab 24(pos+n2w 1)%w/\ forall off,off<88 ->off<>24 ->Yl t tab off=Yl s tab off.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Ye3 40)=Some v)in Read;rewrite(Ydt _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaT.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcV _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(YacS one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcV _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(YacS u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Ye3 24)=Some v)in Read.
assert(CountZ:Yao z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydt _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaT.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcV _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(YacS pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
split.
{ change(Yao fin tab 24(pos+n2w 1)%w).
eapply(YacV endst fin tab pos ret);[unfold Ya;rewrite Le;apply Yat;[discriminate|exact Tz]|unfold Ya;rewrite Le;exact P|exact Mark]. }
intros off Low Diff.
assert(OrdE:Yao endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yl z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Keep:forall f,f<88 ->f<>24 ->Yl fin tab f=Yl endst tab f).
{ eapply(YacU endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
change(Yl fin tab off=Yl s tab off);rewrite Keep,He by assumption;change(Yl z tab off=Yl s tab off);rewrite Hz,Hu by assumption;reflexivity.
Qed.
End QaL.
Module Qs2.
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
Import QT QU QN Qap Qaz QAZ Qek QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QaA QN QT Qh4 QsX Qa6 Qbe QaZ Qao Qbb QpB Qgn Qes QoE QqH Qzu QaL QBM.
Definition YzU {F} (s:state 64 F)tab(idx:word 64)size stride keys nodes order pos cap:=YmX tab nodes order cap/\ w2n idx<=cap/\ w2n pos<=cap/\ w2n tab+88<=w2n keys/\ w2n keys+w2n idx*stride+size<=w2n nodes/\ size+32<dimword 64/\ Yao s tab 0(n2w size) /\ Yao s tab 8(n2w stride) /\ Yao s tab 32 keys/\ Yao s tab 40 nodes/\ Yao s tab 24 pos/\ Yao s tab 48 order.
Theorem YacX {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzU s tab idx size stride keys nodes order pos cap ->evaluate(Y1Q,s)=(Some(panSem.Return ret),t) ->Yao t tab 24(pos+n2w 1)%w/\ forall off,off+8<=88 ->off<>24 ->Yl t tab off=Yl s tab off.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydt _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaT]).
destruct(YdA _ _ _ _ _(Ynh YaZB eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZC two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yao s tab f x ->Yao u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(YacW u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores)as(New&Frame).
split;[exact New|intros off Fit Diff;pose proof(Frame off ltac:(lia)Diff)as End].
change(Yl fin tab off=Yl s tab off);rewrite End,Hu by exact Fit;reflexivity.
Qed.
Theorem YacY {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzU s tab idx size stride keys nodes order pos cap ->evaluate(Y1Q,s)=(Some(panSem.Return ret),t) ->forall off,off+8<=88 ->off<>24 ->Yl t tab off=Yl s tab off.
Proof. intros C T I V L E;exact(proj2(YacX _ _ _ _ _ _ _ _ _ _ _ _ _ C T I V L E)). Qed.
Lemma YacZ {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap:memaddrs t=memaddrs s -> (forall off,off<64 ->Yl t tab off=Yl s tab off) ->YzU s tab idx size stride keys nodes order pos cap ->YzU t tab idx size stride keys nodes order pos cap.
Proof.
intros Dom Keep(Layout&Ix&P&Low&Room&Small&A&B&C&D&E&G).
assert(S:forall off w,off<64 ->Yao s tab off w ->Yao t tab off w).
{ intros f w Fit[Valid Value];split;[rewrite Dom|rewrite Keep by exact Fit];assumption. }
unfold YzU;repeat first[assumption|solve[eapply S;[reflexivity|assumption]]|split].
Qed.
Theorem Yaca {F} (s:state 64 F)tab idx size stride keys nodes order pos cap value:code s=Yi ->Ya s(strlit "t")tab ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->cap<dimword 64 ->Ydj s tab(n2w 0)idx cap stride ->YzU s tab idx size stride keys nodes order pos cap ->YacL s tab idx.
Proof.
intros Code T V Fit Head Layout entry z pre fin ret Node C Te Dom Mem Gl ->Tail field Field.
assert(H:YDM entry tab idx(n2w cap)).
{ intros off w Case;destruct(Head off w ltac:(destruct Case as[A|[A|A]];auto))as(D&W).
split;[rewrite Dom|unfold Yl in*;rewrite Mem];assumption. }
assert(Ix:w2n idx<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by exact Fit;exact(proj1(proj2 Layout))).
destruct(YaZ9 entry z tab idx(n2w cap)_ Te H Ix Node)as(_&_&Outside).
set(pre:=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z))in*.
assert(Post:YzU pre tab idx size stride keys nodes order pos cap).
{ apply(YacZ s pre);[change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Node));exact Dom| |exact Layout].
intros off B;change(memory z(tab+n2w off)%w=memory s(tab+n2w off)%w);rewrite Outside,Mem;[reflexivity|].
intro Eq;apply YdC in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node),C;exact Code).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
eapply(YacY pre fin tab idx size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp Post Tail);unfold YacK in Field;lia.
Qed.
Theorem Yacb {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret k:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->YzU s tab idx size stride keys nodes order pos cap ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->source_work YE YjI s=Some k ->k<=YacN idx cap stride size.
Proof.
intros M T Value Head Hp Low Limit Small Fits Large Layout E W.
pose proof(proj1(proj2 Layout))as Ix.
pose proof Layout as Fields;destruct Fields as(Ranges&I&P&L&Room&Size&Len&Rest).
eapply(YacP s t tab heap idx cap stride size ret k M T Head Hp Low Limit(proj1 Len) (proj2 Len)Small Size Fits Large);[| |exact E|exact W].
- unfold YacH;destruct(N.ltb_spec cap(w2n idx));[lia|exact Fits].
- intros vs ls Args Lookup;cbn[extra.OPT_MMAP eval]in Args;rewrite T,Value in Args;destruct(FLOOKUP(locals s)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<-|discriminate Lookup].
eapply Yaca;[exact(proj1 M)|reflexivity|reflexivity|exact Small|exact Head|exact Layout].
Qed.
End Qs2.
Module QDu.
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
Import QT QU QN Qek QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QN QT QsX Qa6 Qao Qbb QoE.
Definition Yacc {F} (s:state 64 F)tab keys cap stride:=exists nodes order,YmX tab nodes order(2*cap) /\ w2n tab+88<=w2n keys/\ w2n keys+(2*cap+1)*stride<=w2n nodes/\ Yl s tab 32=panSem.Word keys/\ Yl s tab 40=panSem.Word nodes/\ Yl s tab 48=panSem.Word order.
Lemma Yacd {F} (s t:state 64 F)tab heap cap stride ret:YLL s tab heap cap stride ->Yi9 cap stride ->YjM cap stride ->evaluate(YRM,s)=(Some(panSem.Return ret),t) ->Yacc t tab heap cap stride/\ Yl t tab 24=Yl s tab 24.
Proof.
intros Entry Fit Large E;unfold YRM in E.
pose proof Entry as(_&_&_&_&_&Low&_).
destruct(Yac3(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)as(nodes&w&fin&Ew&KeyRoom&Key&KeepK&Run&Result).
destruct(Yac3(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)as(order&x&z&Ex&NodeRoom&Node&KeepN&Run2&Result2).
destruct(Yac3(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)as(stop&y&last& (Cy&Ty&Loy&Ny&Hp&Ly&Limit) &OrderRoom&Ord&KeepO&Run3&Result3).
assert(Last:forall f,f=24 \/f=32 \/f=40 \/f=48 ->Yl t tab f=Yl y tab f).
{ intros f Cases;pose proof(Yac5 cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Yac0,Yl in*;rewrite<-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
split;[exists nodes,order;split;[unfold YmX;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem Yace {F} (s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yacc t tab heap cap stride/\ Yl t tab 24=Yl s tab 24.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydt _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaV eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydt pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Yacd st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YLL;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QDu.
Module QdN.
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
Import QT QU QN Qap Qaz QAZ Qsv Qek QQ Qil QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QaA QN QT QsX Qa6 Qbe QaZ Qao Qbb QpB Qgn Qsv Qes QoE QkN QqH Qzu QaL QBM Qs2 QDu.
Lemma grow_call_arrays {F} (s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZQ s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->Yacc t tab heap cap stride/\ Yl t tab 24=Yl s tab 24.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yt2 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Yace entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Definition Yacf {F} (s:state 64 F)tab size pos:=Yao s tab 0(n2w size) /\ Yao s tab 24 pos/\ forall f,f=32 \/f=40 \/f=48 ->memaddrs s(tab+n2w f)%w.
Lemma Yacg {F} (s t:state 64 F)tab heap idx size stride pos cap:code s=Yi ->Ya s(strlit "t")tab ->YZQ s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->Yacf s tab size pos ->w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->evaluate(Yt2,s)=(None,t) ->exists nodes order,YzU t tab idx size stride heap nodes order pos(2*cap).
Proof.
intros Code T Head Low Lim Fit Large((Dlen&Len) & (Dpos&Pos) &Dom)Ix P Fits Small E.
destruct(grow_call_arrays _ _ _ _ _ _ Code T Head Low Lim Fit Large E)as((nodes&order&Ranges&Below&Room&K&N&O) &Count).
pose proof(YacC _ _ _ _ _ _ Code T Head Low Lim Fit Large E)as L.
pose proof(YacB _ _ _ _ _ _ 8 ltac:(auto)Code T Head Low Lim Fit Large E)as Str.
pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
destruct Head as(_&_&_&Ds&S);change(Yl t tab 8=Yl s tab 8)in Str.
exists nodes,order;unfold YzU,Yao;repeat first[assumption|solve[nia]|solve[rewrite Dt;apply Dom;auto]|solve[rewrite Dt;assumption]|solve[congruence]|split].
Qed.
Theorem Yach {F} (s t:state 64 F)tab heap idx size stride pos cap ret:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->Yacf s tab size pos ->cap<w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes order,YzU t tab idx size stride heap nodes order pos(2*cap).
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots(Grow&Ix)P Width Size Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yabf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydt _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YGG=Some(ValWord(n2w 0)))by(unfold one;cbn[YGG eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye3 64)=Some n)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy7 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZQ two tab heap cap stride)by(unfold YZQ;auto).
assert(Test:eval two Yy7=Some(ValWord(n2w 1))).
{ unfold Yy7;cbn[eval];rewrite(Ydt two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt2,two)=(None,u))in Guard.
destruct(Yacg two u tab heap idx size stride pos cap Code T2 H Low Lim Fit Large Slots Ix P Width Size Guard)as(nodes&order&Layout).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyI _ _ _ _ Guard));exact T2).
exists nodes,order;eapply(YacZ u finish);[exact(proj1(evaluate_invariants _ _ _ _ End))| |exact Layout].
intros f Bound;exact(Yac8 u finish tab ret f Bound Tu End).
Qed.
Lemma Yaci {F} (s:state 64 F)tab heap idx size stride pos cap value:code s=Yi ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->Yacf s tab size pos ->cap<w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->YacL s tab idx.
Proof.
intros Code T V Head Hp Low Lim Small Fit Large Slots Ix P Width Size entry z pre fin ret Node C Te Dom Mem Gl ->Tail field Field.
assert(H:Ydj entry tab(n2w 0)idx cap stride)by(unfold Ydj,Yl in*;rewrite Dom,Mem;exact Head).
assert(S:Yacf entry tab size pos)by(unfold Yacf,Yao,Yl in*;rewrite Dom,Mem;exact Slots).
assert(He:Yn entry heap)by(unfold Yn;rewrite Gl;exact Hp).
destruct(Yach entry z tab heap idx size stride pos cap _(eq_trans C Code)Te H He Low Lim Small Fit Large S Ix P Width Size Node)as(nodes&order&Post).
set(pre:=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z))in*.
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node),C;exact Code).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
eapply(YacY pre fin tab idx size stride heap nodes order pos(2*cap)value ret Cp Tp(YaT _ _ _)Vp Post Tail);unfold YacK in Field;lia.
Qed.
Theorem Yacj {F} (s t:state 64 F)tab heap idx size stride pos cap value ret k:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->Yi9(2*cap)stride ->Yacf s tab size pos ->cap<w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->source_work YE YjI s=Some k ->k<=YacN idx cap stride size.
Proof.
intros M T Value Head Hp Low Lim Small Fits Large Fits2 Slots Ix P Width Size E W.
destruct(proj1 Slots)as(D&L).
eapply(YacP s t tab heap idx cap stride size ret k M T Head Hp Low Lim D L Small Size Fits Large);[| |exact E|exact W].
- unfold YacH;destruct(N.ltb_spec cap(w2n idx));[exact Fits2|lia].
- intros vs ls Args Lookup;cbn[extra.OPT_MMAP eval]in Args;rewrite T,Value in Args;destruct(FLOOKUP(locals s)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<-|discriminate Lookup].
eapply(Yaci _ tab heap idx size stride pos cap value);[exact(proj1 M)|reflexivity|reflexivity|exact Head|exact Hp|exact Low|exact Lim|exact Small|exact Fits|exact Large|exact Slots|exact Ix|exact P|exact Width|exact Size].
Qed.
Definition YdQ {F} (s:state 64 F)tab keys nodes order pos size stride cap:=YmX tab nodes order cap/\ w2n tab+88<=w2n keys/\ w2n keys+(cap+1)*stride<=w2n nodes/\ w2n pos<=cap/\ size<=stride/\ Yao s tab 0(n2w size) /\ Yao s tab 8(n2w stride) /\ Yao s tab 32 keys/\ Yao s tab 40 nodes/\ Yao s tab 24 pos/\ Yao s tab 48 order.
Definition Yack next cap stride size:=356+96*YrA size+(if next<?cap then 0 else 1+Yaac cap stride).
Theorem Yacl {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret k:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->source_work YE YjI s=Some k ->k<=Yack(w2n idx)cap stride size.
Proof.
intros M T Value Head Hp Low Lim Min Next(Ranges&B&Room&P&Width&Len&Str&K&N&Count&O)E W.
pose proof Ranges as(B0&RoomN&RoomO).
change(w2n Yy)with 2952790016 in RoomO.
assert(Fit:Yi9 cap stride/\ YjM cap stride/\ Yi9(2*cap)stride).
{ unfold Yi9,YjM;repeat split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as(Fits&Large&Fits2).
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Size:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
unfold Yack;rewrite<-(YacQ(w2n idx)cap stride size Min Next Small),n2w_w2n.
destruct(N.le_gt_cases(w2n idx)cap)as[Within|Grow].
- apply(Yacb s t tab heap idx size stride keys nodes order pos cap value ret k M T Value Head Hp Low Lim ltac:(lia)Fits Large);[|exact E|exact W].
assert(Times:w2n idx*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Within).
assert(SlotRoom:w2n keys+w2n idx*stride+size<=w2n nodes)by(rewrite N.mul_add_distr_r,N.mul_1_l in Room;lia).
unfold YzU;repeat first[assumption|split].
- apply(Yacj s t tab heap idx size stride pos cap value ret k M T Value Head Hp Low Lim ltac:(lia)Fits Large Fits2);try assumption;try lia.
unfold Yacf;split;[exact Len|split;[exact Count|]];intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)].
Qed.
End QdN.
Module Q2j.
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
Import QQ Qap Qaz QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qa34 Qxa Qh3 Qbe QAh QxY Qek QaO Qab.
Fixpoint walk_preserves key(p:prog 64):bool:=match p with|panLang.Skip|panLang.Break|panLang.Continue=>true|Assign Local k _=>negb(bool_decide(k=key)) |Dec k _ _ q=>negb(bool_decide(k=key)) &&walk_preserves key q|Seq l r|If _ l r=>walk_preserves key l&&walk_preserves key r|While _ q=>walk_preserves key q|_=>false end.
Definition Yacm {F} key(s:state 64 F):=(Yj s,FLOOKUP(locals s)key).
Definition Yacn(r:option(result 64)):=match r with Some(panSem.Return _)=>False|_=>True end.
Definition Yaco {F} key p:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) -> (resumes r ->Yacm key t=Yacm key s) /\ Yacn r.
Lemma Yacp {F} key g b:@Yaco F key b -> @Yaco F key(While g b).
Proof.
intros Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
destruct(negb _);[|injection E as<- <-;split;[intro;reflexivity|exact I]];destruct(clock s=?0)eqn:Z;[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[o|]u]eqn:R;pose proof(evaluate_clock _ _ _ _ R)as Cl;cbn[clock dec_clock set_clock]in Cl;destruct(Body _ _ _ R)as(Obs&Good);unfold dec_clock in Obs.
1:destruct o;try solve[injection E as<- <-;split;[intro;apply Obs;exact I||contradiction|exact I]];try contradiction.
all:destruct(IH(clock u)ltac:(lia)u eq_refl t r E)as(K&Ok);split;[intro Res;rewrite(K Res);apply Obs;exact I|exact Ok].
Qed.
Lemma Y60 {F} key p:walk_preserves key p=true -> @Yaco F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply Yacp,IHp,C].
all:intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
- apply Bool.andb_true_iff in C as[Diff Safe];assert(Ne:m<>key)by(intro Eq;subst m;change(negb(bool_decide(key=key))=true)in Diff;assert(Q:bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);rewrite Q in Diff;discriminate).
destruct(eval st e);[destruct(bool_decide _)in E|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
lazymatch type of E with context[evaluate(p,?entry)]=>destruct(evaluate(p,entry))as[o u]eqn:R in E end;injection E as<- <-;destruct(IHp Safe _ _ _ R)as(H&Ok);split;[intro Res;specialize(H Res)|exact Ok].
change((Yj u,FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key)=(Yj st,FLOOKUP(locals st)key)).
change((Yj u,FLOOKUP(locals u)key)=(Yj st,FLOOKUP(locals st|+ (m,v))key))in H.
rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE in H;repeat destruct(decide _);congruence.
- destruct v;try discriminate C;cbn[walk_preserves]in C.
destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
injection E as<- <-;split;[intro Res|exact I];unfold Yacm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst m;assert(Q:bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);rewrite Q in C;discriminate|reflexivity].
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:R.
+injection E as<- <-;exact(IHp1 A _ _ _ R).
+destruct(IHp1 A _ _ _ R)as[H _];rewrite<-(H I);exact(IHp2 B _ _ _ E).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.
Lemma Yacq {F} (s t:state 64 F)v:evaluate(YsI,s)<>(Some(panSem.Return v),t).
Proof. intro E;exact(proj2(Y60(strlit "t")YsI eq_refl s t _ E)). Qed.
Theorem Yacr {F} (s t:state 64 F)tail nodes root bits live tag d width ret k:mapped s ->YqH s nodes bits live tag ->live root ->Ya s(strlit "d")d ->w2n d<=w2n bits ->w2n d<=width ->eval s(YvJ 40)=Some(ValWord nodes) ->eval s(YvJ 56)=Some(ValWord root) ->evaluate(YE2 tail,s)=(Some(panSem.Return ret),t) ->source_work YE(YE2 tail)s=Some k ->exists(u fin:state 64 F)h,mapped u/\ Yj u=Yj s/\ FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\ FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YE tail u=Some h/\ k<=13+YabH width+h.
Proof.
intros M O Live D Cut Width Nodes Root E W.
destruct(Y2w _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A& ->).
change(eval s(YvJ 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(Y2w _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B& ->).
destruct(Y2w _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YvJ 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YvJ 56)=eval s(YvJ 56))by(unfold YvJ;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabW s nodes root)in*.
destruct(YaaY _ _ _ _ _ _(@Yacq F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(YabK entry u nodes bits live tag root d width None j M O Live ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]])ltac:(repeat(apply Yat;[discriminate|]);exact D) (YaT _ _ _)Cut Width Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(Y60(strlit "t")YsI eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y60(strlit "value")YsI eq_refl entry u _ Loop)I)as Val.
unfold Yacm in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabW in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YI _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
change(5+(2+(5+(1+(j+h))))<=13+YabH width+h);lia.
Qed.
End Q2j.
Module Qa37.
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
Import QQ Qap Qaz QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QOe QaR Qa34 Qh3 QAh Qzu Qa35 QdN Qes Qae QaL Qab Q2j Qad QsX QZ.
Definition YZ7:=YabD(YE2 YjI).
Definition Yacs size next cap stride:=option_map(fun search=>search+Yack next cap stride size) (YabX size).
Theorem Yact {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root bits live tag value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->YqH s nodes bits live tag ->live root ->size*8<=w2n bits ->Yao s tab 56 root ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->Yacs size(w2n idx)cap stride=Some price ->evaluate(YZ7,s)=(Some(panSem.Return ret),t) ->source_work YE YZ7 s=Some k ->k<=price.
Proof.
intros M T V K O Live Wbit(Dr&R)Head Hp Low Limit Min Next Layout Quote E W.
unfold Yacs,YabX in Quote;destruct(YabB size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(5+(2+(5+(1+YabH(8*size)))))+Yack(w2n idx)cap stride size)=Some price)in Quote.
assert(P:price=8+p+(5+(2+(5+(1+YabH(8*size)))))+Yack(w2n idx)cap stride size)by congruence.
destruct(YabV _ _ _ _ _ _ _ M K ltac:(pose proof(w2n_lt bits);lia)Price E W)as(cont&z&d&j&Same&D&Bound&Map&Setup&J&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(Yacr st z YjI nodes root bits live tag d(8*size)ret j Map O Live D ltac:(lia)ltac:(lia) (Ydt st tab 40 nodes Ts Dn N) (Ydt st tab 56 root Ts Dr R)Setup J)as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&Prefix).
change(Yj u=Yj s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydj u tab(n2w 0)idx cap stride)by(unfold Ydj,Yl in*;rewrite Mem,Dom;exact Head).
assert(Lu:YdQ u tab keys nodes order pos size stride cap)by(unfold YdQ,Yao,Yl in*;rewrite Mem,Dom;exact Layout).
pose proof(Yacl u fin tab heap idx size stride keys nodes order pos cap value ret h Mu Tu' Vu' Hu ltac:(unfold Yn;rewrite Globals;exact Hp)Low Limit Min Next Lu Alloc H);lia.
Qed.
End Qa37.
Module QQx.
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
Import QQ Qap Qaz QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QOe QaR Qh3 QdN Qes Qae QaL Qab Qad Qa37 Qa2x Qsz QAZ Qbf QlO Qe7 QbZ.
Definition YqM:=site[nested;nested;nested;nested;right_seq] (Yh guestFn_htab_set).
Definition YQd:=match YqM with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition Yacu:exp 64:=Cmp NotEqual(Var Local(strlit "eq")) (Const(n2w 0)).
Definition Yacv:=Seq(If Yacu YQd panLang.Skip)YZ7.
Lemma Yacw:YqM=DecCall(strlit "eq")One(strlit "memeq") [Yo7;Var Local(strlit "key");Var Local(strlit "klen")]Yacv.
Proof. reflexivity. Qed.
Lemma Yacx {F} (s t:state 64 F):evaluate(YQd,s)<>(None,t).
Proof.
intro E;let literal:=eval cbv[YQd YqM site Yh guestFn_htab_set panLang.body]in YQd in change YQd with literal in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[r|]u]in E end;[discriminate E|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma Yacy:Ydp Yta YQd=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma Yacz {F} (s t:state 64 F)ret k rest:mapped s -> (forall u h,evaluate(YZ7,s)=(Some(panSem.Return ret),u) ->source_work YE YZ7 s=Some h ->h<=rest) ->evaluate(Yacv,s)=(Some(panSem.Return ret),t) ->source_work YE Yacv s=Some k ->k<=N.max 19(6+rest).
Proof.
intros M Tail E W;unfold Yacv in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Yacu)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Test.
- destruct(evaluate(YQd,s))as[[r|]u]eqn:R;[injection E as -> ->|exact(False_ind _(Yacx _ _ R))].
rewrite<-YaR in W;destruct(YaB YE YQd s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Yeg _ Yvz _ _ Yacy s _ _ _ M R ltac:(discriminate)H).
change(1+(4+h)<=N.max 19(6+rest));lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W.
rewrite<-YaR in W;destruct(YaB YE YZ7 s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Tail _ _ E H);change(1+(5+h)<=N.max 19(6+rest));lia.
Qed.
Definition Yad0 size rest:=option_map(fun p=>8+p+N.max 19(6+rest)) (YWS size).
Theorem Yad1 {F} (s t:state 64 F)size rest price ret k:mapped s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 -> (forall fuel val(u:state 64 F)h,let cont:=set_clock fuel(set_var(strlit "eq")val s)in evaluate(YZ7,cont)=(Some(panSem.Return ret),u) ->source_work YE YZ7 cont=Some h ->h<=rest) ->Yad0 size rest=Some price ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->source_work YE YqM s=Some k ->k<=price.
Proof.
intros M Len Fit Tail Quote E W;unfold Yad0 in Quote;destruct(YWS size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+N.max 19(6+rest))=Some price)in Quote;assert(P:price=8+p+N.max 19(6+rest))by congruence.
rewrite Yacw in E,W;destruct(YaZF _ _ _ _ _ _ _ _ _ E W)as(vs&body&ls&sh&val&z&fin&j&h&A&L&Call&J&End&H& ->).
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite Len in A;destruct(eval s Yo7),(eval s(Var Local(strlit "key")));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZn entry size p j Price eq_refl Fit J)as Cmp.
pose proof(YZx entry z _(proj1 M)Call)as Frame.
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Eq:cont=set_clock(clock cont) (set_var(strlit "eq")val s))by(apply YaXv;[reflexivity|exact Frame]).
pose proof(Yacz cont fin ret h rest(YI _ entry _ _ Call M)ltac:(intros u n;rewrite Eq at 1 2;apply Tail)End H)as Post.
change(8+(j+h)<=price);lia.
Qed.
Definition Yad2 size next cap stride:=match Yacs size next cap stride with Some rest=>Yad0 size rest|None=>None end.
Theorem Yad3 {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root bits live tag value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->YqH s nodes bits live tag ->live root ->size*8<=w2n bits ->Yao s tab 56 root ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->Yad2 size(w2n idx)cap stride=Some price ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->source_work YE YqM s=Some k ->k<=price.
Proof.
intros M T V K O Live Bits Slot Head Hp Low Limit Min Next Layout Quote E W.
unfold Yad2 in Quote;destruct(Yacs size(w2n idx)cap stride)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(pose proof(w2n_lt bits);change(dimword 64)with 18446744073709551616 in*;lia).
eapply(Yad1 s t size rest price ret k M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
eapply(Yact cont u tab heap idx size stride keys nodes order pos cap root bits live tag value ret h rest M);try assumption;try exact Slot;try exact Head;try exact Hp;try exact Layout;try exact O.
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QQx.
Module Qa38.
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
Import QQ Qap Qaz QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qh3 Qbe QdN Qes Qae QaL Qab Qad Qil QsX QZ Qsz Qbf QlO Qe7 QbZ QQx QeM QkN QAZ QxY QoE Qek.
Lemma Yad4 {F} (s t:state 64 F)tab heap idx size stride cap ret k:mapped s ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yao s tab 0(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(YqE,s)=(Some(panSem.Return ret),t) ->source_work YE YqE s=Some k ->k<=12+YacE(n2w 0)idx cap stride size.
Proof.
intros Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(YaZF _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YacF entry z tab heap(n2w 0)idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J)as Bound.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Yeg Yta Yvz _ _ YaaM st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
change(4+(j+h)<=12+YacE(n2w 0)idx cap stride size);lia.
Qed.
Definition set_leaf_branch:=Seq(If YmV YqE panLang.Skip)YqM.
Lemma Yad5 {F} (s t:state 64 F)ret k a b: (forall u h,evaluate(YqE,s)=(Some(panSem.Return ret),u) ->source_work YE YqE s=Some h ->h<=a) -> (forall u h,evaluate(YqM,s)=(Some(panSem.Return ret),u) ->source_work YE YqM s=Some h ->h<=b) ->evaluate(set_leaf_branch,s)=(Some(panSem.Return ret),t) ->source_work YE set_leaf_branch s=Some k ->k<=N.max(5+a) (6+b).
Proof.
intros First Cmp E W;unfold set_leaf_branch in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s YmV)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Test.
- destruct(evaluate(YqE,s))as[[r|]u]eqn:R;[injection E as -> ->|exact(False_ind _(YaaO _ _ R))].
rewrite<-YaR in W;destruct(YaB YE YqE s)as(h&H);rewrite H in W;injection W as<-.
pose proof(First _ _ eq_refl H);change(1+(4+h)<=N.max(5+a) (6+b));lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W.
rewrite<-YaR in W;destruct(YaB YE YqM s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Cmp _ _ E H);change(1+(5+h)<=N.max(5+a) (6+b));lia.
Qed.
Definition Yad6 size idx cap stride root:=option_map(fun comparison=>18+YK0 root(size*8)+N.max(5+(12+YacE(n2w 0)idx cap stride size)) (6+comparison)) (Yad2 size(w2n idx)cap stride).
Theorem Yad7 {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root live tag value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YqH s nodes(n2w(size*8))live tag ->live root ->Yao s tab 56 root ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->Yad6 size idx cap stride root=Some price ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_set)s=Some k ->k<=price.
Proof.
intros M T V O Live Root Head Hp Low Lim Min Next Layout Quote E W.
unfold Yad6 in Quote;destruct(Yad2 size(w2n idx)cap stride)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+YK0 root(size*8)+N.max(5+(12+YacE(n2w 0)idx cap stride size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+YK0 root(size*8)+N.max(5+(12+YacE(n2w 0)idx cap stride size)) (6+cmp))by congruence.
pose proof Layout as((Hdr&RN&RO) &RK&Room&Count&Sz&Len&Str&Ks&Ns&_).
change(w2n Yy)with 2952790016 in RO.
assert(Fits:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(Y2w _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(Y2w _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(YaZF _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=YK0 root(size*8)).
{ eapply(YaYj entry tab(n2w size)nodes root live tag(size*8)M eq_refl);[| | |exact Call|discriminate|exact Cost].
- intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- intro;rewrite word_mul_n2w;split;assumption.
- rewrite w2n_n2w,N.mod_small by lia;lia. }
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(Y2w _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yl in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yn st0 heap)by(unfold Yn;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yao s tab off w ->Yao st0 tab off w)by(unfold Yao,Yl;intros;rewrite Mem,Dom;assumption).
assert(Lu:YdQ st0 tab keys nodes order pos size stride cap)by(unfold YdQ,Yao,Yl in*;rewrite Dom,Mem;exact Layout).
assert(Ou:YqH st0 nodes(n2w(size*8))live tag)by(unfold YqH,Ylz,YfQ in*;rewrite Dom,Mem;exact O).
pose proof(Yad5 st0 last ret h1(12+YacE(n2w 0)idx cap stride size)cmp(fun u n=>Yad4 st0 u tab heap idx size stride cap ret n Map Ts Hu Hp0 Low Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits)) (fun u n=>Yad3 st0 u tab heap idx size stride keys nodes order pos cap root(n2w(size*8))live tag value ret n cmp Map Ts Vs Len0 Ou Live ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Slots _ _ Root)Hu Hp0 Low Lim Min Next Lu Cmp)End H1)as Branch.
change(5+(5+(3+(j+(5+h1))))<=price);lia.
Qed.
End Qa38.
Module Qlk.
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
Import Qap Qaz QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qab Qe7 QbZ Qrl Qao.
Lemma YBE {F} (s t:state 64 F)f args k:let p:=Call(Some(None,None))f args in evaluate(p,s)=(None,t) ->source_work YE p s=Some k ->exists vs body ls sh rv z j,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(body,(ls,sh)) /\ let entry:=set_locals ls(dec_clock s)in evaluate(body,entry)=(Some(panSem.Return rv),z) /\ source_work YE body entry=Some j/\ t=set_locals(locals s)z/\ k=YE p+j.
Proof.
intros p E W;unfold p in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;try discriminate E;destruct(clock s=?0);try discriminate E.
rewrite fix_clock_evaluate in E;set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(body,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);try discriminate E;injection E as<-.
destruct(YaB YE body entry)as(j&J);rewrite J in W;injection W as<-.
exists vs,body,ls,sh,v,z,j;repeat split;try reflexivity;try exact B;try exact J;try exact L;unfold p;rewrite N.add_0_r;reflexivity.
Qed.
Definition YKz:exp 64:=Cmp Equal(Var Local(strlit "c")) (Const(n2w 3000)).
Definition Y08:prog 64:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "addr")].
End Qlk.
Module Qa39.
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
Import QaY QU QT Qa01 Qbf QpF Qb4 Qap QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QfS Qa0i Qmv QlO.
Import panProps.
Import Qa31 Qa1 Qax QaA Qtv QqJ Qa00.
Local Opaque evaluate Yi.
Definition Yad8 input(s:state 64 HostMemory):=ffi_state_oracle(panSem.ffi s)=sourceOracle/\ ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input/\ sh_memaddrs s=sharedDomain/\ 1073741808<YyM input.
Definition Yad9 tail:=Dec(strlit "len")One(panLang.Const(n2w 0)) (Seq Yaaj tail).
Lemma YadA input(s:state 64 HostMemory):Yad8 input s ->let start:=set_var(strlit "len") (ValWord(n2w 0))s in exists mid,evaluate(Yaaj,start)=(None,mid) /\ Yad8 input mid/\ Ya mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s/\ memaddrs mid=memaddrs s.
Proof.
intros(Oracle&Host&Domain&Big)start.
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMy).
destruct(YaC7 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
eexists;split.
- unfold Yaaj;rewrite evaluate_eqn;cbn[evaluate_body eval lookup_kvar].
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z;exact Read.
- repeat split;try assumption;try reflexivity.
Qed.
Definition YadB:exp 64:=Cmp Lower(panLang.Const(n2w 1073741808)) (Var Local(strlit "len")).
Definition pre_guard:=If YadB(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Definition YadC:=match Yh guestFn_precheck_host_ssz_header with Dec _ _ _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Lemma pre_shape:Yh guestFn_precheck_host_ssz_header=Yad9(Seq pre_guard YadC).
Proof. reflexivity. Qed.
Lemma YadD {F} (s:state 64 F)w:Ya s(strlit "len")w ->1073741808<w2n w ->evaluate(pre_guard,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros L Big;unfold pre_guard,YadB;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite L;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 1073741808:word 64))with 1073741808;apply N.ltb_lt in Big;rewrite Big;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s));rewrite evaluate_eqn;reflexivity.
Qed.
Lemma header_return input(s t:state 64 HostMemory)tail v:Yad8 input s ->evaluate(Yad9 tail,s)=(Some(panSem.Return v),t) ->exists mid last,Yad8 input mid/\ Ya mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s/\ evaluate(tail,mid)=(Some(panSem.Return v),last) /\ t=set_locals(res_var(locals last)(strlit "len",FLOOKUP(locals s)(strlit "len")))last.
Proof.
intros H E;destruct(YadA input s H)as(mid&Read&Hm&L&C&Mem).
destruct(returned_decl _ _ _ _ _ _ _ E)as(z&last& [= <-] &A& ->).
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate,Read in A.
exists mid,last;auto.
Qed.
Lemma YadE input(s t:state 64 HostMemory)v:Yad8 input s ->evaluate(Yh guestFn_precheck_host_ssz_header,s)=(Some(panSem.Return v),t) ->Yad8 input t.
Proof.
rewrite pre_shape;intros H E;destruct(header_return _ _ _ _ _ H E)as(mid&last&Hm&L&C&R& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(YadD _ _ L(proj2(proj2(proj2 Hm))))in R;injection R as _<-;exact Hm.
Qed.
Lemma YadF input(s t:state 64 HostMemory)v:mapped s ->Yad8 input s ->evaluate(blob,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change blob with(Yad9(Seq length_guard Ya2r))in E.
destruct(header_return _ _ _ _ _ H E)as(mid&last&Hm&L&C&R&_).
apply Y5b in R;[|exact(eq_trans C(proj1 M))].
destruct R as[G _];cbn[eval]in G;rewrite L in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G.
pose proof(proj2(proj2(proj2 H)))as Big;apply N.ltb_lt in Big.
change(w2n(n2w 1073741808:word 64))with 1073741808 in G;unfold YyM in Big;rewrite Big in G;discriminate.
Qed.
Definition YadG:=match Ydp Yta pre_guard with Some n=>n|None=>0 end.
Definition YadH:=2+(1+(YE Yaaj+(1+(YadG+0)))).
Lemma YadI input(s:state 64 HostMemory):mapped s ->Yad8 input s ->Ybr s(Yh guestFn_precheck_host_ssz_header)YadH.
Proof.
intros M H r t k E Nt W;rewrite pre_shape in E,W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W);intros v[= <-]u o h R G J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(Yr7 start Yaaj _(YE Yaaj) (1+(YadG+0))_ _ o u h R G J).
- intros res last j;apply(Yeg Yta Yvz);[reflexivity|exact M].
- intros mid A;destruct(YadA input s H)as(z&Read&Hm&L&C&Mem).
change(evaluate(Yaaj,start)=(None,z))in Read;rewrite A in Read;injection Read as<-.
apply Yr7.
+intros res last j;apply(Yeg Yta Yvz);[reflexivity|split;[rewrite C;exact(proj1 M)|rewrite Mem;exact(proj2 M)]].
+intros last Run;rewrite(YadD _ _ L(proj2(proj2(proj2 Hm))))in Run;discriminate.
Qed.
Import Qlk Qaz.
Definition Y6n:=discard "precheck_host_ssz_header" [].
Definition YadJ:=match Yh guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
Definition YadK:=1+((YE Y6n+YadH)+(YE YadJ+(Yaak+0))).
Theorem YadL input(s:state 64 HostMemory):mapped s ->Yad8 input s ->Qb4.Ybr s(Yh guestFn_decode_host_input)YadK.
Proof.
intros M H;change(Yh guestFn_decode_host_input)with(Seq Y6n YadJ).
apply Yr7.
- apply YaXC;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(YadI input(set_locals ls(dec_clock s))M H).
- intros mid A;pose proof(YI _ _ _ _ A M)as Mm;destruct(YaB YE Y6n s)as(j&J).
destruct(YBE s mid _ _ j A J)as(vs&b&ls&sh&v&z&h& [= <-] &L&R&_& -> &_).
unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
assert(Hm:Yad8 input z)by(exact(YadE input(set_locals ls(dec_clock s))_ _ H R)).
unfold YadJ;apply YaKp with(post:=fun _=>False);[exact Mm| |intros u locals Mu[]].
intros ps p ret locals D;rewrite input_blob_decl in D;injection D as<- <- <-;split.
+destruct Hm as(O&Host&Domain&Cap);exact(Yaal input(set_locals locals(dec_clock(set_locals(panSem.locals s)z)))Mm O Host Domain Cap).
+intros rv u E;exact(YadF input(set_locals locals(dec_clock(set_locals(panSem.locals s)z)))_ _ Mm Hm E).
Qed.
Lemma YadM {F} (a b:state 64 F)v:evaluate(Y6n,a)<>(Some(panSem.Return v),b).
Proof.
unfold Y6n,discard;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|discriminate];destruct(clock a=?0);[discriminate|].
rewrite fix_clock_evaluate;destruct(evaluate(p,_))as[[res|]u];[destruct res|];try discriminate.
destruct(bool_decide _);discriminate.
Qed.
Lemma YadN input(s t:state 64 HostMemory)v:mapped s ->Yad8 input s ->evaluate(Yh guestFn_decode_host_input,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change(Yh guestFn_decode_host_input)with(Seq Y6n YadJ)in E.
destruct(YdA Y6n YadJ s t v YadM E)as(mid&A&Bind).
pose proof(YI _ _ _ _ A M)as Mm.
destruct(YaB YE Y6n s)as(j&J).
destruct(YBE s mid _ _ j A J)as(vs&b&ls&sh&rv&z&h& [= <-] &L&R&_& -> &_).
unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(YadE input(set_locals ls(dec_clock s))z rv H R)as Hz.
destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(args&p&ls' &sh' &rv' &u&last& [= <-] &L' &R' &_).
unfold lookup_code in L';rewrite(proj1 Mm),input_blob_decl in L';destruct(_&&_)%bool in L';[injection L' as<- _ _|discriminate].
exact(YadF input(set_locals ls'(dec_clock(set_locals(panSem.locals s)z)))u rv' Mm Hz R').
Qed.
End Qa39.
Module QRi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QhC.
Import QaO.
Definition YadO name:exp 64:=RField 0(Var Local name).
Definition Yq name key:exp 64:=Op Add[YadO name;Panop Mul[Var Local key;Const(n2w 16)]].
Lemma YadP {F} (s:state 64 F)name key p i:eval s(YadO name)=Some(ValWord p) ->Ya s key i ->eval s(Yq name key)=Some(ValWord(YgU p i 16)).
Proof.
intros P I;unfold Yq;cbn[eval extra.OPT_MMAP] ;rewrite P,I.
change(Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord(YgU p i 16))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YadQ {F} name body(s t:state 64 F)r:framed name body=true ->evaluate(body,s)=(r,t) ->resumes r ->eval t(YadO name)=eval s(YadO name).
Proof. intros C E active;cbn[YadO eval];rewrite(Ybf _ _ C s t r E active);reflexivity. Qed.
Lemma YadR {F} (s:state 64 F)name key i w:Ya s key i ->eval s(Yq name key)=Some(ValWord w) ->exists p,eval s(YadO name)=Some(ValWord p) /\ w=YgU p i 16.
Proof.
intro I;unfold Yq;cbn[eval extra.OPT_MMAP];rewrite I.
destruct(eval s(YadO name))as[[[p]|xs|nm xs]|]eqn:P;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord w))in H.
rewrite(proj1 WORD_ADD_0)in H;injection H as<-;exists p;auto.
Qed.
Definition YadS {F} name key body:=forall(s t:state 64 F),mapped s ->evaluate(body,s)=(None,t) ->exists w,eval s(Yq name key)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
End QRi.
Module QYh.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QaB QhC.
Import string.
Import mlstring.
Import QOd QN QT Qe7.
Import Ast.
Import QRi QaB.
Definition YEm:=match Yh guestFn_decode_access_list with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b|_=>panLang.Skip end.
Fixpoint first_while(p:prog 64) :option(exp 64*prog 64) :=match p with While g b=>Some(g,b) |Seq a b|If _ a b=>match first_while a with Some v=>Some v|None=>first_while b end|Dec _ _ _ q|DecCall _ _ _ _ q=>first_while q|_=>None end.
Definition YadT:=match first_while YEm with Some(_,b)=>b|None=>panLang.Skip end.
Lemma YadU {F} : @YadS F(strlit "lst") (strlit "i")YEm.
Proof. intros s t M E. destruct(Ya9g YEm(Yq(strlit "lst") (strlit "i"))false s t None eq_refl E(or_introl eq_refl))as[v V].
exact(Ya7K _ _ _ _(proj2 M)V). Qed.
Lemma YadV {F} dst sh f e es p(s t:state 64 F)ret:evaluate(DecCall dst sh f(e::es)p,s)=(Some(panSem.Return ret),t) ->exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];destruct(eval s e);[eauto|discriminate]. Qed.
Lemma YadW:FLOOKUP Yi(strlit "tx_fixed_bytes")=Some([(strlit "arr",One);(strlit "i",One);(strlit "width",One)],(Yh guestFn_tx_fixed_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YadX {F} arr idx width p ls sh(s t:state 64 F)ret:mapped s ->lookup_code Yi(strlit "tx_fixed_bytes") [arr;idx;width]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls s)=(Some(panSem.Return ret),t) ->exists a i,arr=ValWord a/\ idx=ValWord i/\ sourceBase<=w2n(YgU a i 16)<heapEnd.
Proof.
intros M L E;unfold lookup_code in L;rewrite YadW in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
unfold Yh in E;cbn[guestFn_tx_fixed_bytes body]in E.
apply YadV in E as[v V].
match type of V with eval ?entry _=_=>set(st:=entry)in V end.
destruct(Ya7K false(indexed_address(strlit "arr") (strlit "i")16)st v(proj2 M)V)as(w&A&bound).
destruct(Ya7I _ _ _ _ _ A)as(a&i&P&I&Eq);injection Eq as ->.
assert(A':Some arr=Some(ValWord a)).
{ unfold Ya,st in P;cbn[set_locals locals]in P.
change(FLOOKUP(((FEMPTY|+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "arr")=Some(ValWord a))in P.
rewrite !FLOOKUP_UPDATE in P;exact P. }
assert(I':Some idx=Some(ValWord i)).
{ unfold Ya,st in I;cbn[set_locals locals]in I.
change(FLOOKUP(((FEMPTY|+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "i")=Some(ValWord i))in I.
rewrite !FLOOKUP_UPDATE in I;exact I. }
injection A' as ->;injection I' as ->;exists a,i;auto.
Qed.
Definition YadY:=match YadT with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YadZ {F} : @YadS F(strlit "slots") (strlit "j")YadT.
Proof.
intros s t M E;change YadT with(DecCall(strlit "k")One(strlit "tx_fixed_bytes") [YadO(strlit "slots");Var Local(strlit "j");Const(n2w 32)]YadY)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&p&ls&sh&ret&z&u&Args&Look&B&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YadO(strlit "slots")))as[arr|]eqn:A;[|discriminate Args].
destruct(eval s(Var Local(strlit "j")))as[idx|]eqn:I;[|discriminate Args].
injection Args as<-;rewrite(proj1 M)in Look.
destruct(YadX arr idx(ValWord(n2w 32))_ _ _(dec_clock s)_ _ M Look B)as(a&i& -> & -> &bound).
exists(YgU a i 16);split;[apply YadP;assumption|exact bound].
Qed.
End QYh.
Module Qa3A.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbR Qdx.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QfA Qnv.
Import string.
Import mlstring.
Import Qnv Qa0V QT Qe7.
Import Ast.
Import QRi QaO.
Fixpoint table_quote m(p:prog 64) :option N:=match p with|Dec _ _ _ q=>table_quote m q|Seq a b=>Yyj N.add(table_quote m a) (table_quote m b) |If _ a b=>Yyj N.max(table_quote m a) (table_quote m b) |DecCall _ _ f _ q=>Yyj(fun b n=>1+b+n) (FLOOKUP m f) (table_quote m q) |While(Cmp Lower(Var Local key) (RField _(Var Local name)))b=>option_map(fun n=>(1+n)*Yj3 16) (table_quote m b) |_=>nested_quote m p end.
Fixpoint table_checks {F} (p:prog 64) :Prop:=match p with|Dec _ _ _ b|DecCall _ _ _ _ b=>@table_checks F b|Seq a b|If _ a b=>@table_checks F a/\ @table_checks F b|While(Cmp Lower(Var Local key) (RField _(Var Local name)))b=>framed name b=true/\ nested_stride key b=Some 1/\ @YadS F name key b/\ @table_checks F b|_=>True end.
Local Opaque nested_quote.
Local Opaque Ya9e.
End Qa3A.
Module Qa3B.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QaB QhC.
Import string.
Import mlstring.
Import QOd Qa0V QT Qe7.
Import Ast.
Import QRi QaB QYh.
Definition Yada fn:=match Yh fn with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b|_=>panLang.Skip end.
Lemma Yadb {F} : @YadS F(strlit "lst") (strlit "i") (Yada guestFn_decode_authorizations).
Proof. intros s t M E.
destruct(Ya9g(Yada guestFn_decode_authorizations) (Yq(strlit "lst") (strlit "i"))false s t None eq_refl E(or_introl eq_refl))as[v V].
exact(Ya7K _ _ _ _(proj2 M)V). Qed.
Lemma Yadc {F} : @YadS F(strlit "lst") (strlit "i") (Yada guestFn_decode_blob_hashes).
Proof.
intros s t M E;unfold Yada,Yh in E;cbn[guestFn_decode_blob_hashes body]in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&p&ls&sh&ret&z&u&Args&Look&B&_).
change(extra.OPT_MMAP(eval s) [YadO(strlit "lst");Var Local(strlit "i");Const(n2w 32)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YadO(strlit "lst")))as[arr|]eqn:A;[|discriminate Args].
destruct(eval s(Var Local(strlit "i")))as[idx|]eqn:I;[|discriminate Args].
injection Args as<-;rewrite(proj1 M)in Look.
destruct(YadX arr idx(ValWord(n2w 32))_ _ _(dec_clock s)_ _ M Look B)as(a&i& -> & -> &bound).
exists(YgU a i 16);split;[apply YadP;assumption|exact bound].
Qed.
Local Opaque Ya9e.
End Qa3B.
Module Qa3C.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QcW QQ Qdx.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QfA.
Import QaO QOd QRi Qbt Qap.
Theorem Yadd {F} name key rhs body b:framed name body=true ->nested_stride key body=Some 1 -> @YadS F name key body -> @Yb7 F YE body b ->let p:=While(Cmp Lower(Var Local key)rhs)body in @Yb7 F YE p(YE p+(YE p+b)*Yj3 16).
Proof.
intros frame step inside price p s r t k M E nt W.
set(rank:=fun st:state 64 F=>1+match eval st(Yq name key)with Some(Val(Word w))=>Yxq w 16|_=>0 end).
unfold p in*;clear p.
set(g:=Cmp Lower(Var Local key)rhs:exp 64)in*.
assert(cost:k<=YE(While g body)+(YE(While g body)+b)*rank s).
{ eapply(Yn7 YE g body(fun st j=>mapped st/\ j=rank st)b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz clk B good.
destruct(lower_true _ _ _ _ G nz)as(i&up&I&U&L).
pose proof(Yhx _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta.
split;[intros h H;exact(price(dec_clock st)_ _ h Map B good H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia|contradiction].
destruct(inside(dec_clock st)u Map B)as(w&A&valid).
destruct(YadR(dec_clock st)_ _ _ _ I A)as(p&P& ->).
pose proof(YadQ _ _ _ _ _ frame B Logic.I)as same.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite(YadP u name key p _ ltac:(now rewrite same)delta),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya25;[split;reflexivity||discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold Yj3.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Yxq;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import string.
Import mlstring.
Import Ast.
Import Qbf QYh Qa3B.
Fixpoint descriptor_extra depth(callee:mlstring->option N) (g:exp 64) (b:prog 64):option N:=match depth with O=>None|S d=>option_map(fun price=>(YE(While g b)+price)*Yj3 16) (normal_quote_using(descriptor_extra d callee)callee b)end.
Definition Yade callee:=normal_quote_using(descriptor_extra 2 callee)callee.
Lemma Yadf {F} depth c name key rhs b: @Yds F c ->framed name b=true ->nested_stride key b=Some 1 -> @YadS F name key b -> @loop_obligations(descriptor_extra depth c)F b -> @loop_obligations(descriptor_extra(S depth)c)F(While(Cmp Lower(Var Local key)rhs)b).
Proof.
intros Env Fr Nxt Inside Checks n Q;cbn[descriptor_extra]in Q.
destruct(normal_quote_using _ _ _)as[price|]eqn:Quote;[|discriminate Q].
injection Q as<-;apply(Yadd name key rhs b price Fr Nxt Inside).
exact(YBK _ _ Env _ _ Checks Quote).
Qed.
Lemma Yadg {F} c: @Yds F c ->forall p n, (p=QT.Yh guestFn_decode_access_list \/p=QT.Yh guestFn_decode_authorizations \/p=QT.Yh guestFn_decode_blob_hashes) ->Yade c p=Some n -> @Yb7 F YE p n.
Proof.
intros Env p n[-> | [-> | ->]]Q;refine(YBK _ _ Env _ _ _ Q).
all:unfold QT.Yh;cbn[guestFn_decode_access_list guestFn_decode_authorizations guestFn_decode_blob_hashes body loop_obligations].
all:repeat first[exact Logic.I|split|eapply(Yadf _ _(strlit "lst") (strlit "i"));[exact Env|reflexivity|reflexivity|first[exact YadU|exact Yadb|exact Yadc]|] |eapply(Yadf _ _(strlit "slots") (strlit "j"));[exact Env|reflexivity|reflexivity|exact YadZ|]].
Qed.
End Qa3C.
Module QaM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QhR QaO.
Open Scope N_scope.
  Fixpoint prefix_target(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) :option(prog 64) :=if mark p then Some p else match p with|Dec k _ _ b|DecCall k _ _ _ b=>if existsb(fun x=>bool_decide(x=k))keys then None else prefix_target mark keys b|Seq a b=>if all_returns(fun _=>false)a&&forallb(fun x=>framed x a)keys then prefix_target mark keys b else None|_=>None end.
Definition YCe {F} keys(s t:state 64 F) :=forall k,List.In k keys ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma unshadowed {F} keys k(s t:state 64 F)v:existsb(fun x=>bool_decide(x=k))keys=false ->YCe keys s(set_var k v(set_locals(locals s)t)).
Proof.
intros K name H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst name;assert(In:existsb(fun x=>bool_decide(x=k))keys=true)by(apply existsb_exists;exists k;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
  Inductive caller_path {F} (mark:prog 64->bool) (target:prog 64) (u:state 64 F) :prog 64 ->state 64 F ->Prop:= |at_mark:mark target=true ->caller_path mark target u target u|after_dec k sh e b s v:mark(Dec k sh e b)=false ->eval s e=Some v ->sh=shape_of v ->caller_path mark target u b(set_var k v s) ->caller_path mark target u(Dec k sh e b)s|after_seq a b s mid:mark(Seq a b)=false ->evaluate(a,s)=(None,mid) ->caller_path mark target u b mid ->caller_path mark target u(Seq a b)s|after_bind k sh f args q s pc ls rt v mid:mark(DecCall k sh f args q)=false ->entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->shape_of v=sh ->shape_of v=rt ->caller_path mark target u q(set_var k v(set_locals(locals s)mid)) ->caller_path mark target u(DecCall k sh f args q)s.
Lemma Yhd {F} mark keys p target:prefix_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,caller_path mark target u p s/\ reached root start target u/\ YCe keys s u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption||reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YOe(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybf _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as ->_.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u&last&Path&Target&Slots&Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
Lemma checked_prefix {F} mark keys p target:prefix_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ YCe keys s u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
intros Q root start s t ret R E;destruct(Yhd _ _ _ _ Q _ _ _ _ _ R E)as(u&last&_&T&K&Run);exists u,last;auto.
Qed.
Lemma Yzj {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as ->_.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact Tail].
Qed.
Lemma YC9 {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v last,eval s e=Some v/\ shape_of v=sh/\ reached root start q(set_var k v s) /\ evaluate(q,set_var k v s)=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as ->_.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|exact Body].
Qed.
End QaM.
Module Qa3D.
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
Import QN QT Qe7.
Import Ast.
Import QdL Q9h Qa6.
Import option.
Import Qa0M Qa0e QfR QsC.
Import SourceSemantics Parameters.
Import Qa1 Qax.
Import GasLimit.
Import Qam Qa0M.
Definition YTw smaller(a b:word 64) :=if(if smaller:bool then w2n a<? w2n b else w2n b<? w2n a)then a else b.
Lemma Yadh {F} (smaller:bool) (s:state 64 F)a b:Ya s(strlit "a")a ->Ya s(strlit "b")b ->checks s(Yh(if smaller then guestFn_min else guestFn_max)) (fun _=>False) (fun v=>v=ValWord(YTw smaller a b)).
Proof.
intros A B;destruct smaller;unfold Yh,YTw;cbn[guestFn_min guestFn_max body];apply Ya81,Ya82.
all:try(intros w G nz;apply Ya85;intros v V;change(FLOOKUP(locals s) (strlit "a")=Some v)in V;rewrite A in V;injection V as<-).
all:try(intro G;apply Ya83,Ya85;intros v V;change(FLOOKUP(locals s) (strlit "b")=Some v)in V;rewrite B in V;injection V as<-).
all:cbn[eval]in G;rewrite A,B in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;match type of G with context[if ?c then _ else _]=>destruct c end;try reflexivity;try discriminate G;injection G as<-;contradiction.
Qed.
Definition Yadi smaller:=strlit(if smaller:bool then "min" else "max").
Lemma Yadj smaller:FLOOKUP Yi(Yadi smaller)=Some([(strlit "a",One);(strlit "b",One)],(Yh(if smaller then guestFn_min else guestFn_max),One)).
Proof. destruct smaller;vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yadk {F} smaller a b pc ls sh(s t:state 64 F)value:lookup_code Yi(Yadi smaller) [ValWord a;ValWord b]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->value=ValWord(YTw smaller a b).
Proof.
intros L E;unfold lookup_code in L;rewrite Yadj in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(Yadh smaller entry _ _ _ _ _ _ E).
- change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "b")=Some(ValWord b));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yadl smaller a b:w2n(YTw smaller a b)= (if smaller then N.min else N.max) (w2n a) (w2n b).
Proof. destruct smaller;unfold YTw;[destruct(N.ltb_spec(w2n a) (w2n b))|destruct(N.ltb_spec(w2n b) (w2n a))];lia. Qed.
Definition Yadm:exp 64:=panLang.Load One(increment(strlit "tx") (n2w 144)).
Lemma Yadn {F} (s t:state 64 F)limit regular state_gas requested value:code s=Yi ->eval s(Ybb(strlit "be")8)=Some(ValWord limit) ->eval s(Ybb(strlit "bo")0)=Some(ValWord regular) ->eval s(Ybb(strlit "bo")8)=Some(ValWord state_gas) ->eval s Yadm=Some(ValWord requested) ->w2n regular<=w2n limit ->w2n state_gas<=w2n limit ->evaluate(Yh guestFn_check_transaction,s)=(Some(panSem.Return value),t) ->N.min 16777216(w2n requested)+w2n regular<=w2n limit/\ w2n requested+w2n state_gas<=w2n limit.
Proof.
intros C Limit Reg State Req ROk SOk E;unfold Yh in E;cbn[guestFn_check_transaction body]in E.
Ltac peel E v V:=let u:=fresh "u" in let Body:=fresh "Body" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&V&Body&_);clear E;rename Body into E.
peel E x X;change(eval s(Ybb(strlit "be")8)=Some x)in X;rewrite Limit in X;injection X as<-.
peel E r R;peel E sg Sgas;peel E blob Bl;peel E gas G.
Ltac gas_difference V key limit H:=match type of V with eval ?st(Op Sub[Var Local ?var;?ld])=Some ?v=>assert(Loaded:eval st ld=Some(ValWord key))by exact H;assert(Block:eval st(Var Local var)=Some(ValWord limit))by(cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);let expr:=fresh in let ex:=fresh in remember ld as expr in Loaded,V;remember(Var Local var:exp 64)as ex in Block,V;cbn[eval extra.OPT_MMAP]in V;rewrite Loaded,Block in V;change(Some(ValWord(limit-key)%w)=Some v)in V;injection V as<-;clear Loaded Block end.
gas_difference R regular limit Reg;gas_difference Sgas state_gas limit State.
assert(Arg:eval s Yadm=Some gas).
{ unfold Yadm,increment in G|-*;cbn[eval extra.OPT_MMAP set_var set_locals locals]in G|-*;rewrite !FLOOKUP_UPDATE in G;exact G. }
rewrite Req in Arg;injection Arg as<-.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&capped&z&final&Args&Look&Call&Body&_).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite C in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(Yadk true(n2w 16777216)requested _ _ _ st z capped Look Call)as ->end.
destruct(YOc _ _ _ _ _ _ _ Body)as(Regular&Continue).
destruct(YOc _ _ _ _ _ _ _ Continue)as(Storage&_).
Ltac budget_comparison H:=let Bound:=fresh "Bound" in destruct(YPz _ _ _ H)as(? & ? &Left&Right&Bound);cbn[eval set_var set_locals locals]in Left,Right;repeat rewrite FLOOKUP_UPDATE in Left,Right;cbn in Left,Right;injection Left as<-;injection Right as<-.
budget_comparison Regular;budget_comparison Storage.
rewrite Yadl in*.
rewrite word_sub_w2n in*by(apply WORD_LS;assumption).
change(w2n(n2w 16777216:word 64))with 16777216 in*;lia.
Qed.
End Qa3D.
Module Qa3E.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qa3D QU QN QT.
Open Scope N_scope.
Fixpoint bindings_named(key:mlstring) (p:prog 64) :list(mlstring*list(exp 64)) :=match p with|Seq a b|If _ a b=>bindings_named key a++bindings_named key b|Dec _ _ _ b|While _ b=>bindings_named key b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>bindings_named key b|DecCall k _ f es b=>if decide(k=key)then(f,es)::bindings_named key b else bindings_named key b|_=>[]end.
Definition Yado:list(exp 64) := [Op Sub[Var Local(strlit "used_before_refund");Var Local(strlit "tx_state_gas_nat")];RField 2(Var Local(strlit "intrinsic"))].
  Inductive gas_rows {F} :N ->N ->N ->N ->Prop:= |no_charges:gas_rows 0 0 0 0|add_charge(s t:state 64 F)before state_gas floor args p ls sh charged gross work regular storage:Ya s(strlit "used_before_refund")before ->Ya s(strlit "tx_state_gas_nat")state_gas ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->extra.OPT_MMAP(eval s)Yado=Some args ->lookup_code Yi(strlit "max")args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord charged)),t) ->gas_rows gross work regular storage ->gas_rows(w2n before+gross) ((w2n before-w2n state_gas)+work) (w2n charged+regular) (w2n state_gas+storage).
End Qa3E.
Module Qde.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qam QaI Qa6 QeR Qa3D Qa3E QZ Qaj QcZ.
Open Scope N_scope.
Definition accumulate offset key:=Store(YfH(strlit "bo")offset) (Op Add[Ybb(strlit "bo")offset;Var Local key]).
Definition Yadp tail:=DecCall(strlit "tx_regular_gas")One(strlit "max")Yado(Seq(accumulate 0(strlit "tx_regular_gas")) (Seq(accumulate 8(strlit "tx_state_gas_nat"))tail)).
Fixpoint find_binding(key:mlstring) (p:prog 64) :option(prog 64) :=match p with|DecCall k _ _ _ b=>if decide(k=key)then Some p else find_binding key b|Dec _ _ _ b|Seq _ b=>find_binding key b|_=>None end.
Definition Yadq:=find_binding(strlit "tx_regular_gas").
Definition charge_tail:prog 64:=match Yadq(Yh guestFn_process_transaction)with|Some(DecCall _ _ _ _(Seq _(Seq _ tail)))=>tail|_=>Skip end.
Lemma Yadr {F} (s t:state 64 F)bo offset key delta:FLOOKUP(globals s) (strlit "bo")=Some(ValWord bo) ->Ya s key delta ->evaluate(accumulate offset key,s)=(None,t) ->exists old,Yl s bo offset=panSem.Word old/\ Yl t bo offset=panSem.Word(old+delta)%w/\ (forall x,x<>(bo+n2w offset)%w ->memory t x=memory s x).
Proof.
intros Bo D E;pose proof(YdJ _ _ _ offset Bo)as P.
destruct(Yuq _ _ _ _ E)as(v&V).
destruct(YBt _ _ _ _ V)as(a&b&A&B& ->).
change(FLOOKUP(locals s)key=Some(ValWord b))in B;rewrite D in B;injection B as<-.
exists a;split;[exact(YmF _ _ _ _ P A)|exact(proj2(YbQ _ _ _ _ _ _ P V E))].
Qed.
Lemma Yads {F} : @Y4n F(strlit "max").
Proof. eapply(Ya8j no_reads);[exact(Yadj false)|apply YhH|reflexivity]. Qed.
  End Qde.
Module Qdc.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU Qa3D QT QN QJ Qde.
Open Scope N_scope.
Definition loc k:exp 64:=Var Local(strlit k).
Definition sub x y:exp 64:=Op Sub[x;y].
Definition split_launch tail:=Dec(strlit "execution_gas")One(sub(loc "gas") (loc "intrinsic_gas")) (Dec(strlit "regular_budget")One(sub(Const(n2w 16777216)) (RField 0(loc "intrinsic"))) (DecCall(strlit "mgas")One(strlit "min") [loc "regular_budget";loc "execution_gas"] (Dec(strlit "reservoir")One(sub(loc "execution_gas") (loc "mgas"))tail))).
Definition launch_tail:=match find_binding(strlit "mgas") (Yh guestFn_process_transaction)with|Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail|_=>Skip end.
Fixpoint declaration_named(key:mlstring) (p:prog 64) :option(prog 64) :=match p with Dec k _ _ b=>if decide(k=key)then Some p else declaration_named key b|DecCall _ _ _ _ b|Seq _ b=>declaration_named key b|_=>None end.
Lemma Yadt {F} (s:state 64 F)a b:Ya s(strlit "a")a ->Ya s(strlit "b")b ->evaluate(Yh guestFn_min,s)=(Some(panSem.Return(ValWord(YTw true a b))),empty_locals s).
Proof.
intros A B;unfold Yh;cbn[guestFn_min body].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n;unfold YTw.
destruct(w2n a<? w2n b);cbn;rewrite ?A,?B;reflexivity.
Qed.
Definition Yadu(gas intrinsic regular:word 64) :=YTw true(n2w 16777216-regular)%w(gas-intrinsic)%w.
Definition Yadv(gas intrinsic regular:word 64) := ((gas-intrinsic)-Yadu gas intrinsic regular)%w.
Lemma Yadw gas intrinsic regular:w2n intrinsic<=w2n gas ->w2n regular<=16777216 ->w2n(Yadu gas intrinsic regular)=N.min(16777216-w2n regular) (w2n gas-w2n intrinsic) /\ w2n(Yadu gas intrinsic regular)+w2n(Yadv gas intrinsic regular)+w2n intrinsic=w2n gas.
Proof.
intros Paid Cap;assert(E:w2n(gas-intrinsic)%w=w2n gas-w2n intrinsic)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(B:w2n(n2w 16777216-regular)%w=16777216-w2n regular).
{ rewrite word_sub_w2n by(apply WORD_LS;exact Cap);reflexivity. }
assert(M:w2n(Yadu gas intrinsic regular)=N.min(16777216-w2n regular) (w2n gas-w2n intrinsic))by(unfold Yadu;rewrite Yadl,B,E;reflexivity).
split;[exact M|];unfold Yadv;rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
  Theorem reached_split {F} (s:state 64 F)tail gas intrinsic regular:code s=Yi ->clock s<>0 ->Ya s(strlit "gas")gas ->Ya s(strlit "intrinsic_gas")intrinsic ->eval s(RField 0(loc "intrinsic"))=Some(ValWord regular) ->exists u,reached(split_launch tail)s tail u/\ Ya u(strlit "mgas") (Yadu gas intrinsic regular) /\ Ya u(strlit "reservoir") (Yadv gas intrinsic regular).
Proof.
intros C Clock G I Reg.
set(exec:=(gas-intrinsic)%w).
set(budget:=(n2w 16777216-regular)%w).
set(s1:=set_var(strlit "execution_gas") (ValWord exec)s).
set(s2:=set_var(strlit "regular_budget") (ValWord budget)s1).
set(ls:=FEMPTY|+ (strlit "a",ValWord budget) |+ (strlit "b",ValWord exec)).
set(entry:=set_locals ls(dec_clock s2)).
set(s3:=set_var(strlit "mgas") (ValWord(Yadu gas intrinsic regular)) (set_locals(locals s2) (empty_locals entry))).
set(s4:=set_var(strlit "reservoir") (ValWord(Yadv gas intrinsic regular))s3).
assert(Exec:eval s(sub(loc "gas") (loc "intrinsic_gas"))=Some(ValWord exec))by(cbn[sub loc eval extra.OPT_MMAP];rewrite G,I;reflexivity).
assert(R:eval s1(RField 0(loc "intrinsic"))=Some(ValWord regular)).
{ unfold loc,s1;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Reg. }
assert(Budget:eval s1(sub(Const(n2w 16777216)) (RField 0(loc "intrinsic")))=Some(ValWord budget)).
{ remember(RField 0(loc "intrinsic"))as e in R|-*;cbn[sub eval extra.OPT_MMAP];rewrite R;reflexivity. }
assert(Args:extra.OPT_MMAP(eval s2) [loc "regular_budget";loc "execution_gas"]=Some[ValWord budget;ValWord exec])by(unfold s2,s1,loc;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Call:entry_call s2(strlit "min") [loc "regular_budget";loc "execution_gas"] (Yh guestFn_min)ls One).
{ exists[ValWord budget;ValWord exec];split;[exact Args|];split;[|exact Clock].
unfold lookup_code;change(code s2)with(code s);change(strlit "min")with(Yadi true);rewrite C,(Yadj true);match goal with|-context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite Yes end;reflexivity. }
assert(Run:evaluate(Yh guestFn_min,entry)= (Some(panSem.Return(ValWord(Yadu gas intrinsic regular))),empty_locals entry)).
{ apply Yadt;unfold Ya,entry,ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Bank:eval s3(sub(loc "execution_gas") (loc "mgas"))=Some(ValWord(Yadv gas intrinsic regular)))by(unfold s3,s2,s1;cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
exists s4;split.
- unfold split_launch;eapply reached_child;[|exact(dec_run _ _ _ tail s3 _ Bank eq_refl)].
eapply reached_child;[|exact(continuation_run _ _ _ _ _ s2 _ ls _ _ _ Call Run eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ s1 _ Budget eq_refl)].
eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ s _ Exec eq_refl)].
- unfold Ya,s4,s3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qdc.
Module QbL.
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
Import QT QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qam Qa6.
Local Opaque evaluate.
Import Qaj Qa2P Qa2S.
Inductive local_info:=Typed(sh:shape) |ExactWord(w:word 64) |EitherWord(a b:word 64).
Definition Yadx(i:local_info) (value:v 64) :=match i with|Typed sh=>shape_of value=sh|ExactWord w=>value=ValWord w|EitherWord a b=>value=ValWord a \/value=ValWord b end.
Definition Yady {F} (s:state 64 F) (env:fmap mlstring local_info) :=forall key i,FLOOKUP env key=Some i ->exists value,FLOOKUP(locals s)key=Some value/\ Yadx i value.
Lemma Yadz {F} (s t:state 64 F)env key v i:Yady s env ->Yadx i v ->Yady(set_var key v(set_locals(locals s)t)) (env|+ (key,i)).
Proof.
intros Old I k j;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[->|diff];[intros[= <-];eauto|apply Old].
Qed.
Lemma Yae0 {F} key sh f args p(s t:state 64 F)out:evaluate(DecCall key sh f args p,s)=(Some(panSem.Return out),t) ->exists v(mid last:state 64 F),shape_of v=sh/\ code mid=code s/\ evaluate(p,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return out),last) /\ Yx last=Yx t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]mid]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[Shape _];apply bool_decide_spec in Shape.
destruct(evaluate(p,_))as[r last]eqn:R;intros[= -> <-];do 3 eexists;split;[exact Shape|split;[exact(evaluate_code_invariant _ _ _ _ B)|split;[exact R|reflexivity]]].
Qed.
Definition Yae1 {F} (rest:prog 64) (s t:state 64 F)out:=exists(entry last:state 64 F)access vz mem delta,code entry=code s/\ (access=n2w 100 \/access=n2w 3000) /\ Ya entry(strlit "access_cost")access/\ Ya entry(strlit "vz")vz/\ FLOOKUP(locals entry) (strlit "x")=Some(panSem.RStruct[ValWord mem;ValWord delta]) /\ evaluate(YaTG rest,entry)=(Some(panSem.Return out),last) /\ Yx last=Yx t.
Definition Yae2 {F} (env:fmap mlstring local_info)p rest:=forall(s t:state 64 F)out,Yady s env ->evaluate(p,s)=(Some(panSem.Return out),t) ->Yae1 rest s t out.
Lemma Yae3 {F} (s t u z:state 64 F)rest out:code u=code s ->Yx t=Yx z ->Yae1 rest u t out ->Yae1 rest s z out.
Proof.
intros C Eq(entry&last&a&vz&m&d&Ce&Facts).
exists entry,last,a,vz,m,d;rewrite<-C,<-Eq;auto.
Qed.
Lemma Yae4 {F} env key sh f args q rest: @Yae2 F(env|+ (key,Typed sh))q rest -> @Yae2 F env(DecCall key sh f args q)rest.
Proof.
intros IH s t out M Run;destruct(Yae0 _ _ _ _ _ _ _ _ Run)as(v&mid&last&shape&C&Next&Data).
eapply(Yae3 s last _ t rest out);[exact C|exact Data|].
exact(IH _ _ _(Yadz s mid env key v(Typed sh)M shape)Next).
Qed.
Lemma Yae5 {F} env key sh e q rest i: (forall(s:state 64 F)v,eval s e=Some v ->shape_of v=sh ->Yadx i v) -> @Yae2 F(env|+ (key,i))q rest -> @Yae2 F env(Dec key sh e q)rest.
Proof.
intros info IH s t out M Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate Run].
destruct(evaluate(q,_))as[r u]eqn:Next;injection Run as -> <-.
eapply(Yae3 s u _ _ rest out);[reflexivity|reflexivity|].
exact(IH _ _ _(Yadz s s env key v i M(info s v V(eq_sym Shape)))Next).
Qed.
Lemma Yae6 {F} env g tag arg q rest: @Yae2 F env q rest -> @Yae2 F env(Seq(If g(Raise tag arg)panLang.Skip)q)rest.
Proof.
intros IH s t out M Run;destruct(YOc _ _ _ _ _ _ _ Run)as[_ Tail];exact(IH s t out M Tail).
Qed.
Lemma Yae7 {F} env key g a b q rest:FLOOKUP env key=Some(ExactWord a) -> @Yae2 F(env|+ (key,EitherWord a b))q rest -> @Yae2 F env(Seq(If g(Assign Local key(panLang.Const b))panLang.Skip)q)rest.
Proof.
intros Known IH s t out M Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[v]| | ]|];try discriminate Run.
destruct(bool_decide _)eqn:Z;cbn[negb]in Run.
- rewrite(evaluate_eqn panLang.Skip)in Run;apply(IH s t out);[|exact Run].
intros k j;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|diff];[|apply M].
intros[= <-];destruct(M _ _ Known)as(x&K& ->);exists(ValWord a);split;auto;left;reflexivity.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _);try discriminate Run.
exact(IH _ t out(Yadz s s env key(ValWord b) (EitherWord a b)M(or_intror eq_refl))Run).
Qed.
Lemma YfD(x:v 64) :shape_of x=One ->exists w,x=ValWord w.
Proof. destruct x as[[w]| | ];cbn[shape_of];try discriminate;intros _;exists w;reflexivity. Qed.
Lemma YIh(x:v 64) :shape_of x=Comb[One;One] ->exists a b,x=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct x as[w|xs|nm fs];try discriminate;destruct xs as[|a[|b[|c rest]]];try discriminate.
cbn[shape_of list.MAP];intros[=A B];destruct(YfD _ A)as[u ->],(YfD _ B)as[v ->];eauto.
Qed.
Lemma Yae8 {F} env rest:FLOOKUP env(strlit "access_cost")=Some(EitherWord(n2w 100) (n2w 3000)) ->FLOOKUP env(strlit "vz")=Some(Typed One) ->FLOOKUP env(strlit "x")=Some(Typed(Comb[One;One])) -> @Yae2 F env(YaTG rest)rest.
Proof.
intros A V X s t out M Run;destruct(M _ _ A)as(access&L&RA),(M _ _ V)as(vz&K&SV),(M _ _ X)as(pair&P&SP).
destruct(YfD _ SV)as[w ->],(YIh _ SP)as(m&d& ->).
destruct RA as[->| ->];[exists s,t,(n2w 100),w,m,d|exists s,t,(n2w 3000),w,m,d];repeat split;auto.
Qed.
Ltac check_fee_path:=lazymatch goal with| |- @Yae2 _ _(Dec(strlit "transfer_cost")_ _ _)_=>apply Yae8;vm_compute;reflexivity| |- @Yae2 _ _(Dec _ _(panLang.Const ?w)_)_=>eapply Yae5 with(i:=ExactWord w);[intros ? ? [= <-]_;reflexivity|check_fee_path] | |- @Yae2 _ _(Dec _ ?sh _ _)_=>eapply Yae5 with(i:=Typed sh);[intros ? ? _ H;exact H|check_fee_path] | |- @Yae2 _ _(DecCall _ _ _ _ _)_=>apply Yae4;check_fee_path| |- @Yae2 _ _(Seq(If _(Raise _ _)_)_)_=>apply Yae6;check_fee_path| |- @Yae2 _ _(Seq(If _(Assign _ _ _)_)_)_=>apply Yae7 with(a:=n2w 100);[vm_compute;reflexivity|check_fee_path]end.
End QbL.
Module Qwv.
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
Import QT QN QU Qa1 Qam Qj4 QbL Qet QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Lemma Yae9 {F} (s t:state 64 F)a b pc ls sh v:code s=Yi ->lookup_code(code s) (strlit "add_sat") [ValWord a;b]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n a<=w2n w.
Proof.
intros C L Run.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eapply YaL1;[|exact Run];unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord a)) |+ (strlit "b",b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YaeA:prog 64:=If(Cmp NotEqual(RField 1(Var Local(strlit "dc"))) (Const(n2w 0))) (Assign Local(strlit "cost") (Const(n2w 18446744073709551615))) (Call(Some(Some(Local,strlit "cost"),None)) (strlit "add_sat") [Var Local(strlit "cost");RField 0(Var Local(strlit "dc"))]).
Definition YaeB rest:=DecCall(strlit "cost")One(strlit "add_sat") [log_base_expr;RField 0(Var Local(strlit "x"))] (Seq YaeA(Seq(Call(Some(None,None)) (strlit "charge_gas") [Var Local(strlit "cost")])rest)).
Definition YaeC:=match Yh guestFn_op_log with|DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ rest))))))))=>rest|_=>panLang.Skip end.
Lemma YaeD {F} (s t:state 64 F)ret:evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->exists ev before,FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord before) /\ Yl s ev 64=panSem.Word before.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&Read&_).
change(eval s(Ybb(strlit "ev")64)=Some v)in Read.
destruct(FLOOKUP(globals s) (strlit "ev"))as[[[ev]| | ]|]eqn:G;try solve[cbn[Ybb YfH eval extra.OPT_MMAP]in Read;rewrite G in Read;discriminate Read].
exists ev;pose proof(YdJ s _ ev 64 G)as A.
unfold Ybb in Read;cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(memory s(ev+n2w 64)%w)as[before]eqn:B;exists before;split;[reflexivity|split;[|exact B]].
unfold Ybb;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite B;reflexivity|contradiction].
Qed.
End Qwv.
Module QlV.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC.
Definition YaeE key:=panLang.Load One(QU.increment key(n2w 128)):exp 64.
Lemma YaeF {F} (s:state 64 F)key msg:Ya s key msg ->eval s(Cmp Lower(Const(n2w 1024)) (YaeE key))=Some(ValWord(n2w 0)) ->exists depth,Yl s msg 128=panSem.Word depth/\ w2n depth<=1024.
Proof.
intros K G;destruct(YPz _ _ _ G)as(c&depth& [= <-] &Read&Bound).
exists depth;split;[exact(YmF _ _ _ _(QU.Ybg s _ _ _ K)Read)|exact Bound].
Qed.
Definition YgM:=match Yh guestFn_start_child with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YaeG:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
End QlV.
Module QkB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qax QaA QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1 QfR Qar QcG.
Lemma YaeH {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCq eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,lookup_code(code s)f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
match type of E with context[evaluate(YaCq _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCq _ _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;eapply YaCr;[exact H|exact I].
Qed.
Lemma YM2 {F} key(s t:state 64 F)v:evaluate(panLang.Return(Var Local key),s)=(Some(panSem.Return v),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _);[destruct(_<=?_)|];intros H;try discriminate H;injection H as _<-;reflexivity. Qed.
Lemma YaeI {F} (s:state 64 F)hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->YaUS s(Yh guestFn__decode_witness_node_mpt)fp.
Proof.
intros M P O v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply YM2 in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(YaUU entry hp fp sp M P O _ _ Run)end.
Qed.
Lemma YaeJ {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->exists hp',YaI t hp' fp sp/\ YbA hp' fp sp.
Proof.
intros M Ptr Ord E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(YaeI entry hp fp sp M Ptr Ord _ _ Run)as(hp' &sp' &Pp&Op)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdA _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCt _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YM2 in Finish;subst endst.
exists hp';split.
- change(YaI done0 hp' fp sp);destruct Pp as(H&P&_);unfold YaI;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- destruct Op as(Base&Limit&_&_&_&Ah&_);destruct Ord as(_&_&Low&Order&Hi&_&Af&As).
destruct Pp as(_&_);unfold YbA in*;repeat split;assumption||tauto.
Qed.
End QkB.
Module QB5.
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
Import QT QN QU Qa1 Qam Qj4 QbL Qet QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QaN QaI Qmk QxU QeR QkB Qao Qa6.
Definition YaeK:=match Yh guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Fixpoint after_stores(n:nat) (p:prog 64) :=match n,p with S k,Seq(Store _ _)q=>after_stores k q|_,_=>p end.
Definition YaeL:=after_stores 13 YaeK.
Definition message_slot off:=QU.increment(strlit "m") (n2w off).
Definition YaeM:=match YaeL with Seq _(Seq _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition YaeN(m addr:word 64) (offsets:list N):=forall k,List.In k offsets ->addr<>(m+n2w k)%w.
Lemma local_store_frame {F} (s t:state 64 F)m key val off:Ya s(strlit "m")m ->Ya s key val ->evaluate(Store(message_slot off) (Var Local key),s)=(None,t) ->locals t=locals s/\ Yl t m off=panSem.Word val/\ forall a,a<>(m+n2w off)%w ->memory t a=memory s a.
Proof.
intros M V E;destruct(Ybm _ _ _ _ E)as(Loc&_).
split;[exact Loc|];exact(proj2(YbQ s t(message_slot off) (Var Local key)_ val(Ybg s _ _ _ M)V E)).
Qed.
Lemma YaeO {F} (s t:state 64 F)m stat disable ret:Ya s(strlit "m")m ->Ya s(strlit "stat")stat ->Ya s(strlit "disable_pre")disable ->evaluate(YaeM,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\ forall a,YaeN m a[144;152;160;168] ->memory t a=memory s a.
Proof.
intros M S D E.
destruct(YcV _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(local_store_frame _ _ _ _ _ 144 M S Put)as(Lu&_&U).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Put1&Tail1).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact M).
pose proof(YaXL _ _ _ _ _(Ybg u _ _(n2w 152)Mu)Put1)as V.
destruct(Ybm _ _ _ _ Put1)as(Lv&_).
destruct(YcV _ _ _ _ _ _ Tail1)as(w&Put2&Tail2).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact Mu).
pose proof(YaXL _ _ _ _ _(Ybg v _ _(n2w 160)Mv)Put2)as W.
destruct(Ybm _ _ _ _ Put2)as(Lw&_).
destruct(YcV _ _ _ _ _ _ Tail2)as(z&Put3&End).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Dw:Ya w(strlit "disable_pre")disable)by(unfold Ya;rewrite Lw,Lv,Lu;exact D).
destruct(local_store_frame _ _ _ _ _ 168 Mw Dw Put3)as(Lz&_&Z).
pose proof(YuE _ _ _ _ End)as R;change(FLOOKUP(locals z) (strlit "m")=Some ret)in R;rewrite Lz,Mw in R;injection R as<-.
apply YM2 in End;subst t;split;[reflexivity|];intros a P.
change(memory z a=memory s a);rewrite Z,W,V,U by(apply P;cbn;auto);reflexivity.
Qed.
Lemma YaeP {F} (s t:state 64 F)m parent transfer static disable ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Ya s(strlit "transfer")transfer ->Ya s(strlit "is_static")static ->Ya s(strlit "disable_pre")disable ->evaluate(YaeL,s)=(Some(panSem.Return ret),t) ->exists d,Yl s parent 128=panSem.Word d/\ ret=ValWord m/\ Yl t m 128=panSem.Word(d+n2w 1)%w/\Yl t m 136=panSem.Word transfer/\ forall a,YaeN m a[128;136;144;152;160;168] ->memory t a=memory s a.
Proof.
intros M P T S D E.
destruct(YcV _ _ _ _ _ _ E)as(u&Write&Tail).
destruct(Yuq _ _ _ _ Write)as(val&V).
destruct(YBt _ _ _ _ V)as(d&one&Read& [= <-] & ->).
pose proof(YmF _ _ _ _(Ybg s _ _(n2w 128)P)Read)as Old.
destruct(YbQ _ _ _ _ _ _(Ybg s _ _(n2w 128)M)V Write)as(_&New&Other).
destruct(Ybm _ _ _ _ Write)as(Lu&_).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact M).
assert(Tu:Ya u(strlit "transfer")transfer)by(unfold Ya;rewrite Lu;exact T).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Put&Tail1).
destruct(local_store_frame _ _ _ _ _ 136 Mu Tu Put)as(Lv&Sent&Vfr).
destruct(returned_decl _ _ _ _ _ _ _ Tail1)as(st&last&Init&Body& ->).
change(FLOOKUP(locals v) (strlit "is_static")=Some st)in Init;rewrite Lv,Lu,S in Init;injection Init as<-.
set(entry:=set_var(strlit "stat") (ValWord static)v)in*.
assert(Me:Ya entry(strlit "m")m/\ Ya entry(strlit "stat")static/\ Ya entry(strlit "disable_pre")disable)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv,Lu;repeat split;assumption||reflexivity).
destruct Me as(Me&Se&De).
assert(Result:exists k(z:state 64 F),Ya z(strlit "m")m/\ Ya z(strlit "stat")k/\ Ya z(strlit "disable_pre")disable/\ memory z=memory v/\ evaluate(YaeM,z)=(Some(panSem.Return ret),last)).
{ rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval entry _)as[[[flag]| | ]|]in Body;try discriminate Body;destruct(negb _)in Body.
- rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body;destruct(is_valid_value _ _ _ _)in Body;[|discriminate Body].
exists(n2w 1),(set_var(strlit "stat") (ValWord(n2w 1))entry);repeat split;try exact Body;try reflexivity;unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Body;exists static,entry;repeat split;assumption||reflexivity. }
destruct Result as(k&z&Mz&Kz&Dz&Mem&B).
destruct(YaeO _ _ _ _ _ _ Mz Kz Dz B)as(Ret&Frame).
exists d;split;[exact Old|split;[exact Ret|]];split.
- change(memory last(m+n2w 128)%w=panSem.Word(d+n2w 1)%w);rewrite Frame,Mem,Vfr;[exact New|frame_offsets|intros i[<-|[<-|[<-|[<-|[]]]]];frame_offsets].
- split;[|intros a Free].
+change(memory last(m+n2w 136)%w=panSem.Word transfer);rewrite Frame,Mem;[exact Sent|intros i In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets].
+change(memory last a=memory s a);rewrite Frame,Mem,Vfr,Other;try reflexivity;try(apply Free;cbn;auto 8).
intros i InTail;apply Free;right;right;exact InTail.
Qed.
Lemma YaeQ {F} (s t:state 64 F)m parent transfer static disable ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Ya s(strlit "transfer")transfer ->Ya s(strlit "is_static")static ->Ya s(strlit "disable_pre")disable ->evaluate(YaeL,s)=(Some(panSem.Return ret),t) ->exists d,Yl s parent 128=panSem.Word d/\ ret=ValWord m/\ Yl t m 128=panSem.Word(d+n2w 1)%w/\ forall a,YaeN m a[128;136;144;152;160;168] ->memory t a=memory s a.
Proof.
intros M P T S D E;destruct(YaeP s t m parent transfer static disable ret M P T S D E)as(d&Old&Ret&Depth&_&Rest);exists d;auto.
Qed.
End QB5.
Module Qa5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qdc QB5 QZ Qa6 QU Qam QJ.
Open Scope N_scope.
Definition YaeR:=map strlit["mgas";"reservoir"].
Definition YaeS(p:prog 64) :=match p with Seq(Store(Op Add[Var Local base;Const off]) (Var Local k))_=>bool_decide(base=strlit "m") && (w2n off=?40) &&bool_decide(k=strlit "mgas") |_=>false end.
Definition YaeT tail:=Seq(Store(message_slot 40) (loc "mgas")) (Seq(Store(message_slot 48) (loc "reservoir"))tail).
Definition YaeU:=match prefix_target YaeS YaeR launch_tail with|Some(Seq _(Seq _ tail))=>tail|_=>Skip end.
Lemma YaeV {F} (s:state 64 F)key off rhs t:evaluate(Store(increment key off)rhs,s)=(None,t) ->exists m,Ya s key m.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body increment eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s)key)as[[[m]|vs|tag vs]|]eqn:V;try discriminate.
intros;exists m;exact V.
Qed.
Example launch_to_stores_with_gas:prefix_target YaeS(YaeR++[strlit "gas"])launch_tail=Some(YaeT YaeU).
Proof. reflexivity. Qed.
Theorem YaeW {F} root(start s t:state 64 F)reg bank ret:reached root start launch_tail s ->Ya s(strlit "mgas")reg ->Ya s(strlit "reservoir")bank ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)m,reached root start YaeU u/\ FLOOKUP(locals u)(strlit "gas")=FLOOKUP(locals s)(strlit "gas") /\ Ya u(strlit "m")m/\ Yl u m 40=panSem.Word reg/\ Yl u m 48=panSem.Word bank/\ evaluate(YaeU,u)=(Some(panSem.Return ret),last).
Proof.
intros R Reg Bank E;destruct(checked_prefix _ _ _ _ launch_to_stores_with_gas _ _ _ _ _ R E)as(v&last&Reach&Slots&Run).
destruct(YcV _ _ _ _ _ _ Run)as(x&First&More).
destruct(YcV _ _ _ _ _ _ More)as(u&Second&End).
destruct(YaeV _ _ _ _ _ First)as(m&M).
assert(G:Ya v(strlit "mgas")reg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Reg).
assert(B:Ya v(strlit "reservoir")bank)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Bank).
destruct(local_store_frame _ _ _ _ _ _ M G First)as(L&Gas&_).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite L;exact M).
assert(Bx:Ya x(strlit "reservoir")bank)by(unfold Ya;rewrite L;exact B).
destruct(local_store_frame _ _ _ _ _ _ Mx Bx Second)as(L' &Reservoir&Other).
assert(D:(m+n2w 40)%w<>(m+n2w 48)%w)by(intro Eq;apply(proj1(YdC m 40 48 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
exists u,last,m;split.
- eapply reached_child;[eapply reached_child;[exact Reach|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- split;[rewrite L',L;exact(Slots _(or_intror(or_intror(or_introl eq_refl))))|].
split;[unfold Ya;rewrite L';exact Mx|];split;[unfold Yl;rewrite Other by exact D;exact Gas|auto].
Qed.
Theorem YaeX {F} root(start s t:state 64 F)reg bank ret:reached root start launch_tail s ->Ya s(strlit "mgas")reg ->Ya s(strlit "reservoir")bank ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)m,reached root start YaeU u/\ Ya u(strlit "m")m/\ Yl u m 40=panSem.Word reg/\ Yl u m 48=panSem.Word bank/\ evaluate(YaeU,u)=(Some(panSem.Return ret),last).
Proof.
intros R G B E;destruct(YaeW _ _ _ _ _ _ _ R G B E)as(u&last&m&Site&_&Ptr&Reg&Bank&End_).
exists u,last,m;auto.
Qed.
Import Qax Qde QN QT.
Definition YnP(p:prog 64) :=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "process_message_call") |_=>false end.
Definition Yd4:=match find_binding(strlit "out")YaeU with|Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YcQ:=DecCall(strlit "out")One(strlit "process_message_call") [loc "m"]Yd4.
Example constructed_message_call:prefix_target YnP[strlit "m"]YaeU=Some YcQ.
Proof. reflexivity. Qed.
Lemma YlT {F} root(s:state 64 F)p t:reached root s p t ->code t=code s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;first[eapply evaluate_code_invariant;eassumption|match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(evaluate_code_invariant _ _ _ _ E)end].
Qed.
Theorem YaeY {F} (s t:state 64 F)reg bank ret:code s=Yi ->Ya s(strlit "mgas")reg ->Ya s(strlit "reservoir")bank ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists(funded caller entry done_:state 64 F)m out,reached launch_tail s YaeU funded/\ Yl funded m 40=panSem.Word reg/\ Yl funded m 48=panSem.Word bank/\ reached YaeU funded YcQ caller/\ Ya caller(strlit "m")m/\ Ya entry(strlit "msg")m/\ memory entry=memory caller/\ evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return out),done_).
Proof.
Local Opaque launch_tail YaeU YcQ Yi.
intros C G B Run.
destruct(YaeX _ _ _ _ _ _ _(reached_root _ s)G B Run)as(funded&last&m&R&M&Gas&Bank&More).
destruct(checked_prefix _ _ _ _ constructed_message_call _ _ _ _ _(reached_root _ funded)More)as(caller&last' &Reach&Slots&Bind).
assert(Mc:Ya caller(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&out&z&rest&Args&L&Call&_).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Mc in Args;injection Args as<-.
rewrite(YlT _ _ _ _ Reach),(YlT _ _ _ _ R),C in L.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
Local Opaque guestFn_process_message_call Yh evaluate.
unfold lookup_code in L. rewrite Fn in L. destruct(_&&_)%bool in L;[|discriminate L]. injection L as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>exists funded,caller,st,z,m,out end.
split;[exact R|];split;[exact Gas|];split;[exact Bank|];split;[exact Reach|];split;[exact Mc|].
split;[reflexivity|split;[reflexivity|exact Call]].
Qed.
End Qa5.
Module Q8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhR Qa3D Qaj QcZ Qsd Qbr.
Open Scope N_scope.
Lemma YaeZ {F} : @Y4n F(strlit "validate_transaction").
Proof.
set(env:=fold_left YaEv(map strlit["u256_fits_word";"validate_transaction"])YaMl).
assert(Base:@read_env F YaMl)by(exact(Ypn YaEv(@read_env F) (@YaEw F)_ _(@YhH F))).
assert(Env:@read_env F env)by(exact(Ypn YaEv(@read_env F) (@YaEw F)_ _ Base)).
apply Env;vm_compute;reflexivity.
Qed.
End Q8X.
Module Qaf.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QfI QJ QT QN.
Open Scope N_scope.
Section Effects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition Yaea p:=forall s t r,reached root start p s ->evaluate(p,s)=(r,t) ->memory t addr=memory s addr.
Definition cell_calls allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->lookup_code Yi f vs=Some(p,(ls,rt)) ->Yaea p.
Hypothesis Code:code start=Yi.
Lemma YJ p s:reached root start p s ->code s=Yi.
Proof.
intros R;induction R;[exact Code|];rewrite<-IHR;destruct H;try reflexivity;first[eapply evaluate_code_invariant;eassumption|match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(evaluate_code_invariant _ _ _ _ E)end].
Qed.
Lemma cell_loop g b:Yaea b ->Yaea(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(eq_trans(IH(clock u)ltac:(lia)u eq_refl t r _ E)D);eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Fixpoint effect_body(special:prog 64->bool) (writes:exp 64->exp 64->bool) (allow:mlstring->bool) (p:prog 64) :=if special p then true else match p with|Skip|Assign _ _ _|Primitive _ _ _|Raise _ _|panLang.Return _=>true|Store a e=>writes a e|Seq a b|If _ a b=>effect_body special writes allow a&&effect_body special writes allow b|While _ b|Dec _ _ _ b=>effect_body special writes allow b|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f|DecCall _ _ f _ b=>allow f&&effect_body special writes allow b|_=>false end.
Lemma Yaeb special writes allow:cell_calls allow -> (forall p,special p=true ->Yaea p) -> (forall a e,writes a e=true ->Yaea(Store a e)) ->forall p,effect_body special writes allow p=true ->Yaea p.
Proof.
intros Env Special Stores p;induction p;cbn[effect_body];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply cell_loop,IHp,Q|exact(Stores _ _ Q)].
all:intros st t r R E;pose proof(YJ _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B).
- destruct v;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as<- <-;exact D|];rewrite(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E);exact D.
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E)|exact(IHp2 B _ _ _ BR E)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:pose proof(Env _ _ _ _ _ Q L _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact D.
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
pose proof(Env _ _ _ _ _ A L _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(eq_trans(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body)D).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;reflexivity];destruct(_&&_)%bool;injection E as<- <-;reflexivity.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;reflexivity.
Qed.
Definition cell_body:=effect_body(fun _=>false).
End Effects.
Import QaM.
Fixpoint checked_to_mark(mark:prog 64->bool)allow(p:prog 64) :=if mark p then true else match p with|Seq a b=>arithmetic_body allow a&&checked_to_mark mark allow b|Dec _ _ _ b=>checked_to_mark mark allow b|DecCall _ _ f _ b=>allow f&&checked_to_mark mark allow b|_=>false end.
End Qaf.
Module Qvn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qo3.
Open Scope N_scope.
Definition Yaec {F} (p:prog 64) :=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->memory t=memory s.
Lemma Yaed {F} a b: @Yaec F a -> @Yaec F b -> @Yaec F(Seq a b).
Proof.
intros A B s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[o u]eqn:First;destruct o;[injection E as<- <-;exact(A _ _ _ First)|].
rewrite(B _ _ _ E);exact(A _ _ _ First).
Qed.
Lemma Yaee {F} k a e: @Yaec F(ShMemStore k a e).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[x]| | ]|],(eval s e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try solve[injection E as<- <-;reflexivity]end;destruct(ffi.call_FFI _ _ _ _);injection E as<- <-;reflexivity.
Qed.
Lemma Yaef {F} f a b c: @Yaec F(ExtCall f a b c(panLang.Const(n2w 0))).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[x]| | ]|],(eval s b)as[[[y]| | ]|],(eval s c)as[[[z]| | ]|];try solve[injection E as<- <-;reflexivity].
change(w2n(n2w 0:word 64))with 0 in E.
cbn[eval ValWord]in E.
match type of E with context[match ?read with Some _=>_|None=>_ end]=>destruct read as[data|]end;try solve[injection E as<- <-;reflexivity].
change(w2n(n2w 0:word 64))with 0 in E.
change(misc.read_bytearray z 0(mem_load_byte(memory s) (memaddrs s) (be s)))with(Some([]:list word8))in E.
cbn iota in E;destruct(ffi.call_FFI(ffi s) (ffi.ExtCall f)data[])as[next bytes|out]eqn:Call.
all:try solve[injection E as<- <-;reflexivity].
pose proof(stack_removeProof.call_FFI_LENGTH _ _ _ _ _ _ Call)as Size.
destruct bytes;[injection E as<- <-;reflexivity|cbn[list.LENGTH]in Size;lia].
Qed.
Theorem Yaeg {F}:@Yaec F(Yh guestFn_trap_with).
Proof.
unfold Yh;cbn[guestFn_trap_with body];repeat apply Yaed;try apply Yaee;try apply Yaef.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(finite_map.FLOOKUP _ _);try solve[injection E as<- <-;reflexivity];destruct(eval s(Var Local(strlit "code")));try solve[injection E as<- <-;reflexivity];destruct(_&&_)%bool;injection E as<- <-;reflexivity.
Qed.
End Qvn.
