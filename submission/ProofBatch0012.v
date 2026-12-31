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
Import QT QU QN Qrw Qej QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad Qa1 Qaz Qam QN QT Qa6 Qbc QaZ Qao Qbb QoR Qgv Qrw Qn4.
Lemma YS4 {F} (s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists x,v=Val x.
Proof.
cbn[eval];destruct(eval s a)as[[[p]| | ]|];try discriminate;cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);destruct(is_wf_shape _ _);intro E;try discriminate E;injection E as<-;eauto.
Qed.
Lemma Yabu {F} (s t:state 64 F)a e addr x:eval s a=Some(ValWord addr) ->eval s e=Some(Val x) ->evaluate(Store a e,s)=(None,t) ->forall p,p<>addr ->memory t p=memory s p.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord flatten mem_stores]in E.
unfold mem_store in E;destruct(classical_dec _);[injection E as<-|discriminate E].
intros p Diff;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma Yabv {F} (s t:state 64 F)tab ret field:field<64 ->Ya s(strlit "t")tab ->evaluate(YabY,s)=(Some(panSem.Return ret),t) ->Yj t tab field=Yj s tab field.
Proof.
intros Below T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(n&u&Read&Run& ->).
destruct(YS4 _ _ _ Read)as(x& ->).
set(st:=set_var(strlit "n") (Val x)s)in*.
assert(T1:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(YcY _ _ _ _ _ _ Run)as(v&Put&End).
destruct(Yug _ _ _ _ Put)as(value&V).
destruct(Qgv.Yx1 _ _ _ _ V)as(w& ->).
pose proof(Yabu _ _ _ _ _ _(Ybh _ _ _(n2w 64)T1)V Put)as O.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(O(tab+n2w field)%w);intro Eq;apply Ydy in Eq;[lia|change(field<18446744073709551616);lia|reflexivity].
Qed.
Lemma Yabw {F} (s t:state 64 F)tab ret:Ya s(strlit "t")tab ->evaluate(YabY,s)=(Some(panSem.Return ret),t) ->Yj t tab 0=Yj s tab 0.
Proof. apply(Yabv s t tab ret 0);reflexivity. Qed.
Lemma Yabx {F} (s t:state 64 F)tab ret:Ya s(strlit "t")tab ->evaluate(YabX,s)=(Some(panSem.Return ret),t) ->Yj t tab 0=Yj s tab 0.
Proof.
intros T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(nodes&u&_&Run& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(nf&v&Read&Writes& ->).
destruct(YS4 _ _ _ Read)as(x& ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(T0:Ya start(strlit "t")tab)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(N:eval start(Var Local(strlit "nf"))=Some(Val x))by(unfold start;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcY _ _ _ _ _ _ Writes)as(z&Put&End).
pose proof(Yabu _ _ _ _ _ _(Ybh _ _ _(n2w 72)T0)N Put)as O.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(O(tab+n2w 0)%w);intro Eq;apply Ydy in Eq;try reflexivity;discriminate.
Qed.
Definition Y3o {F} (s:state 64 F)tab heap cap stride:=Yn s heap/\ memaddrs s(tab+n2w 80)%w/\ Yj s tab 80=panSem.Word(n2w cap) /\ memaddrs s(tab+n2w 8)%w/\ Yj s tab 8=panSem.Word(n2w stride).
Lemma Yaby {F} (s t:state 64 F)tab heap cap stride field: (field=0 \/field=8 \/field=64 \/field=72 \/field=80) ->code s=Yi ->Ya s(strlit "t")tab ->Y3o s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->Yabn s t tab cap field.
Proof.
intros Field C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yvb in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Yabt entry u tab heap cap stride field _ Field C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma Yabz {F} (s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->Y3o s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->Yj t tab 0=Yj s tab 0.
Proof. apply(Yaby s t tab heap cap stride 0);auto. Qed.
Theorem Yac0 {F} (s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Y3o s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->Yj t tab 0=Yj s tab 0.
Proof.
intros C T Head Low Lim Fit Large E;rewrite Yaba in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(f&u&_&Run& ->).
set(st:=set_var(strlit "f")f s)in*.
assert(Ts:Ya st(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval st YI8)as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(YabX,st))as[[r|]v]eqn:FRun;[injection Run as -> ->;exact(Yabx _ _ _ _ Ts FRun)|exact(False_ind _(Yabc _ _ FRun))].
- rewrite(evaluate_eqn panLang.Skip)in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(next&v&_&Tail& ->).
set(pre:=set_var(strlit "next")next st)in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact Ts]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(z&Guard&End).
assert(Post:Yj z tab 0=Yj pre tab 0/\ Ya z(strlit "t")tab).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval pre YA2)as[[[test]| | ]|]in Guard;try discriminate Guard;destruct(negb _)in Guard.
- split;[exact(Yabz pre z tab heap cap stride C Tp Head Low Lim Fit Large Guard)|].
unfold Ya;rewrite(proj1(YyN _ _ _ _ Guard));exact Tp.
- rewrite evaluate_eqn in Guard;injection Guard as<-;auto. }
destruct Post as(Eq&Tz);exact(eq_trans(Yabw _ _ _ _ Tz End)Eq).
Qed.
End QkN.
Module QpY.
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
Import QT QU QN Qrw Qej Qib Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QaH QaM Qa1 Qaz Qam QN QT Qr7 Qa6 Qbc QaZ Qao Qbb QoR Qgv Qrw Qem Qn4 QkN.
Lemma Yac1 {F} (s t:state 64 F)tab next cap stride ret:Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->evaluate(YabY,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ Ydt t tab(n2w 0) (next+n2w 1)%w cap stride.
Proof.
intros T Head Run;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(Dn&N).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Writes& ->).
change(eval s(YeX 64)=Some v)in Read;rewrite(Ydv _ _ _ _ T Dn N)in Read;injection Read as<-.
set(pre:=set_var(strlit "n") (ValWord next)s)in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Np:Ya pre(strlit "n")next)by apply YaT.
destruct(YcY _ _ _ _ _ _ Writes)as(z&Put&End).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 64)Tp) (Ybh _ _ _(n2w 1)Np)Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(L&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Np in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|intros off w Case];change(memaddrs z(tab+n2w off)%w/\ memory z(tab+n2w off)%w=panSem.Word w).
change(memaddrs z=memaddrs s)in Dom;rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:try(split;[exact Dn|exact Slot]).
all:rewrite Other by(intro Eq;apply Ydy in Eq;try reflexivity;discriminate);apply Head;auto.
Qed.
Definition Yac2(next:word 64)cap:=if cap<?w2n next then 2*cap else cap.
Lemma Yac3 {F} (s t:state 64 F)tab heap next cap stride:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "next")next ->Ydt s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->evaluate(If YA2 Yvb panLang.Skip,s)=(None,t) ->Ya t(strlit "t")tab/\ Ydt t tab(n2w 0)next(Yac2 next cap)stride.
Proof.
intros Code T N Head Hp Low Lim Small Fit Large Run.
destruct(Head _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval s YA2=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YA2;cbn[eval];rewrite(Ydv s tab 80 _ T Dc C),N;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Test in Run.
unfold Yac2;destruct(cap<?w2n next).
2:{ change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;auto. }
change(evaluate(Yvb,s)=(None,t))in Run.
assert(G:Y3o s tab heap cap stride)by(unfold Y3o;auto).
pose proof(fun field Which=>Yaby s t tab heap cap stride field Which Code T G Low Lim Fit Large Run)as Post.
split;[unfold Ya;rewrite(proj1(YyN _ _ _ _ Run));exact T|].
intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));first[exact Dc|exact Ds|exact(proj1(Head 72 _(or_introl eq_refl)))|exact(proj1(Head 64 _(or_intror(or_introl eq_refl))))]|].
all:unfold Yabn in Post;rewrite Post by auto;try reflexivity;first[exact S|exact(proj2(Head 72 _(or_introl eq_refl)))|exact(proj2(Head 64 _(or_intror(or_introl eq_refl))))].
Qed.
Theorem Yac4 {F} (s t:state 64 F)tab heap next cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ Ydt t tab(n2w 0) (next+n2w 1)%w(Yac2 next cap)stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yaba in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydv _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(unfold one;cbn[YI8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeX 64)=Some n)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Yac3 two u tab heap next cap stride Code T2(YaT _ _ _)Head Hp Low Lim Small Fit Large Guard)as(Tu&Hu).
exact(Yac1 u finish tab next(Yac2 next cap)stride ret Tu Hu End).
Qed.
End QpY.
Module QBn.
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
Import QT QU QN Qax QAK Qej QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 QaZ Qao Qbb Qgv Qem Qn4 QpY.
Definition Yac5 f:=f=8 \/f=64 \/f=72 \/f=80.
Definition Yac6 {F} (s:state 64 F)tab idx:=forall(entry z pre fin:state 64 F)ret,evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return(ValWord idx)),z) ->code entry=code s ->Ya entry(strlit "t")tab ->memaddrs entry=memaddrs s ->memory entry=memory s ->globals entry=globals s ->pre=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z) ->evaluate(Y3B,pre)=(Some(panSem.Return ret),fin) ->forall field,Yac5 field ->Yj fin tab field=Yj pre tab field.
Lemma Yac7 {F} (s t:state 64 F)tab heap next cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->Yac6 s tab next ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Ydt t tab(n2w 0) (next+n2w 1)%w(Yac2 next cap)stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Frame Run.
rewrite Y5y in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&idx&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yac4 entry z tab heap next cap stride idx Code eq_refl Head Hp Low Lim Small Fit Large Node)as(-> &After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
intros off val Case;destruct(After off val Case)as(D&V);split.
- change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact D.
- change(Yj fin tab off=panSem.Word val);rewrite(Frame entry z pre fin ret Node eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Tail);[exact V|].
unfold Yac5;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];auto.
Qed.
End QBn.
Module QaK.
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
Import QT QU QN QAK Qib QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QaH QaM Qa1 Qam QN QT Qr7 Qa6 Qbc QaZ Qao Qbb Qgv QkN QeU QeL.
Definition header_frame {F} (s t:state 64 F)tab:=locals t=locals s/\ memaddrs t=memaddrs s/\ forall off,off<88 ->Yj t tab off=Yj s tab off.
Lemma Yac8 {F} (s t:state 64 F)tab a e addr value:eval s a=Some(ValWord addr) ->eval s e=Some(Val value) ->w2n tab+88<=w2n addr ->evaluate(Store a e,s)=(None,t) ->header_frame s t tab.
Proof.
intros A V Below Run;split;[exact(proj1(Ybl _ _ _ _ Run))|split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|]].
intros off Low;unfold Yj;apply(Yabu _ _ _ _ _ _ A V Run);intro Eq.
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt addr);lia);lia.
Qed.
Lemma Yac9 {F} (s t:state 64 F)tab nodes order idx cap off e value:YmQ tab nodes order cap ->w2n idx<=cap ->w2n off<32 ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->eval s e=Some(Val value) ->evaluate(Store(YIv(strlit "n")off)e,s)=(None,t) ->header_frame s t tab.
Proof.
intros(Low&Nodes&End)I O B Id V Run.
apply(Yac8 _ _ _ _ _ _ _(YDu _ _ _ _ off B Id)V);[|exact Run].
rewrite(Yr4 _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact I|exact O].
Qed.
Lemma YacA {F} (s t:state 64 F)tab nodes order idx pos cap:YmQ tab nodes order cap ->w2n pos<=cap ->eval s(YeX 48)=Some(ValWord order) ->Ya s(strlit "pos")pos ->Ya s(strlit "n")idx ->evaluate(Store YaYm(Var Local(strlit "n")),s)=(None,t) ->header_frame s t tab.
Proof.
intros(Low&Nodes&End)P O Pos I Run.
apply(Yac8 _ _ _ _ _ _ _(YaYo _ _ _ O Pos) (I:eval s(Var Local(strlit "n"))=Some(ValWord idx)));[|exact Run].
unfold YfO,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in End;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma YacB {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:YmQ tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yj s tab 48=panSem.Word order ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->forall off,off<88 ->off<>24 ->Yj t tab off=Yj s tab off.
Proof.
intros Layout Ix Bound T B I K P Dom Old Run off Low Diff;rewrite YaYn in Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(Yac9 s u tab nodes order idx cap(n2w 24)_ _ Layout Ix ltac:(reflexivity)B I Bits Mark)as(L1&D1&H1).
assert(Ord:eval u(YeX 48)=Some(ValWord order)).
{ apply(Ydv u tab);[unfold Ya;rewrite L1;exact T|rewrite D1;exact Dom|rewrite H1 by reflexivity;exact Old]. }
destruct(YcY _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YacA u v tab nodes order idx pos cap Layout Bound Ord ltac:(unfold Ya;rewrite L1;exact P)ltac:(unfold Ya;rewrite L1;exact I)Index)as(L2&D2&H2).
destruct(YcY _ _ _ _ _ _ Tail2)as(z&Count&End).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite L2,L1;exact T).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite L2,L1;exact P).
destruct(YbS _ _ _ _ _ _(Ybh v _ _(n2w 24)Tv) (Ybh v _ _(n2w 1)Pv)Count)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
change(memory z(tab+n2w off)%w=Yj s tab off);rewrite Other;[change(Yj v tab off=Yj s tab off);rewrite H2,H1 by exact Low;reflexivity|].
intro Eq;apply Ydy in Eq;[lia|change(off<18446744073709551616);lia|reflexivity].
Qed.
Definition Yao {F} (s:state 64 F)tab off value:=memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word value.
Lemma YacC {F} (s t:state 64 F)tab pos ret:Ya s(strlit "t")tab ->Ya s(strlit "pos")pos ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->Yao t tab 24(pos+n2w 1)%w.
Proof.
intros T P Run;rewrite YaYn in Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&First&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Next&Tail2).
destruct(YcY _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(Ybl _ _ _ _ First)as[Lu _];destruct(Ybl _ _ _ _ Next)as[Lv _].
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv,Lu;exact T).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv,Lu;exact P).
destruct(YbS _ _ _ _ _ _(Ybh v _ _(n2w 24)Tv) (Ybh v _ _(n2w 1)Pv)Count)as(Dom&New&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Count))as Dz.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
split;[change(memaddrs z(tab+n2w 24)%w);rewrite Dz;exact Dom|exact New].
Qed.
Theorem YacD {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:YmQ tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yao s tab 40 nodes ->Yao s tab 24 pos ->Yao s tab 48 order ->evaluate(YaZD,s)=(Some(panSem.Return ret),t) ->Yao t tab 24(pos+n2w 1)%w/\ forall off,off<88 ->off<>24 ->Yj t tab off=Yj s tab off.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YeX 40)=Some v)in Read;rewrite(Ydv _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaT.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcY _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(Yac9 one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcY _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(Yac9 u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(YeX 24)=Some v)in Read.
assert(CountZ:Yao z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydv _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaT.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcY _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac9 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
split.
{ change(Yao fin tab 24(pos+n2w 1)%w).
eapply(YacC endst fin tab pos ret);[unfold Ya;rewrite Le;apply Yat;[discriminate|exact Tz]|unfold Ya;rewrite Le;exact P|exact Mark]. }
intros off Low Diff.
assert(OrdE:Yao endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Keep:forall f,f<88 ->f<>24 ->Yj fin tab f=Yj endst tab f).
{ eapply(YacB endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
change(Yj fin tab off=Yj s tab off);rewrite Keep,He by assumption;change(Yj z tab off=Yj s tab off);rewrite Hz,Hu by assumption;reflexivity.
Qed.
End QaK.
Module Qse.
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
Import QT QU QN QAK QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qa1 Qaz QN QT QhT Qr7 Qa6 Qbc QaZ Qao Qbb QoR Qgv Qem QaK QBn.
Definition YAH {F} (s:state 64 F)tab(idx:word 64)size stride keys nodes order pos cap:=YmQ tab nodes order cap/\ w2n idx<=cap/\ w2n pos<=cap/\ w2n tab+88<=w2n keys/\ w2n keys+w2n idx*stride+size<=w2n nodes/\ size+32<dimword 64/\ Yao s tab 0(n2w size) /\ Yao s tab 8(n2w stride) /\ Yao s tab 32 keys/\ Yao s tab 40 nodes/\ Yao s tab 24 pos/\ Yao s tab 48 order.
Theorem YacE {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YAH s tab idx size stride keys nodes order pos cap ->evaluate(Y3B,s)=(Some(panSem.Return ret),t) ->Yao t tab 24(pos+n2w 1)%w/\ forall off,off+8<=88 ->off<>24 ->Yj t tab off=Yj s tab off.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydv _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaT]).
destruct(YdE _ _ _ _ _(Ync YaZB eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZC two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yao s tab f x ->Yao u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(YacD u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores)as(New&Frame).
split;[exact New|intros off Fit Diff;pose proof(Frame off ltac:(lia)Diff)as End].
change(Yj fin tab off=Yj s tab off);rewrite End,Hu by exact Fit;reflexivity.
Qed.
Theorem YacF {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YAH s tab idx size stride keys nodes order pos cap ->evaluate(Y3B,s)=(Some(panSem.Return ret),t) ->forall off,off+8<=88 ->off<>24 ->Yj t tab off=Yj s tab off.
Proof. intros C T I V L E;exact(proj2(YacE _ _ _ _ _ _ _ _ _ _ _ _ _ C T I V L E)). Qed.
Lemma YacG {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap:memaddrs t=memaddrs s -> (forall off,off<64 ->Yj t tab off=Yj s tab off) ->YAH s tab idx size stride keys nodes order pos cap ->YAH t tab idx size stride keys nodes order pos cap.
Proof.
intros Dom Keep(Layout&Ix&P&Low&Room&Small&A&B&C&D&E&G).
assert(S:forall off w,off<64 ->Yao s tab off w ->Yao t tab off w).
{ intros f w Fit[Valid Value];split;[rewrite Dom|rewrite Keep by exact Fit];assumption. }
unfold YAH;repeat first[assumption|solve[eapply S;[reflexivity|assumption]]|split].
Qed.
Theorem YacH {F} (s:state 64 F)tab idx size stride keys nodes order pos cap value:code s=Yi ->Ya s(strlit "t")tab ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->cap<dimword 64 ->Ydt s tab(n2w 0)idx cap stride ->YAH s tab idx size stride keys nodes order pos cap ->Yac6 s tab idx.
Proof.
intros Code T V Fit Head Layout entry z pre fin ret Node C Te Dom Mem Gl ->Tail field Field.
assert(H:YE2 entry tab idx(n2w cap)).
{ intros off w Case;destruct(Head off w ltac:(destruct Case as[A|[A|A]];auto))as(D&W).
split;[rewrite Dom|unfold Yj in*;rewrite Mem];assumption. }
assert(Ix:w2n idx<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by exact Fit;exact(proj1(proj2 Layout))).
destruct(YaZ9 entry z tab idx(n2w cap)_ Te H Ix Node)as(_&_&Outside).
set(pre:=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z))in*.
assert(Post:YAH pre tab idx size stride keys nodes order pos cap).
{ apply(YacG s pre);[change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Node));exact Dom| |exact Layout].
intros off B;change(memory z(tab+n2w off)%w=memory s(tab+n2w off)%w);rewrite Outside,Mem;[reflexivity|].
intro Eq;apply Ydy in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node),C;exact Code).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
eapply(YacF pre fin tab idx size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp Post Tail);unfold Yac5 in Field;lia.
Qed.
End Qse.
Module QDh.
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
Import QT QU QN Qej QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad Qa1 QN QT Qr7 Qa6 Qao Qbb Qn4.
Definition YacI {F} (s:state 64 F)tab keys cap stride:=exists nodes order,YmQ tab nodes order(2*cap) /\ w2n tab+88<=w2n keys/\ w2n keys+(2*cap+1)*stride<=w2n nodes/\ Yj s tab 32=panSem.Word keys/\ Yj s tab 40=panSem.Word nodes/\ Yj s tab 48=panSem.Word order.
Lemma YacJ {F} (s t:state 64 F)tab heap cap stride ret:YLv s tab heap cap stride ->Yj8 cap stride ->Ykk cap stride ->evaluate(YRq,s)=(Some(panSem.Return ret),t) ->YacI t tab heap cap stride/\ Yj t tab 24=Yj s tab 24.
Proof.
intros Entry Fit Large E;unfold YRq in E.
pose proof Entry as(_&_&_&_&_&Low&_).
destruct(Yabq(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)as(nodes&w&fin&Ew&KeyRoom&Key&KeepK&Run&Result).
destruct(Yabq(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)as(order&x&z&Ex&NodeRoom&Node&KeepN&Run2&Result2).
destruct(Yabq(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)as(stop&y&last& (Cy&Ty&Loy&Ny&Hp&Ly&Limit) &OrderRoom&Ord&KeepO&Run3&Result3).
assert(Last:forall f,f=24 \/f=32 \/f=40 \/f=48 ->Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(Yabs cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Yabn,Yj in*;rewrite<-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
split;[exists nodes,order;split;[unfold YmQ;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem YacK {F} (s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->YacI t tab heap cap stride/\ Yj t tab 24=Yj s tab 24.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YacJ st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YLv;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QDh.
Module QdG.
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
Import QT QU QN Qrw Qej Qib QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad Qa1 Qaz QN QT Qr7 Qa6 Qbc QaZ Qao Qbb QoR Qgv Qrw Qem Qn4 QkN QaK Qse QDh.
Lemma grow_call_arrays {F} (s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->Y3o s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yvb,s)=(None,t) ->YacI t tab heap cap stride/\ Yj t tab 24=Yj s tab 24.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yvb in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YacK entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Definition YacL {F} (s:state 64 F)tab size pos:=Yao s tab 0(n2w size) /\ Yao s tab 24 pos/\ forall f,f=32 \/f=40 \/f=48 ->memaddrs s(tab+n2w f)%w.
Lemma YacM {F} (s t:state 64 F)tab heap idx size stride pos cap:code s=Yi ->Ya s(strlit "t")tab ->Y3o s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yj8 cap stride ->Ykk cap stride ->YacL s tab size pos ->w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->evaluate(Yvb,s)=(None,t) ->exists nodes order,YAH t tab idx size stride heap nodes order pos(2*cap).
Proof.
intros Code T Head Low Lim Fit Large((Dlen&Len) & (Dpos&Pos) &Dom)Ix P Fits Small E.
destruct(grow_call_arrays _ _ _ _ _ _ Code T Head Low Lim Fit Large E)as((nodes&order&Ranges&Below&Room&K&N&O) &Count).
pose proof(Yabz _ _ _ _ _ _ Code T Head Low Lim Fit Large E)as L.
pose proof(Yaby _ _ _ _ _ _ 8 ltac:(auto)Code T Head Low Lim Fit Large E)as Str.
pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
destruct Head as(_&_&_&Ds&S);change(Yj t tab 8=Yj s tab 8)in Str.
exists nodes,order;unfold YAH,Yao;repeat first[assumption|solve[nia]|solve[rewrite Dt;apply Dom;auto]|solve[rewrite Dt;assumption]|solve[congruence]|split].
Qed.
Theorem YacN {F} (s t:state 64 F)tab heap idx size stride pos cap ret:code s=Yi ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->YacL s tab size pos ->cap<w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes order,YAH t tab idx size stride heap nodes order pos(2*cap).
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots(Grow&Ix)P Width Size Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yaba in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydv _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(unfold one;cbn[YI8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeX 64)=Some n)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdE _ _ _ _ _(fun a b r R=>QcE.YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:Y3o two tab heap cap stride)by(unfold Y3o;auto).
assert(Test:eval two YA2=Some(ValWord(n2w 1))).
{ unfold YA2;cbn[eval];rewrite(Ydv two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yvb,two)=(None,u))in Guard.
destruct(YacM two u tab heap idx size stride pos cap Code T2 H Low Lim Fit Large Slots Ix P Width Size Guard)as(nodes&order&Layout).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Guard));exact T2).
exists nodes,order;eapply(YacG u finish);[exact(proj1(evaluate_invariants _ _ _ _ End))| |exact Layout].
intros f Bound;exact(Yabv u finish tab ret f Bound Tu End).
Qed.
Definition YdT {F} (s:state 64 F)tab keys nodes order pos size stride cap:=YmQ tab nodes order cap/\ w2n tab+88<=w2n keys/\ w2n keys+(cap+1)*stride<=w2n nodes/\ w2n pos<=cap/\ size<=stride/\ Yao s tab 0(n2w size) /\ Yao s tab 8(n2w stride) /\ Yao s tab 32 keys/\ Yao s tab 40 nodes/\ Yao s tab 24 pos/\ Yao s tab 48 order.
End QdG.
Module Q1H.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR QwQ QaO Qab.
Fixpoint walk_preserves key(p:prog 64):bool:=match p with|panLang.Skip|panLang.Break|panLang.Continue=>true|Assign Local k _=>negb(bool_decide(k=key)) |Dec k _ _ q=>negb(bool_decide(k=key)) &&walk_preserves key q|Seq l r|If _ l r=>walk_preserves key l&&walk_preserves key r|While _ q=>walk_preserves key q|_=>false end.
Definition YacO {F} key(s:state 64 F):=(Yl s,FLOOKUP(locals s)key).
Definition YacP(r:option(result 64)):=match r with Some(panSem.Return _)=>False|_=>True end.
Definition YacQ {F} key p:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) -> (resumes r ->YacO key t=YacO key s) /\ YacP r.
Lemma YacR {F} key g b:@YacQ F key b -> @YacQ F key(While g b).
Proof.
intros Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
destruct(negb _);[|injection E as<- <-;split;[intro;reflexivity|exact I]];destruct(clock s=?0)eqn:Z;[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[o|]u]eqn:R;pose proof(evaluate_clock _ _ _ _ R)as Cl;cbn[clock dec_clock set_clock]in Cl;destruct(Body _ _ _ R)as(Obs&Good);unfold dec_clock in Obs.
1:destruct o;try solve[injection E as<- <-;split;[intro;apply Obs;exact I||contradiction|exact I]];try contradiction.
all:destruct(IH(clock u)ltac:(lia)u eq_refl t r E)as(K&Ok);split;[intro Res;rewrite(K Res);apply Obs;exact I|exact Ok].
Qed.
Lemma YacS {F} key p:walk_preserves key p=true -> @YacQ F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YacR,IHp,C].
all:intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
- apply Bool.andb_true_iff in C as[Diff Safe];assert(Ne:m<>key)by(intro Eq;subst m;change(negb(bool_decide(key=key))=true)in Diff;assert(Q:bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);rewrite Q in Diff;discriminate).
destruct(eval st e);[destruct(bool_decide _)in E|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
lazymatch type of E with context[evaluate(p,?entry)]=>destruct(evaluate(p,entry))as[o u]eqn:R in E end;injection E as<- <-;destruct(IHp Safe _ _ _ R)as(H&Ok);split;[intro Res;specialize(H Res)|exact Ok].
change((Yl u,FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key)=(Yl st,FLOOKUP(locals st)key)).
change((Yl u,FLOOKUP(locals u)key)=(Yl st,FLOOKUP(locals st|+ (m,v))key))in H.
rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE in H;repeat destruct(decide _);congruence.
- destruct v;try discriminate C;cbn[walk_preserves]in C.
destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
injection E as<- <-;split;[intro Res|exact I];unfold YacO;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst m;assert(Q:bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);rewrite Q in C;discriminate|reflexivity].
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:R.
+injection E as<- <-;exact(IHp1 A _ _ _ R).
+destruct(IHp1 A _ _ _ R)as[H _];rewrite<-(H I);exact(IHp2 B _ _ _ E).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;split;[intro Ok;contradiction||reflexivity|exact I]].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.
Lemma YacT {F} (s t:state 64 F)v:evaluate(Ys0,s)<>(Some(panSem.Return v),t).
Proof. intro E;exact(proj2(YacS(strlit "t")Ys0 eq_refl s t _ E)). Qed.
End Q1H.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QNL QaR QAh QyN Qab.
Definition YacU:=Yab9(YFY Ykg).
End Qa37.
Module QQd.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QNL QaR Qab Qa37 Qa2x Qbe QlH Qe3 QbY.
Definition Yr0:=site[nested;nested;nested;nested;right_seq] (Yh guestFn_htab_set).
Definition YR4:=match Yr0 with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition YacV:exp 64:=Cmp NotEqual(Var Local(strlit "eq")) (Const(n2w 0)).
Definition YacW:=Seq(If YacV YR4 panLang.Skip)YacU.
Lemma YacX:Yr0=DecCall(strlit "eq")One(strlit "memeq") [Ypd;Var Local(strlit "key");Var Local(strlit "klen")]YacW.
Proof. reflexivity. Qed.
Lemma YacY {F} (s t:state 64 F):evaluate(YR4,s)<>(None,t).
Proof.
intro E;let literal:=eval cbv[YR4 Yr0 site Yh guestFn_htab_set panLang.body]in YR4 in change YR4 with literal in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[r|]u]in E end;[discriminate E|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma YacZ:Ydr Yvu YR4=Some 14.
Proof. vm_compute;reflexivity. Qed.
Definition Yaca size rest:=option_map(fun p=>8+p+N.max 19(6+rest)) (YXT size).
End QQd.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qab Qe3 QbY QQd QeL QxM.
Definition set_leaf_branch:=Seq(If Ynf Ysx panLang.Skip)Yr0.
End Qa38.
Module Qlg.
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
Import Qap QaA QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qab Qe3 QbY QqB Qao.
Lemma YCQ {F} (s t:state 64 F)f args k:let p:=Call(Some(None,None))f args in evaluate(p,s)=(None,t) ->source_work YF p s=Some k ->exists vs body ls sh rv z j,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(body,(ls,sh)) /\ let entry:=set_locals ls(dec_clock s)in evaluate(body,entry)=(Some(panSem.Return rv),z) /\ source_work YF body entry=Some j/\ t=set_locals(locals s)z/\ k=YF p+j.
Proof.
intros p E W;unfold p in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;try discriminate E;destruct(clock s=?0);try discriminate E.
rewrite fix_clock_evaluate in E;set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(body,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);try discriminate E;injection E as<-.
destruct(YaD YF body entry)as(j&J);rewrite J in W;injection W as<-.
exists vs,body,ls,sh,v,z,j;repeat split;try reflexivity;try exact B;try exact J;try exact L;unfold p;rewrite N.add_0_r;reflexivity.
Qed.
Definition YKl:exp 64:=Cmp Equal(Var Local(strlit "c")) (Const(n2w 3000)).
Definition Y0M:prog 64:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "addr")].
End Qlg.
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
Import QaY QU QT Qa01 Qbe Qpt Qb5 Qap QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QfZ Qa0i Qmz QlH.
Import panProps.
Import Qa31 Qa1 Qax Qaz QtH Qq5 Qa00.
Local Opaque evaluate Yi.
Definition Yacb input(s:state 64 HostMemory):=ffi_state_oracle(panSem.ffi s)=sourceOracle/\ ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input/\ sh_memaddrs s=sharedDomain/\ 1073741808<YAE input.
Definition Yacc tail:=Dec(strlit "len")One(panLang.Const(n2w 0)) (Seq Yaaf tail).
Lemma Yacd input(s:state 64 HostMemory):Yacb input s ->let start:=set_var(strlit "len") (ValWord(n2w 0))s in exists mid,evaluate(Yaaf,start)=(None,mid) /\ Yacb input mid/\ Ya mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s/\ memaddrs mid=memaddrs s.
Proof.
intros(Oracle&Host&Domain&Big)start.
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMy).
destruct(YaC8 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
eexists;split.
- unfold Yaaf;rewrite evaluate_eqn;cbn[evaluate_body eval lookup_kvar].
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z;exact Read.
- repeat split;try assumption;try reflexivity.
Qed.
Definition Yace:exp 64:=Cmp Lower(panLang.Const(n2w 1073741808)) (Var Local(strlit "len")).
Definition pre_guard:=If Yace(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Definition Yacf:=match Yh guestFn_precheck_host_ssz_header with Dec _ _ _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Lemma pre_shape:Yh guestFn_precheck_host_ssz_header=Yacc(Seq pre_guard Yacf).
Proof. reflexivity. Qed.
Lemma Yacg {F} (s:state 64 F)w:Ya s(strlit "len")w ->1073741808<w2n w ->evaluate(pre_guard,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros L Big;unfold pre_guard,Yace;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite L;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 1073741808:word 64))with 1073741808;apply N.ltb_lt in Big;rewrite Big;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s));rewrite evaluate_eqn;reflexivity.
Qed.
Lemma header_return input(s t:state 64 HostMemory)tail v:Yacb input s ->evaluate(Yacc tail,s)=(Some(panSem.Return v),t) ->exists mid last,Yacb input mid/\ Ya mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s/\ evaluate(tail,mid)=(Some(panSem.Return v),last) /\ t=set_locals(res_var(locals last)(strlit "len",FLOOKUP(locals s)(strlit "len")))last.
Proof.
intros H E;destruct(Yacd input s H)as(mid&Read&Hm&L&C&Mem).
destruct(returned_decl _ _ _ _ _ _ _ E)as(z&last& [= <-] &A& ->).
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate,Read in A.
exists mid,last;auto.
Qed.
Lemma Yach input(s t:state 64 HostMemory)v:Yacb input s ->evaluate(Yh guestFn_precheck_host_ssz_header,s)=(Some(panSem.Return v),t) ->Yacb input t.
Proof.
rewrite pre_shape;intros H E;destruct(header_return _ _ _ _ _ H E)as(mid&last&Hm&L&C&R& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(Yacg _ _ L(proj2(proj2(proj2 Hm))))in R;injection R as _<-;exact Hm.
Qed.
Lemma Yaci input(s t:state 64 HostMemory)v:mapped s ->Yacb input s ->evaluate(blob,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change blob with(Yacc(Seq length_guard Ya2r))in E.
destruct(header_return _ _ _ _ _ H E)as(mid&last&Hm&L&C&R&_).
apply Y4P in R;[|exact(eq_trans C(proj1 M))].
destruct R as[G _];cbn[eval]in G;rewrite L in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G.
pose proof(proj2(proj2(proj2 H)))as Big;apply N.ltb_lt in Big.
change(w2n(n2w 1073741808:word 64))with 1073741808 in G;unfold YAE in Big;rewrite Big in G;discriminate.
Qed.
Definition Yacj:=match Ydr Yvu pre_guard with Some n=>n|None=>0 end.
Definition Yack:=2+(1+(YF Yaaf+(1+(Yacj+0)))).
Lemma Yacl input(s:state 64 HostMemory):mapped s ->Yacb input s ->Ybr s(Yh guestFn_precheck_host_ssz_header)Yack.
Proof.
intros M H r t k E Nt W;rewrite pre_shape in E,W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W);intros v[= <-]u o h R G J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(YrZ start Yaaf _(YF Yaaf) (1+(Yacj+0))_ _ o u h R G J).
- intros res last j;apply(YeF Yvu Yzf);[reflexivity|exact M].
- intros mid A;destruct(Yacd input s H)as(z&Read&Hm&L&C&Mem).
change(evaluate(Yaaf,start)=(None,z))in Read;rewrite A in Read;injection Read as<-.
apply YrZ.
+intros res last j;apply(YeF Yvu Yzf);[reflexivity|split;[rewrite C;exact(proj1 M)|rewrite Mem;exact(proj2 M)]].
+intros last Run;rewrite(Yacg _ _ L(proj2(proj2(proj2 Hm))))in Run;discriminate.
Qed.
Import Qlg QaA.
Definition Yacm:=discard "precheck_host_ssz_header" [].
Definition Yacn:=match Yh guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
Definition Yaco:=1+((YF Yacm+Yack)+(YF Yacn+(Yaag+0))).
Theorem Yacp input(s:state 64 HostMemory):mapped s ->Yacb input s ->Qb5.Ybr s(Yh guestFn_decode_host_input)Yaco.
Proof.
intros M H;change(Yh guestFn_decode_host_input)with(Seq Yacm Yacn).
apply YrZ.
- apply YaXC;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(Yacl input(set_locals ls(dec_clock s))M H).
- intros mid A;pose proof(YI _ _ _ _ A M)as Mm;destruct(YaD YF Yacm s)as(j&J).
destruct(YCQ s mid _ _ j A J)as(vs&b&ls&sh&v&z&h& [= <-] &L&R&_& -> &_).
unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
assert(Hm:Yacb input z)by(exact(Yach input(set_locals ls(dec_clock s))_ _ H R)).
unfold Yacn;apply YaKq with(post:=fun _=>False);[exact Mm| |intros u locals Mu[]].
intros ps p ret locals D;rewrite input_blob_decl in D;injection D as<- <- <-;split.
+destruct Hm as(O&Host&Domain&Cap);exact(Yaah input(set_locals locals(dec_clock(set_locals(panSem.locals s)z)))Mm O Host Domain Cap).
+intros rv u E;exact(Yaci input(set_locals locals(dec_clock(set_locals(panSem.locals s)z)))_ _ Mm Hm E).
Qed.
Lemma Yacq {F} (a b:state 64 F)v:evaluate(Yacm,a)<>(Some(panSem.Return v),b).
Proof.
unfold Yacm,discard;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|discriminate];destruct(clock a=?0);[discriminate|].
rewrite fix_clock_evaluate;destruct(evaluate(p,_))as[[res|]u];[destruct res|];try discriminate.
destruct(bool_decide _);discriminate.
Qed.
Lemma Yacr input(s t:state 64 HostMemory)v:mapped s ->Yacb input s ->evaluate(Yh guestFn_decode_host_input,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change(Yh guestFn_decode_host_input)with(Seq Yacm Yacn)in E.
destruct(YdE Yacm Yacn s t v Yacq E)as(mid&A&Bind).
pose proof(YI _ _ _ _ A M)as Mm.
destruct(YaD YF Yacm s)as(j&J).
destruct(YCQ s mid _ _ j A J)as(vs&b&ls&sh&rv&z&h& [= <-] &L&R&_& -> &_).
unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(Yach input(set_locals ls(dec_clock s))z rv H R)as Hz.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(args&p&ls' &sh' &rv' &u&last& [= <-] &L' &R' &_).
unfold lookup_code in L';rewrite(proj1 Mm),input_blob_decl in L';destruct(_&&_)%bool in L';[injection L' as<- _ _|discriminate].
exact(Yaci input(set_locals ls'(dec_clock(set_locals(panSem.locals s)z)))u rv' Mm Hz R').
Qed.
End Qa39.
Module QRM.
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
Import QhI.
Import QaO.
Definition Yacs name:exp 64:=RField 0(Var Local name).
Definition Yq name key:exp 64:=Op Add[Yacs name;Panop Mul[Var Local key;Const(n2w 16)]].
Lemma Yact {F} (s:state 64 F)name key p i:eval s(Yacs name)=Some(ValWord p) ->Ya s key i ->eval s(Yq name key)=Some(ValWord(YgW p i 16)).
Proof.
intros P I;unfold Yq;cbn[eval extra.OPT_MMAP] ;rewrite P,I.
change(Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord(YgW p i 16))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yacu {F} name body(s t:state 64 F)r:framed name body=true ->evaluate(body,s)=(r,t) ->resumes r ->eval t(Yacs name)=eval s(Yacs name).
Proof. intros C E active;cbn[Yacs eval];rewrite(Ybf _ _ C s t r E active);reflexivity. Qed.
Lemma Yacv {F} (s:state 64 F)name key i w:Ya s key i ->eval s(Yq name key)=Some(ValWord w) ->exists p,eval s(Yacs name)=Some(ValWord p) /\ w=YgW p i 16.
Proof.
intro I;unfold Yq;cbn[eval extra.OPT_MMAP];rewrite I.
destruct(eval s(Yacs name))as[[[p]|xs|nm xs]|]eqn:P;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord w))in H.
rewrite(proj1 WORD_ADD_0)in H;injection H as<-;exists p;auto.
Qed.
Definition Yacw {F} name key body:=forall(s t:state 64 F),mapped s ->evaluate(body,s)=(None,t) ->exists w,eval s(Yq name key)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
End QRM.
Module QYB.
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
Import QaB QhI.
Import string.
Import mlstring.
Import QO9 QN QT Qe3.
Import Ast.
Import QRM QaB.
Definition YGX:=match Yh guestFn_decode_access_list with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b|_=>panLang.Skip end.
Fixpoint first_while(p:prog 64) :option(exp 64*prog 64) :=match p with While g b=>Some(g,b) |Seq a b|If _ a b=>match first_while a with Some v=>Some v|None=>first_while b end|Dec _ _ _ q|DecCall _ _ _ _ q=>first_while q|_=>None end.
Definition Yacx:=match first_while YGX with Some(_,b)=>b|None=>panLang.Skip end.
Lemma Yacy {F} : @Yacw F(strlit "lst") (strlit "i")YGX.
Proof. intros s t M E. destruct(Ya9h YGX(Yq(strlit "lst") (strlit "i"))false s t None eq_refl E(or_introl eq_refl))as[v V].
exact(Ya7L _ _ _ _(proj2 M)V). Qed.
Lemma Yacz {F} dst sh f e es p(s t:state 64 F)ret:evaluate(DecCall dst sh f(e::es)p,s)=(Some(panSem.Return ret),t) ->exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];destruct(eval s e);[eauto|discriminate]. Qed.
Lemma Yad0:FLOOKUP Yi(strlit "tx_fixed_bytes")=Some([(strlit "arr",One);(strlit "i",One);(strlit "width",One)],(Yh guestFn_tx_fixed_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yad1 {F} arr idx width p ls sh(s t:state 64 F)ret:mapped s ->lookup_code Yi(strlit "tx_fixed_bytes") [arr;idx;width]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls s)=(Some(panSem.Return ret),t) ->exists a i,arr=ValWord a/\ idx=ValWord i/\ sourceBase<=w2n(YgW a i 16)<heapEnd.
Proof.
intros M L E;unfold lookup_code in L;rewrite Yad0 in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
unfold Yh in E;cbn[guestFn_tx_fixed_bytes body]in E.
apply Yacz in E as[v V].
match type of V with eval ?entry _=_=>set(st:=entry)in V end.
destruct(Ya7L false(indexed_address(strlit "arr") (strlit "i")16)st v(proj2 M)V)as(w&A&bound).
destruct(Ya7J _ _ _ _ _ A)as(a&i&P&I&Eq);injection Eq as ->.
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
Definition Yad2:=match Yacx with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yad3 {F} : @Yacw F(strlit "slots") (strlit "j")Yacx.
Proof.
intros s t M E;change Yacx with(DecCall(strlit "k")One(strlit "tx_fixed_bytes") [Yacs(strlit "slots");Var Local(strlit "j");Const(n2w 32)]Yad2)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&p&ls&sh&ret&z&u&Args&Look&B&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Yacs(strlit "slots")))as[arr|]eqn:A;[|discriminate Args].
destruct(eval s(Var Local(strlit "j")))as[idx|]eqn:I;[|discriminate Args].
injection Args as<-;rewrite(proj1 M)in Look.
destruct(Yad1 arr idx(ValWord(n2w 32))_ _ _(dec_clock s)_ _ M Look B)as(a&i& -> & -> &bound).
exists(YgW a i 16);split;[apply Yact;assumption|exact bound].
Qed.
End QYB.
Module Qa3A.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbP QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfy Qnq.
Import string.
Import mlstring.
Import Qnq Qa0V QT Qe3.
Import Ast.
Import QRM QaO.
Fixpoint table_quote m(p:prog 64) :option N:=match p with|Dec _ _ _ q=>table_quote m q|Seq a b=>YyJ N.add(table_quote m a) (table_quote m b) |If _ a b=>YyJ N.max(table_quote m a) (table_quote m b) |DecCall _ _ f _ q=>YyJ(fun b n=>1+b+n) (FLOOKUP m f) (table_quote m q) |While(Cmp Lower(Var Local key) (RField _(Var Local name)))b=>option_map(fun n=>(1+n)*YjW 16) (table_quote m b) |_=>nested_quote m p end.
Fixpoint table_checks {F} (p:prog 64) :Prop:=match p with|Dec _ _ _ b|DecCall _ _ _ _ b=>@table_checks F b|Seq a b|If _ a b=>@table_checks F a/\ @table_checks F b|While(Cmp Lower(Var Local key) (RField _(Var Local name)))b=>framed name b=true/\ nested_stride key b=Some 1/\ @Yacw F name key b/\ @table_checks F b|_=>True end.
Local Opaque nested_quote.
Local Opaque Ya9f.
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
Import QaB QhI.
Import string.
Import mlstring.
Import QO9 Qa0V QT Qe3.
Import Ast.
Import QRM QaB QYB.
Definition Yad4 fn:=match Yh fn with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b|_=>panLang.Skip end.
Lemma Yad5 {F} : @Yacw F(strlit "lst") (strlit "i") (Yad4 guestFn_decode_authorizations).
Proof. intros s t M E.
destruct(Ya9h(Yad4 guestFn_decode_authorizations) (Yq(strlit "lst") (strlit "i"))false s t None eq_refl E(or_introl eq_refl))as[v V].
exact(Ya7L _ _ _ _(proj2 M)V). Qed.
Lemma Yad6 {F} : @Yacw F(strlit "lst") (strlit "i") (Yad4 guestFn_decode_blob_hashes).
Proof.
intros s t M E;unfold Yad4,Yh in E;cbn[guestFn_decode_blob_hashes body]in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&p&ls&sh&ret&z&u&Args&Look&B&_).
change(extra.OPT_MMAP(eval s) [Yacs(strlit "lst");Var Local(strlit "i");Const(n2w 32)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Yacs(strlit "lst")))as[arr|]eqn:A;[|discriminate Args].
destruct(eval s(Var Local(strlit "i")))as[idx|]eqn:I;[|discriminate Args].
injection Args as<-;rewrite(proj1 M)in Look.
destruct(Yad1 arr idx(ValWord(n2w 32))_ _ _(dec_clock s)_ _ M Look B)as(a&i& -> & -> &bound).
exists(YgW a i 16);split;[apply Yact;assumption|exact bound].
Qed.
Local Opaque Ya9f.
End Qa3B.
Module Qa3C.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QcZ QQ QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfy.
Import QaO QO9 QRM Qbu Qap.
Theorem Yad7 {F} name key rhs body b:framed name body=true ->nested_stride key body=Some 1 -> @Yacw F name key body -> @Yb9 F YF body b ->let p:=While(Cmp Lower(Var Local key)rhs)body in @Yb9 F YF p(YF p+(YF p+b)*YjW 16).
Proof.
intros frame step inside price p s r t k M E nt W.
set(rank:=fun st:state 64 F=>1+match eval st(Yq name key)with Some(Val(Word w))=>Yxg w 16|_=>0 end).
unfold p in*;clear p.
set(g:=Cmp Lower(Var Local key)rhs:exp 64)in*.
assert(cost:k<=YF(While g body)+(YF(While g body)+b)*rank s).
{ eapply(YnU YF g body(fun st j=>mapped st/\ j=rank st)b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz clk B good.
destruct(lower_true _ _ _ _ G nz)as(i&up&I&U&L).
pose proof(YhZ _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta.
split;[intros h H;exact(price(dec_clock st)_ _ h Map B good H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia|contradiction].
destruct(inside(dec_clock st)u Map B)as(w&A&valid).
destruct(Yacv(dec_clock st)_ _ _ _ I A)as(p&P& ->).
pose proof(Yacu _ _ _ _ _ frame B Logic.I)as same.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite(Yact u name key p _ ltac:(now rewrite same)delta),Ya9i.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya25;[split;reflexivity||discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold YjW.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Yxg;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import string.
Import mlstring.
Import Ast.
Import Qbe QYB Qa3B.
Fixpoint descriptor_extra depth(callee:mlstring->option N) (g:exp 64) (b:prog 64):option N:=match depth with O=>None|S d=>option_map(fun price=>(YF(While g b)+price)*YjW 16) (normal_quote_using(descriptor_extra d callee)callee b)end.
Definition Yad8 callee:=normal_quote_using(descriptor_extra 2 callee)callee.
Lemma Yad9 {F} depth c name key rhs b: @Ydp F c ->framed name b=true ->nested_stride key b=Some 1 -> @Yacw F name key b -> @loop_obligations(descriptor_extra depth c)F b -> @loop_obligations(descriptor_extra(S depth)c)F(While(Cmp Lower(Var Local key)rhs)b).
Proof.
intros Env Fr Nxt Inside Checks n Q;cbn[descriptor_extra]in Q.
destruct(normal_quote_using _ _ _)as[price|]eqn:Quote;[|discriminate Q].
injection Q as<-;apply(Yad7 name key rhs b price Fr Nxt Inside).
exact(YBz _ _ Env _ _ Checks Quote).
Qed.
Lemma YadA {F} c: @Ydp F c ->forall p n, (p=QT.Yh guestFn_decode_access_list \/p=QT.Yh guestFn_decode_authorizations \/p=QT.Yh guestFn_decode_blob_hashes) ->Yad8 c p=Some n -> @Yb9 F YF p n.
Proof.
intros Env p n[-> | [-> | ->]]Q;refine(YBz _ _ Env _ _ _ Q).
all:unfold QT.Yh;cbn[guestFn_decode_access_list guestFn_decode_authorizations guestFn_decode_blob_hashes body loop_obligations].
all:repeat first[exact Logic.I|split|eapply(Yad9 _ _(strlit "lst") (strlit "i"));[exact Env|reflexivity|reflexivity|first[exact Yacy|exact Yad5|exact Yad6]|] |eapply(Yad9 _ _(strlit "slots") (strlit "j"));[exact Env|reflexivity|reflexivity|exact Yad3|]].
Qed.
End Qa3C.
Module QaN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QhO QaO.
Open Scope N_scope.
  Fixpoint prefix_target(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) :option(prog 64) :=if mark p then Some p else match p with|Dec k _ _ b|DecCall k _ _ _ b=>if existsb(fun x=>bool_decide(x=k))keys then None else prefix_target mark keys b|Seq a b=>if all_returns(fun _=>false)a&&forallb(fun x=>framed x a)keys then prefix_target mark keys b else None|_=>None end.
Definition YB0 {F} keys(s t:state 64 F) :=forall k,List.In k keys ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma unshadowed {F} keys k(s t:state 64 F)v:existsb(fun x=>bool_decide(x=k))keys=false ->YB0 keys s(set_var k v(set_locals(locals s)t)).
Proof.
intros K name H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst name;assert(In:existsb(fun x=>bool_decide(x=k))keys=true)by(apply existsb_exists;exists k;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
  Inductive caller_path {F} (mark:prog 64->bool) (target:prog 64) (u:state 64 F) :prog 64 ->state 64 F ->Prop:= |at_mark:mark target=true ->caller_path mark target u target u|after_dec k sh e b s v:mark(Dec k sh e b)=false ->eval s e=Some v ->sh=shape_of v ->caller_path mark target u b(set_var k v s) ->caller_path mark target u(Dec k sh e b)s|after_seq a b s mid:mark(Seq a b)=false ->evaluate(a,s)=(None,mid) ->caller_path mark target u b mid ->caller_path mark target u(Seq a b)s|after_bind k sh f args q s pc ls rt v mid:mark(DecCall k sh f args q)=false ->entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->shape_of v=sh ->shape_of v=rt ->caller_path mark target u q(set_var k v(set_locals(locals s)mid)) ->caller_path mark target u(DecCall k sh f args q)s.
Lemma Yg9 {F} mark keys p target:prefix_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,caller_path mark target u p s/\ reached root start target u/\ YB0 keys s u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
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
+injection E as -> ->;exfalso;exact(YNX(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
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
Lemma checked_prefix {F} mark keys p target:prefix_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ YB0 keys s u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
intros Q root start s t ret R E;destruct(Yg9 _ _ _ _ Q _ _ _ _ _ R E)as(u&last&_&T&K&Run);exists u,last;auto.
Qed.
Lemma Yzo {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last).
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
Lemma YC4 {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v last,eval s e=Some v/\ shape_of v=sh/\ reached root start q(set_var k v s) /\ evaluate(q,set_var k v s)=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as ->_.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|exact Body].
Qed.
End QaN.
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
Import QN QT Qe3.
Import Ast.
Import QdP Q8U Qa6.
Import option.
Import Qa0M Qa0e QfC QrT.
Import SourceSemantics Parameters.
Import Qa1 Qax.
Import GasLimit.
Import Qam Qa0M.
Definition YTc smaller(a b:word 64) :=if(if smaller:bool then w2n a<? w2n b else w2n b<? w2n a)then a else b.
Lemma YadB {F} (smaller:bool) (s:state 64 F)a b:Ya s(strlit "a")a ->Ya s(strlit "b")b ->checks s(Yh(if smaller then guestFn_min else guestFn_max)) (fun _=>False) (fun v=>v=ValWord(YTc smaller a b)).
Proof.
intros A B;destruct smaller;unfold Yh,YTc;cbn[guestFn_min guestFn_max body];apply Ya82,Ya83.
all:try(intros w G nz;apply Ya86;intros v V;change(FLOOKUP(locals s) (strlit "a")=Some v)in V;rewrite A in V;injection V as<-).
all:try(intro G;apply Ya84,Ya86;intros v V;change(FLOOKUP(locals s) (strlit "b")=Some v)in V;rewrite B in V;injection V as<-).
all:cbn[eval]in G;rewrite A,B in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;match type of G with context[if ?c then _ else _]=>destruct c end;try reflexivity;try discriminate G;injection G as<-;contradiction.
Qed.
Definition YadC smaller:=strlit(if smaller:bool then "min" else "max").
Lemma YadD smaller:FLOOKUP Yi(YadC smaller)=Some([(strlit "a",One);(strlit "b",One)],(Yh(if smaller then guestFn_min else guestFn_max),One)).
Proof. destruct smaller;vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YadE {F} smaller a b pc ls sh(s t:state 64 F)value:lookup_code Yi(YadC smaller) [ValWord a;ValWord b]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->value=ValWord(YTc smaller a b).
Proof.
intros L E;unfold lookup_code in L;rewrite YadD in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(YadB smaller entry _ _ _ _ _ _ E).
- change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "b")=Some(ValWord b));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YadF smaller a b:w2n(YTc smaller a b)= (if smaller then N.min else N.max) (w2n a) (w2n b).
Proof. destruct smaller;unfold YTc;[destruct(N.ltb_spec(w2n a) (w2n b))|destruct(N.ltb_spec(w2n b) (w2n a))];lia. Qed.
Definition YadG:exp 64:=panLang.Load One(increment(strlit "tx") (n2w 144)).
Lemma YadH {F} (s t:state 64 F)limit regular state_gas requested value:code s=Yi ->eval s(Ybb(strlit "be")8)=Some(ValWord limit) ->eval s(Ybb(strlit "bo")0)=Some(ValWord regular) ->eval s(Ybb(strlit "bo")8)=Some(ValWord state_gas) ->eval s YadG=Some(ValWord requested) ->w2n regular<=w2n limit ->w2n state_gas<=w2n limit ->evaluate(Yh guestFn_check_transaction,s)=(Some(panSem.Return value),t) ->N.min 16777216(w2n requested)+w2n regular<=w2n limit/\ w2n requested+w2n state_gas<=w2n limit.
Proof.
intros C Limit Reg State Req ROk SOk E;unfold Yh in E;cbn[guestFn_check_transaction body]in E.
Ltac peel E v V:=let u:=fresh "u" in let Body:=fresh "Body" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&V&Body&_);clear E;rename Body into E.
peel E x X;change(eval s(Ybb(strlit "be")8)=Some x)in X;rewrite Limit in X;injection X as<-.
peel E r R;peel E sg Sgas;peel E blob Bl;peel E gas G.
Ltac gas_difference V key limit H:=match type of V with eval ?st(Op Sub[Var Local ?var;?ld])=Some ?v=>assert(Loaded:eval st ld=Some(ValWord key))by exact H;assert(Block:eval st(Var Local var)=Some(ValWord limit))by(cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);let expr:=fresh in let ex:=fresh in remember ld as expr in Loaded,V;remember(Var Local var:exp 64)as ex in Block,V;cbn[eval extra.OPT_MMAP]in V;rewrite Loaded,Block in V;change(Some(ValWord(limit-key)%w)=Some v)in V;injection V as<-;clear Loaded Block end.
gas_difference R regular limit Reg;gas_difference Sgas state_gas limit State.
assert(Arg:eval s YadG=Some gas).
{ unfold YadG,increment in G|-*;cbn[eval extra.OPT_MMAP set_var set_locals locals]in G|-*;rewrite !FLOOKUP_UPDATE in G;exact G. }
rewrite Req in Arg;injection Arg as<-.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&capped&z&final&Args&Look&Call&Body&_).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite C in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YadE true(n2w 16777216)requested _ _ _ st z capped Look Call)as ->end.
destruct(YNV _ _ _ _ _ _ _ Body)as(Regular&Continue).
destruct(YNV _ _ _ _ _ _ _ Continue)as(Storage&_).
Ltac budget_comparison H:=let Bound:=fresh "Bound" in destruct(YP7 _ _ _ H)as(? & ? &Left&Right&Bound);cbn[eval set_var set_locals locals]in Left,Right;repeat rewrite FLOOKUP_UPDATE in Left,Right;cbn in Left,Right;injection Left as<-;injection Right as<-.
budget_comparison Regular;budget_comparison Storage.
rewrite YadF in*.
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
Definition YadI:list(exp 64) := [Op Sub[Var Local(strlit "used_before_refund");Var Local(strlit "tx_state_gas_nat")];RField 2(Var Local(strlit "intrinsic"))].
  Inductive gas_rows {F} :N ->N ->N ->N ->Prop:= |no_charges:gas_rows 0 0 0 0|add_charge(s t:state 64 F)before state_gas floor args p ls sh charged gross work regular storage:Ya s(strlit "used_before_refund")before ->Ya s(strlit "tx_state_gas_nat")state_gas ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->extra.OPT_MMAP(eval s)YadI=Some args ->lookup_code Yi(strlit "max")args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord charged)),t) ->gas_rows gross work regular storage ->gas_rows(w2n before+gross) ((w2n before-w2n state_gas)+work) (w2n charged+regular) (w2n state_gas+storage).
End Qa3E.
Module Qdb.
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
Import QT QU Qam QaH Qa6 QeQ Qa3D Qa3E QZ Qaj QcY.
Open Scope N_scope.
Definition accumulate offset key:=Store(YfK(strlit "bo")offset) (Op Add[Ybb(strlit "bo")offset;Var Local key]).
Definition YadJ tail:=DecCall(strlit "tx_regular_gas")One(strlit "max")YadI(Seq(accumulate 0(strlit "tx_regular_gas")) (Seq(accumulate 8(strlit "tx_state_gas_nat"))tail)).
Fixpoint find_binding(key:mlstring) (p:prog 64) :option(prog 64) :=match p with|DecCall k _ _ _ b=>if decide(k=key)then Some p else find_binding key b|Dec _ _ _ b|Seq _ b=>find_binding key b|_=>None end.
Definition YadK:=find_binding(strlit "tx_regular_gas").
Definition charge_tail:prog 64:=match YadK(Yh guestFn_process_transaction)with|Some(DecCall _ _ _ _(Seq _(Seq _ tail)))=>tail|_=>Skip end.
Lemma YadL {F} (s t:state 64 F)bo offset key delta:FLOOKUP(globals s) (strlit "bo")=Some(ValWord bo) ->Ya s key delta ->evaluate(accumulate offset key,s)=(None,t) ->exists old,Yj s bo offset=panSem.Word old/\ Yj t bo offset=panSem.Word(old+delta)%w/\ (forall x,x<>(bo+n2w offset)%w ->memory t x=memory s x).
Proof.
intros Bo D E;pose proof(YdJ _ _ _ offset Bo)as P.
destruct(Yug _ _ _ _ E)as(v&V).
destruct(YBi _ _ _ _ V)as(a&b&A&B& ->).
change(FLOOKUP(locals s)key=Some(ValWord b))in B;rewrite D in B;injection B as<-.
exists a;split;[exact(Ym0 _ _ _ _ P A)|exact(proj2(YbS _ _ _ _ _ _ P V E))].
Qed.
Lemma YadM {F} : @Y3Y F(strlit "max").
Proof. eapply(Ya8k no_reads);[exact(YadD false)|apply YhD|reflexivity]. Qed.
  End Qdb.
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
Import QU Qa3D QT QN QJ Qdb.
Open Scope N_scope.
Definition loc k:exp 64:=Var Local(strlit k).
Definition sub x y:exp 64:=Op Sub[x;y].
Definition split_launch tail:=Dec(strlit "execution_gas")One(sub(loc "gas") (loc "intrinsic_gas")) (Dec(strlit "regular_budget")One(sub(Const(n2w 16777216)) (RField 0(loc "intrinsic"))) (DecCall(strlit "mgas")One(strlit "min") [loc "regular_budget";loc "execution_gas"] (Dec(strlit "reservoir")One(sub(loc "execution_gas") (loc "mgas"))tail))).
Definition launch_tail:=match find_binding(strlit "mgas") (Yh guestFn_process_transaction)with|Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail|_=>Skip end.
Fixpoint declaration_named(key:mlstring) (p:prog 64) :option(prog 64) :=match p with Dec k _ _ b=>if decide(k=key)then Some p else declaration_named key b|DecCall _ _ _ _ b|Seq _ b=>declaration_named key b|_=>None end.
Lemma YadN {F} (s:state 64 F)a b:Ya s(strlit "a")a ->Ya s(strlit "b")b ->evaluate(Yh guestFn_min,s)=(Some(panSem.Return(ValWord(YTc true a b))),empty_locals s).
Proof.
intros A B;unfold Yh;cbn[guestFn_min body].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n;unfold YTc.
destruct(w2n a<? w2n b);cbn;rewrite ?A,?B;reflexivity.
Qed.
Definition YadO(gas intrinsic regular:word 64) :=YTc true(n2w 16777216-regular)%w(gas-intrinsic)%w.
Definition YadP(gas intrinsic regular:word 64) := ((gas-intrinsic)-YadO gas intrinsic regular)%w.
Lemma YadQ gas intrinsic regular:w2n intrinsic<=w2n gas ->w2n regular<=16777216 ->w2n(YadO gas intrinsic regular)=N.min(16777216-w2n regular) (w2n gas-w2n intrinsic) /\ w2n(YadO gas intrinsic regular)+w2n(YadP gas intrinsic regular)+w2n intrinsic=w2n gas.
Proof.
intros Paid Cap;assert(E:w2n(gas-intrinsic)%w=w2n gas-w2n intrinsic)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(B:w2n(n2w 16777216-regular)%w=16777216-w2n regular).
{ rewrite word_sub_w2n by(apply WORD_LS;exact Cap);reflexivity. }
assert(M:w2n(YadO gas intrinsic regular)=N.min(16777216-w2n regular) (w2n gas-w2n intrinsic))by(unfold YadO;rewrite YadF,B,E;reflexivity).
split;[exact M|];unfold YadP;rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
  Theorem reached_split {F} (s:state 64 F)tail gas intrinsic regular:code s=Yi ->clock s<>0 ->Ya s(strlit "gas")gas ->Ya s(strlit "intrinsic_gas")intrinsic ->eval s(RField 0(loc "intrinsic"))=Some(ValWord regular) ->exists u,reached(split_launch tail)s tail u/\ Ya u(strlit "mgas") (YadO gas intrinsic regular) /\ Ya u(strlit "reservoir") (YadP gas intrinsic regular).
Proof.
intros C Clock G I Reg.
set(exec:=(gas-intrinsic)%w).
set(budget:=(n2w 16777216-regular)%w).
set(s1:=set_var(strlit "execution_gas") (ValWord exec)s).
set(s2:=set_var(strlit "regular_budget") (ValWord budget)s1).
set(ls:=FEMPTY|+ (strlit "a",ValWord budget) |+ (strlit "b",ValWord exec)).
set(entry:=set_locals ls(dec_clock s2)).
set(s3:=set_var(strlit "mgas") (ValWord(YadO gas intrinsic regular)) (set_locals(locals s2) (empty_locals entry))).
set(s4:=set_var(strlit "reservoir") (ValWord(YadP gas intrinsic regular))s3).
assert(Exec:eval s(sub(loc "gas") (loc "intrinsic_gas"))=Some(ValWord exec))by(cbn[sub loc eval extra.OPT_MMAP];rewrite G,I;reflexivity).
assert(R:eval s1(RField 0(loc "intrinsic"))=Some(ValWord regular)).
{ unfold loc,s1;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Reg. }
assert(Budget:eval s1(sub(Const(n2w 16777216)) (RField 0(loc "intrinsic")))=Some(ValWord budget)).
{ remember(RField 0(loc "intrinsic"))as e in R|-*;cbn[sub eval extra.OPT_MMAP];rewrite R;reflexivity. }
assert(Args:extra.OPT_MMAP(eval s2) [loc "regular_budget";loc "execution_gas"]=Some[ValWord budget;ValWord exec])by(unfold s2,s1,loc;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Call:entry_call s2(strlit "min") [loc "regular_budget";loc "execution_gas"] (Yh guestFn_min)ls One).
{ exists[ValWord budget;ValWord exec];split;[exact Args|];split;[|exact Clock].
unfold lookup_code;change(code s2)with(code s);change(strlit "min")with(YadC true);rewrite C,(YadD true);match goal with|-context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite Yes end;reflexivity. }
assert(Run:evaluate(Yh guestFn_min,entry)= (Some(panSem.Return(ValWord(YadO gas intrinsic regular))),empty_locals entry)).
{ apply YadN;unfold Ya,entry,ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Bank:eval s3(sub(loc "execution_gas") (loc "mgas"))=Some(ValWord(YadP gas intrinsic regular)))by(unfold s3,s2,s1;cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
exists s4;split.
- unfold split_launch;eapply reached_child;[|exact(dec_run _ _ _ tail s3 _ Bank eq_refl)].
eapply reached_child;[|exact(continuation_run _ _ _ _ _ s2 _ ls _ _ _ Call Run eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ s1 _ Budget eq_refl)].
eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ s _ Exec eq_refl)].
- unfold Ya,s4,s3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qdc.
Module QbJ.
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
Import QT QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qam Qa6.
Local Opaque evaluate.
Import Qaj Qa2P Qa2S.
Inductive local_info:=Typed(sh:shape) |ExactWord(w:word 64) |EitherWord(a b:word 64).
Definition YadR(i:local_info) (value:v 64) :=match i with|Typed sh=>shape_of value=sh|ExactWord w=>value=ValWord w|EitherWord a b=>value=ValWord a \/value=ValWord b end.
Definition YadS {F} (s:state 64 F) (env:fmap mlstring local_info) :=forall key i,FLOOKUP env key=Some i ->exists value,FLOOKUP(locals s)key=Some value/\ YadR i value.
Lemma YadT {F} (s t:state 64 F)env key v i:YadS s env ->YadR i v ->YadS(set_var key v(set_locals(locals s)t)) (env|+ (key,i)).
Proof.
intros Old I k j;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[->|diff];[intros[= <-];eauto|apply Old].
Qed.
Lemma YadU {F} key sh f args p(s t:state 64 F)out:evaluate(DecCall key sh f args p,s)=(Some(panSem.Return out),t) ->exists v(mid last:state 64 F),shape_of v=sh/\ code mid=code s/\ evaluate(p,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return out),last) /\ Yx last=Yx t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]mid]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[Shape _];apply bool_decide_spec in Shape.
destruct(evaluate(p,_))as[r last]eqn:R;intros[= -> <-];do 3 eexists;split;[exact Shape|split;[exact(evaluate_code_invariant _ _ _ _ B)|split;[exact R|reflexivity]]].
Qed.
Definition YadV {F} (rest:prog 64) (s t:state 64 F)out:=exists(entry last:state 64 F)access vz mem delta,code entry=code s/\ (access=n2w 100 \/access=n2w 3000) /\ Ya entry(strlit "access_cost")access/\ Ya entry(strlit "vz")vz/\ FLOOKUP(locals entry) (strlit "x")=Some(panSem.RStruct[ValWord mem;ValWord delta]) /\ evaluate(YaTG rest,entry)=(Some(panSem.Return out),last) /\ Yx last=Yx t.
Definition YadW {F} (env:fmap mlstring local_info)p rest:=forall(s t:state 64 F)out,YadS s env ->evaluate(p,s)=(Some(panSem.Return out),t) ->YadV rest s t out.
Lemma YadX {F} (s t u z:state 64 F)rest out:code u=code s ->Yx t=Yx z ->YadV rest u t out ->YadV rest s z out.
Proof.
intros C Eq(entry&last&a&vz&m&d&Ce&Facts).
exists entry,last,a,vz,m,d;rewrite<-C,<-Eq;auto.
Qed.
Lemma YadY {F} env key sh f args q rest: @YadW F(env|+ (key,Typed sh))q rest -> @YadW F env(DecCall key sh f args q)rest.
Proof.
intros IH s t out M Run;destruct(YadU _ _ _ _ _ _ _ _ Run)as(v&mid&last&shape&C&Next&Data).
eapply(YadX s last _ t rest out);[exact C|exact Data|].
exact(IH _ _ _(YadT s mid env key v(Typed sh)M shape)Next).
Qed.
Lemma YadZ {F} env key sh e q rest i: (forall(s:state 64 F)v,eval s e=Some v ->shape_of v=sh ->YadR i v) -> @YadW F(env|+ (key,i))q rest -> @YadW F env(Dec key sh e q)rest.
Proof.
intros info IH s t out M Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate Run].
destruct(evaluate(q,_))as[r u]eqn:Next;injection Run as -> <-.
eapply(YadX s u _ _ rest out);[reflexivity|reflexivity|].
exact(IH _ _ _(YadT s s env key v i M(info s v V(eq_sym Shape)))Next).
Qed.
Lemma Yada {F} env g tag arg q rest: @YadW F env q rest -> @YadW F env(Seq(If g(Raise tag arg)panLang.Skip)q)rest.
Proof.
intros IH s t out M Run;destruct(YNV _ _ _ _ _ _ _ Run)as[_ Tail];exact(IH s t out M Tail).
Qed.
Lemma Yadb {F} env key g a b q rest:FLOOKUP env key=Some(ExactWord a) -> @YadW F(env|+ (key,EitherWord a b))q rest -> @YadW F env(Seq(If g(Assign Local key(panLang.Const b))panLang.Skip)q)rest.
Proof.
intros Known IH s t out M Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[v]| | ]|];try discriminate Run.
destruct(bool_decide _)eqn:Z;cbn[negb]in Run.
- rewrite(evaluate_eqn panLang.Skip)in Run;apply(IH s t out);[|exact Run].
intros k j;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|diff];[|apply M].
intros[= <-];destruct(M _ _ Known)as(x&K& ->);exists(ValWord a);split;auto;left;reflexivity.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _);try discriminate Run.
exact(IH _ t out(YadT s s env key(ValWord b) (EitherWord a b)M(or_intror eq_refl))Run).
Qed.
Lemma YfC(x:v 64) :shape_of x=One ->exists w,x=ValWord w.
Proof. destruct x as[[w]| | ];cbn[shape_of];try discriminate;intros _;exists w;reflexivity. Qed.
Lemma YIH(x:v 64) :shape_of x=Comb[One;One] ->exists a b,x=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct x as[w|xs|nm fs];try discriminate;destruct xs as[|a[|b[|c rest]]];try discriminate.
cbn[shape_of list.MAP];intros[=A B];destruct(YfC _ A)as[u ->],(YfC _ B)as[v ->];eauto.
Qed.
Lemma Yadc {F} env rest:FLOOKUP env(strlit "access_cost")=Some(EitherWord(n2w 100) (n2w 3000)) ->FLOOKUP env(strlit "vz")=Some(Typed One) ->FLOOKUP env(strlit "x")=Some(Typed(Comb[One;One])) -> @YadW F env(YaTG rest)rest.
Proof.
intros A V X s t out M Run;destruct(M _ _ A)as(access&L&RA),(M _ _ V)as(vz&K&SV),(M _ _ X)as(pair&P&SP).
destruct(YfC _ SV)as[w ->],(YIH _ SP)as(m&d& ->).
destruct RA as[->| ->];[exists s,t,(n2w 100),w,m,d|exists s,t,(n2w 3000),w,m,d];repeat split;auto.
Qed.
Ltac check_fee_path:=lazymatch goal with| |- @YadW _ _(Dec(strlit "transfer_cost")_ _ _)_=>apply Yadc;vm_compute;reflexivity| |- @YadW _ _(Dec _ _(panLang.Const ?w)_)_=>eapply YadZ with(i:=ExactWord w);[intros ? ? [= <-]_;reflexivity|check_fee_path] | |- @YadW _ _(Dec _ ?sh _ _)_=>eapply YadZ with(i:=Typed sh);[intros ? ? _ H;exact H|check_fee_path] | |- @YadW _ _(DecCall _ _ _ _ _)_=>apply YadY;check_fee_path| |- @YadW _ _(Seq(If _(Raise _ _)_)_)_=>apply Yada;check_fee_path| |- @YadW _ _(Seq(If _(Assign _ _ _)_)_)_=>apply Yadb with(a:=n2w 100);[vm_compute;reflexivity|check_fee_path]end.
End QbJ.
Module Qwa.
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
Import QT QN QU Qa1 Qam QjF QbJ Qep QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Lemma Yadd {F} (s t:state 64 F)a b pc ls sh v:code s=Yi ->lookup_code(code s) (strlit "add_sat") [ValWord a;b]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n a<=w2n w.
Proof.
intros C L Run.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eapply YaL2;[|exact Run];unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord a)) |+ (strlit "b",b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yade:prog 64:=If(Cmp NotEqual(RField 1(Var Local(strlit "dc"))) (Const(n2w 0))) (Assign Local(strlit "cost") (Const(n2w 18446744073709551615))) (Call(Some(Some(Local,strlit "cost"),None)) (strlit "add_sat") [Var Local(strlit "cost");RField 0(Var Local(strlit "dc"))]).
Definition Yadf rest:=DecCall(strlit "cost")One(strlit "add_sat") [log_base_expr;RField 0(Var Local(strlit "x"))] (Seq Yade(Seq(Call(Some(None,None)) (strlit "charge_gas") [Var Local(strlit "cost")])rest)).
Definition Yadg:=match Yh guestFn_op_log with|DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ rest))))))))=>rest|_=>panLang.Skip end.
Lemma Yadh {F} (s t:state 64 F)ret:evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->exists ev before,FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord before) /\ Yj s ev 64=panSem.Word before.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&Read&_).
change(eval s(Ybb(strlit "ev")64)=Some v)in Read.
destruct(FLOOKUP(globals s) (strlit "ev"))as[[[ev]| | ]|]eqn:G;try solve[cbn[Ybb YfK eval extra.OPT_MMAP]in Read;rewrite G in Read;discriminate Read].
exists ev;pose proof(YdJ s _ ev 64 G)as A.
unfold Ybb in Read;cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(memory s(ev+n2w 64)%w)as[before]eqn:B;exists before;split;[reflexivity|split;[|exact B]].
unfold Ybb;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite B;reflexivity|contradiction].
Qed.
End Qwa.
Module QlR.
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
Import QT QN QU QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT.
Definition Yadi key:=panLang.Load One(QU.increment key(n2w 128)):exp 64.
Lemma Yadj {F} (s:state 64 F)key msg:Ya s key msg ->eval s(Cmp Lower(Const(n2w 1024)) (Yadi key))=Some(ValWord(n2w 0)) ->exists depth,Yj s msg 128=panSem.Word depth/\ w2n depth<=1024.
Proof.
intros K G;destruct(YP7 _ _ _ G)as(c&depth& [= <-] &Read&Bound).
exists depth;split;[exact(Ym0 _ _ _ _(QU.Ybh s _ _ _ K)Read)|exact Bound].
Qed.
Definition YgJ:=match Yh guestFn_start_child with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition Yadk:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
End QlR.
Module Qkl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qax Qaz QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1 QfC Qas QcE.
Lemma Yadl {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCr eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,lookup_code(code s)f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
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
match type of E with context[evaluate(YaCr _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCr _ _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;eapply YaCs;[exact H|exact I].
Qed.
Lemma YML {F} key(s t:state 64 F)v:evaluate(panLang.Return(Var Local key),s)=(Some(panSem.Return v),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _);[destruct(_<=?_)|];intros H;try discriminate H;injection H as _<-;reflexivity. Qed.
Lemma Yadm {F} (s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->YaUS s(Yh guestFn__decode_witness_node_mpt)fp.
Proof.
intros M P O v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yadl _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply YML in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(YaUU entry hp fp sp M P O _ _ Run)end.
Qed.
Lemma Yadn {F} (s t:state 64 F)hp fp sp v:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->exists hp',YaH t hp' fp sp/\ YbA hp' fp sp.
Proof.
intros M Ptr Ord E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yadl _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(Yadm entry hp fp sp M Ptr Ord _ _ Run)as(hp' &sp' &Pp&Op)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdE _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YML in Finish;subst endst.
exists hp';split.
- change(YaH done0 hp' fp sp);destruct Pp as(H&P&_);unfold YaH;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- destruct Op as(Base&Limit&_&_&_&Ah&_);destruct Ord as(_&_&Low&Order&Hi&_&Af&As).
destruct Pp as(_&_);unfold YbA in*;repeat split;assumption||tauto.
Qed.
End Qkl.
Module QBS.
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
Import QT QN QU Qa1 Qam QjF QbJ Qep QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QaM QaH QlW QxK QeQ Qkl Qao Qa6.
Definition Yado:=match Yh guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Fixpoint after_stores(n:nat) (p:prog 64) :=match n,p with S k,Seq(Store _ _)q=>after_stores k q|_,_=>p end.
Definition Yadp:=after_stores 13 Yado.
Definition message_slot off:=QU.increment(strlit "m") (n2w off).
Definition Yadq:=match Yadp with Seq _(Seq _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Yadr(m addr:word 64) (offsets:list N):=forall k,List.In k offsets ->addr<>(m+n2w k)%w.
Lemma local_store_frame {F} (s t:state 64 F)m key val off:Ya s(strlit "m")m ->Ya s key val ->evaluate(Store(message_slot off) (Var Local key),s)=(None,t) ->locals t=locals s/\ Yj t m off=panSem.Word val/\ forall a,a<>(m+n2w off)%w ->memory t a=memory s a.
Proof.
intros M V E;destruct(Ybl _ _ _ _ E)as(Loc&_).
split;[exact Loc|];exact(proj2(YbS s t(message_slot off) (Var Local key)_ val(Ybh s _ _ _ M)V E)).
Qed.
Lemma Yads {F} (s t:state 64 F)m stat disable ret:Ya s(strlit "m")m ->Ya s(strlit "stat")stat ->Ya s(strlit "disable_pre")disable ->evaluate(Yadq,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\ forall a,Yadr m a[144;152;160;168] ->memory t a=memory s a.
Proof.
intros M S D E.
destruct(YcY _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(local_store_frame _ _ _ _ _ 144 M S Put)as(Lu&_&U).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Put1&Tail1).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact M).
pose proof(YaXL _ _ _ _ _(Ybh u _ _(n2w 152)Mu)Put1)as V.
destruct(Ybl _ _ _ _ Put1)as(Lv&_).
destruct(YcY _ _ _ _ _ _ Tail1)as(w&Put2&Tail2).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact Mu).
pose proof(YaXL _ _ _ _ _(Ybh v _ _(n2w 160)Mv)Put2)as W.
destruct(Ybl _ _ _ _ Put2)as(Lw&_).
destruct(YcY _ _ _ _ _ _ Tail2)as(z&Put3&End).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Dw:Ya w(strlit "disable_pre")disable)by(unfold Ya;rewrite Lw,Lv,Lu;exact D).
destruct(local_store_frame _ _ _ _ _ 168 Mw Dw Put3)as(Lz&_&Z).
pose proof(Yuw _ _ _ _ End)as R;change(FLOOKUP(locals z) (strlit "m")=Some ret)in R;rewrite Lz,Mw in R;injection R as<-.
apply YML in End;subst t;split;[reflexivity|];intros a P.
change(memory z a=memory s a);rewrite Z,W,V,U by(apply P;cbn;auto);reflexivity.
Qed.
Lemma Yadt {F} (s t:state 64 F)m parent transfer static disable ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Ya s(strlit "transfer")transfer ->Ya s(strlit "is_static")static ->Ya s(strlit "disable_pre")disable ->evaluate(Yadp,s)=(Some(panSem.Return ret),t) ->exists d,Yj s parent 128=panSem.Word d/\ ret=ValWord m/\ Yj t m 128=panSem.Word(d+n2w 1)%w/\Yj t m 136=panSem.Word transfer/\ forall a,Yadr m a[128;136;144;152;160;168] ->memory t a=memory s a.
Proof.
intros M P T S D E.
destruct(YcY _ _ _ _ _ _ E)as(u&Write&Tail).
destruct(Yug _ _ _ _ Write)as(val&V).
destruct(YBi _ _ _ _ V)as(d&one&Read& [= <-] & ->).
pose proof(Ym0 _ _ _ _(Ybh s _ _(n2w 128)P)Read)as Old.
destruct(YbS _ _ _ _ _ _(Ybh s _ _(n2w 128)M)V Write)as(_&New&Other).
destruct(Ybl _ _ _ _ Write)as(Lu&_).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact M).
assert(Tu:Ya u(strlit "transfer")transfer)by(unfold Ya;rewrite Lu;exact T).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Put&Tail1).
destruct(local_store_frame _ _ _ _ _ 136 Mu Tu Put)as(Lv&Sent&Vfr).
destruct(returned_decl _ _ _ _ _ _ _ Tail1)as(st&last&Init&Body& ->).
change(FLOOKUP(locals v) (strlit "is_static")=Some st)in Init;rewrite Lv,Lu,S in Init;injection Init as<-.
set(entry:=set_var(strlit "stat") (ValWord static)v)in*.
assert(Me:Ya entry(strlit "m")m/\ Ya entry(strlit "stat")static/\ Ya entry(strlit "disable_pre")disable)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv,Lu;repeat split;assumption||reflexivity).
destruct Me as(Me&Se&De).
assert(Result:exists k(z:state 64 F),Ya z(strlit "m")m/\ Ya z(strlit "stat")k/\ Ya z(strlit "disable_pre")disable/\ memory z=memory v/\ evaluate(Yadq,z)=(Some(panSem.Return ret),last)).
{ rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval entry _)as[[[flag]| | ]|]in Body;try discriminate Body;destruct(negb _)in Body.
- rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body;destruct(is_valid_value _ _ _ _)in Body;[|discriminate Body].
exists(n2w 1),(set_var(strlit "stat") (ValWord(n2w 1))entry);repeat split;try exact Body;try reflexivity;unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Body;exists static,entry;repeat split;assumption||reflexivity. }
destruct Result as(k&z&Mz&Kz&Dz&Mem&B).
destruct(Yads _ _ _ _ _ _ Mz Kz Dz B)as(Ret&Frame).
exists d;split;[exact Old|split;[exact Ret|]];split.
- change(memory last(m+n2w 128)%w=panSem.Word(d+n2w 1)%w);rewrite Frame,Mem,Vfr;[exact New|frame_offsets|intros i[<-|[<-|[<-|[<-|[]]]]];frame_offsets].
- split;[|intros a Free].
+change(memory last(m+n2w 136)%w=panSem.Word transfer);rewrite Frame,Mem;[exact Sent|intros i In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets].
+change(memory last a=memory s a);rewrite Frame,Mem,Vfr,Other;try reflexivity;try(apply Free;cbn;auto 8).
intros i InTail;apply Free;right;right;exact InTail.
Qed.
Lemma Yadu {F} (s t:state 64 F)m parent transfer static disable ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Ya s(strlit "transfer")transfer ->Ya s(strlit "is_static")static ->Ya s(strlit "disable_pre")disable ->evaluate(Yadp,s)=(Some(panSem.Return ret),t) ->exists d,Yj s parent 128=panSem.Word d/\ ret=ValWord m/\ Yj t m 128=panSem.Word(d+n2w 1)%w/\ forall a,Yadr m a[128;136;144;152;160;168] ->memory t a=memory s a.
Proof.
intros M P T S D E;destruct(Yadt s t m parent transfer static disable ret M P T S D E)as(d&Old&Ret&Depth&_&Rest);exists d;auto.
Qed.
End QBS.
Module Qa4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN Qdc QBS QZ Qa6 QU Qam QJ.
Open Scope N_scope.
Definition Yadv:=map strlit["mgas";"reservoir"].
Definition Yadw(p:prog 64) :=match p with Seq(Store(Op Add[Var Local base;Const off]) (Var Local k))_=>bool_decide(base=strlit "m") && (w2n off=?40) &&bool_decide(k=strlit "mgas") |_=>false end.
Definition Yadx tail:=Seq(Store(message_slot 40) (loc "mgas")) (Seq(Store(message_slot 48) (loc "reservoir"))tail).
Definition Yady:=match prefix_target Yadw Yadv launch_tail with|Some(Seq _(Seq _ tail))=>tail|_=>Skip end.
Lemma Yadz {F} (s:state 64 F)key off rhs t:evaluate(Store(increment key off)rhs,s)=(None,t) ->exists m,Ya s key m.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body increment eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s)key)as[[[m]|vs|tag vs]|]eqn:V;try discriminate.
intros;exists m;exact V.
Qed.
Example launch_to_stores_with_gas:prefix_target Yadw(Yadv++[strlit "gas"])launch_tail=Some(Yadx Yady).
Proof. reflexivity. Qed.
Theorem Yae0 {F} root(start s t:state 64 F)reg bank ret:reached root start launch_tail s ->Ya s(strlit "mgas")reg ->Ya s(strlit "reservoir")bank ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)m,reached root start Yady u/\ FLOOKUP(locals u)(strlit "gas")=FLOOKUP(locals s)(strlit "gas") /\ Ya u(strlit "m")m/\ Yj u m 40=panSem.Word reg/\ Yj u m 48=panSem.Word bank/\ evaluate(Yady,u)=(Some(panSem.Return ret),last).
Proof.
intros R Reg Bank E;destruct(checked_prefix _ _ _ _ launch_to_stores_with_gas _ _ _ _ _ R E)as(v&last&Reach&Slots&Run).
destruct(YcY _ _ _ _ _ _ Run)as(x&First&More).
destruct(YcY _ _ _ _ _ _ More)as(u&Second&End).
destruct(Yadz _ _ _ _ _ First)as(m&M).
assert(G:Ya v(strlit "mgas")reg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Reg).
assert(B:Ya v(strlit "reservoir")bank)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Bank).
destruct(local_store_frame _ _ _ _ _ _ M G First)as(L&Gas&_).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite L;exact M).
assert(Bx:Ya x(strlit "reservoir")bank)by(unfold Ya;rewrite L;exact B).
destruct(local_store_frame _ _ _ _ _ _ Mx Bx Second)as(L' &Reservoir&Other).
assert(D:(m+n2w 40)%w<>(m+n2w 48)%w)by(intro Eq;apply(proj1(Ydy m 40 48 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
exists u,last,m;split.
- eapply reached_child;[eapply reached_child;[exact Reach|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- split;[rewrite L',L;exact(Slots _(or_intror(or_intror(or_introl eq_refl))))|].
split;[unfold Ya;rewrite L';exact Mx|];split;[unfold Yj;rewrite Other by exact D;exact Gas|auto].
Qed.
Theorem Yae1 {F} root(start s t:state 64 F)reg bank ret:reached root start launch_tail s ->Ya s(strlit "mgas")reg ->Ya s(strlit "reservoir")bank ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)m,reached root start Yady u/\ Ya u(strlit "m")m/\ Yj u m 40=panSem.Word reg/\ Yj u m 48=panSem.Word bank/\ evaluate(Yady,u)=(Some(panSem.Return ret),last).
Proof.
intros R G B E;destruct(Yae0 _ _ _ _ _ _ _ R G B E)as(u&last&m&Site&_&Ptr&Reg&Bank&End_).
exists u,last,m;auto.
Qed.
Import Qax Qdb QN QT.
Definition YnH(p:prog 64) :=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "process_message_call") |_=>false end.
Definition Yd0:=match find_binding(strlit "out")Yady with|Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YcO:=DecCall(strlit "out")One(strlit "process_message_call") [loc "m"]Yd0.
Example constructed_message_call:prefix_target YnH[strlit "m"]Yady=Some YcO.
Proof. reflexivity. Qed.
Lemma Ymf {F} root(s:state 64 F)p t:reached root s p t ->code t=code s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;first[eapply evaluate_code_invariant;eassumption|match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(evaluate_code_invariant _ _ _ _ E)end].
Qed.
Theorem Yae2 {F} (s t:state 64 F)reg bank ret:code s=Yi ->Ya s(strlit "mgas")reg ->Ya s(strlit "reservoir")bank ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists(funded caller entry done_:state 64 F)m out,reached launch_tail s Yady funded/\ Yj funded m 40=panSem.Word reg/\ Yj funded m 48=panSem.Word bank/\ reached Yady funded YcO caller/\ Ya caller(strlit "m")m/\ Ya entry(strlit "msg")m/\ memory entry=memory caller/\ evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return out),done_).
Proof.
Local Opaque launch_tail Yady YcO Yi.
intros C G B Run.
destruct(Yae1 _ _ _ _ _ _ _(reached_root _ s)G B Run)as(funded&last&m&R&M&Gas&Bank&More).
destruct(checked_prefix _ _ _ _ constructed_message_call _ _ _ _ _(reached_root _ funded)More)as(caller&last' &Reach&Slots&Bind).
assert(Mc:Ya caller(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&out&z&rest&Args&L&Call&_).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Mc in Args;injection Args as<-.
rewrite(Ymf _ _ _ _ Reach),(Ymf _ _ _ _ R),C in L.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
Local Opaque guestFn_process_message_call Yh evaluate.
unfold lookup_code in L. rewrite Fn in L. destruct(_&&_)%bool in L;[|discriminate L]. injection L as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>exists funded,caller,st,z,m,out end.
split;[exact R|];split;[exact Gas|];split;[exact Bank|];split;[exact Reach|];split;[exact Mc|].
split;[reflexivity|split;[reflexivity|exact Call]].
Qed.
End Qa4.
Module Q8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhO Qa3D Qaj QcY Qrn Qbq.
Open Scope N_scope.
Lemma Yae3 {F} : @Y3Y F(strlit "validate_transaction").
Proof.
set(env:=fold_left YaEw(map strlit["u256_fits_word";"validate_transaction"])YaMl).
assert(Base:@read_env F YaMl)by(exact(Ypf YaEw(@read_env F) (@YaEx F)_ _(@YhD F))).
assert(Env:@read_env F env)by(exact(Ypf YaEw(@read_env F) (@YaEx F)_ _ Base)).
apply Env;vm_compute;reflexivity.
Qed.
End Q8G.
Module Qaf.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QfW QJ QT QN.
Open Scope N_scope.
Section Effects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition Yae4 p:=forall s t r,reached root start p s ->evaluate(p,s)=(r,t) ->memory t addr=memory s addr.
Definition cell_calls allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->lookup_code Yi f vs=Some(p,(ls,rt)) ->Yae4 p.
Hypothesis Code:code start=Yi.
Lemma YJ p s:reached root start p s ->code s=Yi.
Proof.
intros R;induction R;[exact Code|];rewrite<-IHR;destruct H;try reflexivity;first[eapply evaluate_code_invariant;eassumption|match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(evaluate_code_invariant _ _ _ _ E)end].
Qed.
Lemma cell_loop g b:Yae4 b ->Yae4(While g b).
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
Lemma Yae5 special writes allow:cell_calls allow -> (forall p,special p=true ->Yae4 p) -> (forall a e,writes a e=true ->Yae4(Store a e)) ->forall p,effect_body special writes allow p=true ->Yae4 p.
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
Import QaN.
Fixpoint checked_to_mark(mark:prog 64->bool)allow(p:prog 64) :=if mark p then true else match p with|Seq a b=>arithmetic_body allow a&&checked_to_mark mark allow b|Dec _ _ _ b=>checked_to_mark mark allow b|DecCall _ _ f _ b=>allow f&&checked_to_mark mark allow b|_=>false end.
End Qaf.
Module QuV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qom.
Open Scope N_scope.
Definition Yae6 {F} (p:prog 64) :=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->memory t=memory s.
Lemma Yae7 {F} a b: @Yae6 F a -> @Yae6 F b -> @Yae6 F(Seq a b).
Proof.
intros A B s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[o u]eqn:First;destruct o;[injection E as<- <-;exact(A _ _ _ First)|].
rewrite(B _ _ _ E);exact(A _ _ _ First).
Qed.
Lemma Yae8 {F} k a e: @Yae6 F(ShMemStore k a e).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[x]| | ]|],(eval s e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try solve[injection E as<- <-;reflexivity]end;destruct(ffi.call_FFI _ _ _ _);injection E as<- <-;reflexivity.
Qed.
Lemma Yae9 {F} f a b c: @Yae6 F(ExtCall f a b c(panLang.Const(n2w 0))).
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
Theorem YaeA {F}:@Yae6 F(Yh guestFn_trap_with).
Proof.
unfold Yh;cbn[guestFn_trap_with body];repeat apply Yae7;try apply Yae8;try apply Yae9.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(finite_map.FLOOKUP _ _);try solve[injection E as<- <-;reflexivity];destruct(eval s(Var Local(strlit "code")));try solve[injection E as<- <-;reflexivity];destruct(_&&_)%bool;injection E as<- <-;reflexivity.
Qed.
End QuV.
