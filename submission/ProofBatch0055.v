From Candidate Require Import ProofBatch0006 ProofBatch0001 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0011 ProofBatch0004 ProofBatch0037 ProofBatch0008 ProofBatch0043 ProofBatch0021 ProofBatch0030 ProofBatch0012 ProofBatch0054 ProofBatch0028 ProofBatch0013 ProofBatch0024 ProofBatch0046 ProofBatch0023 ProofBatch0025 ProofBatch0026 ProofBatch0035 ProofBatch0022 ProofBatch0036 ProofBatch0029 ProofBatch0014 ProofBatch0032 ProofBatch0018 ProofBatch0038 ProofBatch0041 ProofBatch0039 ProofBatch0040 ProofBatch0031 ProofBatch0033 ProofBatch0034 ProofBatch0042 ProofBatch0020 ProofBatch0047 ProofBatch0044 ProofBatch0045 ProofBatch0053 ProofBatch0049 ProofBatch0051 ProofBatch0052 ProofBatch0050 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module QaaR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QaZm QaZn QaZo QaZp QaZq QWa QaaO QaZT QaZS QaaQ QaJt QaAm Qaa QJ.
Lemma Yd39 depth m tab saved:
Yaa m tab 56=n2w 0 ->
exists n,rollback_pass_bound 1 depth m tab saved=Some n/\(n<=1)%nat.
Proof.
intro Empty;cbn[rollback_pass_bound];destruct(w2n(Yaa m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End QaaR.

Module QCq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMu Qa1 QgM Q5c QaaP QaaQ QaaR QX4 Qbz QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yd3A(F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=Yd34 tab nodes order cap;holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same[Empty|(s&root&count&live&tag& <- &T)].
- left;unfold Yaa in*;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(Yd35 s other tab nodes order root bytes count cap live tag T Same).
Defined.
End QCq.

Module QaaS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h QlV QaEo Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2.
Lemma Yd3B tab nodes order cap a:
YlW tab nodes order cap ->Yd34 tab nodes order cap a ->
w2n tab<=w2n a/\w2n a+8<=w2n order+(cap+1)*8.
Proof.
intros(H&N&O) [(off&Small& ->)|[(i&off&I&Small& ->)|(i&I& ->)]].
- rewrite Yq by(pose proof(w2n_lt nodes);lia);lia.
- assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yq7 nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)I ltac:(lia)),Off;lia.
- rewrite(YMy order i cap O I);lia.
Qed.

Theorem Yd3C {F}(s t:state 64 F)aa hp ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->Yd2d s aa ->
Ya s(strlit "key_len")(n2w 52) ->Ya s(strlit "cap")(n2w 16) ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp/\exists an ao ac sk sn so,
fresh_layout t hp sk sn so(n2w 0)52 56 16(n2w 1) /\Yd6 t hp/\
Ybcc t sk sn so 16/\owned_below(Yd3A F aa(n2w 20)an ao ac)hp/\
holds(YbBn(Yd3A F aa(n2w 20)an ao ac)(Yd3A F hp(n2w 52)sn so 16))(memory t).
Proof.
intros M Hp0 Base Limit Al(ac&ak&an&ao&pos&next& ((Lay&Head) &root&live&tag& [Route Journal] &Before) &Back&Rest)K C Run.
apply aligned_iff in Al.
change(w2n hp mod 8=0)in Al.
destruct(YbWV s t hp 52 56 16 ret M Hp0 Base Limit Al K C ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Run)as(-> &sk&sn&so&Storage&H&Empty).
destruct Back as(_&_&_&h&Hp&End&_);change(Yo s h)in Hp;unfold Yo in Hp;rewrite Hp0 in Hp;injection Hp as<-.
pose proof(proj1 Lay)as Range;pose proof(proj1 Storage)as Range2.
assert(Below:owned_below(Yd3A F aa(n2w 20)an ao ac)hp).
{ intros a Read;pose proof(Yd3B _ _ _ _ _ Range Read);lia. }
split;[reflexivity|exists an,ao,ac,sk,sn,so;split;[exact(conj Storage H)|split;[exact Empty|]]].
assert(Init:YaJ 0(globals s))by(exists hp;split;[exact Hp0|lia]).
pose proof(Y14 s t _ _ 0 Ybch M Init Run(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(YbcZ s t hp(n2w 52)(n2w 16)_(proj1 M)Hp0 Limit K C ltac:(reflexivity)Run)as Arrays.
split;[exact(Ybcd t hp sk sn so(n2w 0)52 56 16 Storage Arrays Top)|split;[exact Below|split]].
- intros a A B;pose proof(Below a A);pose proof(Yd3B _ _ _ _ _ Range2 B);lia.
- split.
+apply(YbBp _ hp(memory s));[|exact Below|right;exists s,root,pos,live,tag;auto].
exact(Ybn8 s t hp(ValWord hp)M Hp0 Limit Run).
+left;unfold Yaa;change(memory t(hp+n2w 56)%w=Word(n2w 0))in Empty;rewrite Empty;reflexivity.
Qed.
End QaaS.

Module QaaT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS.
Definition Yd3D:=match Ybdx with Seq _(DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
Lemma Yd3E:Ybdx=Seq panLang.Skip(DecCall(strlit "ak")One(strlit "htab_new")
[Const(n2w 52);Const(n2w 16)]Yd3D).
Proof. reflexivity. Qed.
Theorem Yd3F {F}(s t:state 64 F)aa hp:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->Yd2d s aa ->
Ya s(strlit "aa")aa ->
follows_route[seq_second;binding_tail]Ybdx s Yd3D t ->
Ya t(strlit "aa")aa/\Ya t(strlit "ak")hp/\exists an ao ac sk sn so,
fresh_layout t hp sk sn so(n2w 0)52 56 16(n2w 1) /\Yd6 t hp/\
Ybcc t sk sn so 16/\owned_below(Yd3A F aa(n2w 20)an ao ac)hp/\
holds(YbBn(Yd3A F aa(n2w 20)an ao ac)(Yd3A F hp(n2w 52)sn so 16))(memory t).
Proof.
intros M Hp Base Lim Al Table Aa Path;rewrite Yd3E in Path;destruct Path as(q&v& [= <-] &Skip&b&z& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Call;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end;
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;try discriminate Look.
injection Look as BP LS RT;subst.
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?u) |- _=>
destruct(Yd3C entry u aa hp v M Hp Base Lim Al Table eq_refl eq_refl E)as(-> &an&ao&ac&sk&sn&so&Ready&Empty&Back&Below&Pair)end.
split;[apply Yat;[discriminate|exact Aa]|split;[apply YaS|exists an,ao,ac,sk,sn,so;exact(conj Ready(conj Empty(conj Back(conj Below Pair))))]].
Qed.
End QaaT.

Module QaaU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaCH QaaT Qaa4 QaCI QaCJ.
Definition Yd3G:=match Yd3D with Seq _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Yuk:=match Yd3G with Seq(Call _ _[_;k;_])_=>k|_=>Const(n2w 0)end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";Yuk;Const(n2w 1)].
Example storage_iteration_syntax:Yd3G=Seq storage_set Ybcp.
Proof. reflexivity. Qed.

Definition Yd3H {F}(s:state 64 F)tab cap keys nodes order pos next:=
Y28 s tab keys nodes order 52 56 cap pos next/\Ybcc s keys nodes order cap/\2<=cap/\0<w2n next<=cap+1/\w2n pos<=cap/\w2n next=2*w2n pos/\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,Yd3H s tab cap keys nodes order pos next.

Local Opaque Yuk.
Theorem Yd3I {F}(s t:state 64 F)tab keys nodes order:
mapped s ->Ya s(strlit "ak")tab ->fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) ->
Yd6 s tab ->Ybcc s keys nodes order 16 ->evaluate(storage_set,s)=(None,t) ->
storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Ak(Lay&H)Empty Back E.
pose proof(Ybce s t storage_set None keys nodes order 16(Ybci _)M Back E(or_introl eq_refl))as Bt.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yuk;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Ak in Args;destruct(eval s Yuk);[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look.
2:discriminate Look.
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbWh en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body)as(_&Ready).
pose proof(Yd2O en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body)as Parent.
split.
- exists 16,keys,nodes,order,(n2w 1),(n2w 2);split.
+split;[exact(proj1(YbcU mid tab keys nodes order 52 56 16 ltac:(lia)Ready))|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _:word 64=>n2w 416);split;[split|intros i ->;change(0<1<2);lia].
*split;[exact(YbbJ mid tab keys nodes order 52 56 16 ltac:(lia)Ready)|split;[apply YbbL|apply YbbM]].
*exact(Yd2P mid tab keys nodes order 52 56 16 ltac:(lia)Ready Parent).
+split;[exact Bt|change(2<=16/\0<2<=17/\1<=16/\2=2*1/\exists half,16=2*half);repeat split;try lia;exists 8;reflexivity].
- intros cell Low;apply(YbcK en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body);left;exact Low.
Qed.
End QaaU.

Module QaaV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 QaaC Qaa2 Qaa1 QaaD QlA QaaU.
Local Opaque Yuk.
Lemma Yd3J {F}(s t:state 64 F)tab cap keys nodes order pos next key:
mapped s ->Ya s(strlit "ak")tab ->Yd3H s tab cap keys nodes order pos next ->
w2n next+1<=cap ->w2n pos<cap ->eval s Yuk=Some(ValWord key) ->
YzG tab order cap key 52 ->w2n key+52<=dimword 64 ->
evaluate(storage_set,s)=(None,t) ->
storage_layout t tab/\forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Fused&Back&Min&Nonzero&Count&Occupancy&Even)Room Pos K Sep Fit E.
destruct Fused as(Fresh&root&live&tag& [Route Link] &Before).
assert(Ready:YvD s tab keys nodes order 52 56 cap pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(Ybce s t(storage_set)None keys nodes order cap(Ybci _)M Back E(or_introl eq_refl))as Bt.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yuk;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(YbcE en mid tab keys nodes order pos 52 56 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Out.
pose proof(Yd2b en mid tab keys nodes order pos 52 56 cap root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Sep Fit Before M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Routed.
pose proof(Yd2E en mid tab keys nodes order pos 52 56 cap root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Linked.
pose proof(proj1(proj1 Fresh))as(_&_&Lim);change(w2n Yz)with 2952790016 in Lim.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd2H mid tab keys nodes order root 52 56 pos next cap live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists cap,keys,nodes,order,pos,next;split;[split;[exact F0|exists root,live,tag;auto]|exact(conj Bt(conj Min(conj Nonzero(conj Count(conj Occupancy Even)))))].
+destruct(Yd2F mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd2F mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+exists cap,keys,nodes,order,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
*split;[exact F1|];eexists _,_,_;split;[exact New|];intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*split;[exact Bt|repeat split;try exact Even;lia].
- intros cell Low;apply(YbcT en mid tab keys nodes order pos 52 56 cap next _ key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body).
left;exact Low.
Qed.
End QaaV.

Module QaaW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF Q5D QyH QXv Qmj QiO QaS QlA Q5T QaaE QaaG QaaC QaaU.
Local Opaque Yuk.
Lemma Yd3K {F}(s t:state 64 F)tab cap keys nodes order pos next key heap:
mapped s ->Ya s(strlit "ak")tab ->
Yd3H s tab cap keys nodes order pos next ->(cap<w2n next+1 \/cap<=w2n pos) ->
eval s Yuk=Some(ValWord key) ->w2n key+59<=w2n tab ->sourceBase<=w2n tab ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->aligned 3 heap ->
evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa Table Full K KeyLow Base Hp Floor Lim Ah E.
assert(Ready:YvD s tab keys nodes order 52 56 cap pos next).
{ destruct Table as((F0&r&l&g& [Route Link] &Before) &_);split;[exact F0|exists r,l,g;auto]. }
destruct Table as(Both&Back&Min&Bounds&Count&Occupancy& (half&Even)).
pose proof(Ybce s t(storage_set)None keys nodes order cap(Ybci _)M Back E(or_introl eq_refl))as Bt.
destruct Back as(Ak&An&Ao&h&Hh&End&Limit);unfold Yo in Hp;rewrite Hp in Hh;injection Hh as<-.
assert(Init:YaJ 0(globals s))by(exists heap;split;[exact Hp|lia]).
pose proof(Y14 s t _ _ 0(Ybci _)M Init E(or_introl eq_refl))as Top.
assert(KB:sourceBase<=w2n keys)by(pose proof Ready as(((_&L&_) &_) &_);lia).
assert(Edge:w2n next=cap)by lia;assert(Pos:w2n pos<cap)by lia.
assert(Sep:YzG tab order cap key 52)by(right;lia).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yuk;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- destruct(Yd2k en mid tab heap keys nodes order pos 52 56 7 cap next(panSem.Word(n2w 1))key ret Both ltac:(lia)Edge Pos Hp Lim KB Ak An Ao Ah End eq_refl Min ltac:(lia)M eq_refl eq_refl eq_refl(or_introl(or_intror(or_introl eq_refl)))Body)as[Hit|(ns&ord&Insert&Storage)].
+exists cap,keys,nodes,order,pos,next;unfold Yd3H;split;[exact Hit|];split;[exact Bt|repeat split;try lia;exists half;exact Even].
+exists(2*cap),heap,ns,ord,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;unfold Yd3H;split;[exact Insert|];split;[exact(Ybcd mid tab heap ns ord _ 52 56(2*cap) (proj1(proj1 Insert))Storage Top)|].
pose proof Ready as((((_&_&High) &_) &_) &_);change(w2n Yz)with 2952790016 in High.
assert(N1:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;try lia;exists cap;reflexivity.
- intros cell Low;apply(YbvN en mid tab heap keys nodes order pos 52 56 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body).
exact Low.
Qed.
End QaaW.

Module QaaX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Definition Yd3L(p:prog 64):=match p with
|Seq panLang.Skip(DecCall k _ f _ _)=>bool_decide(k=strlit "ak") &&bool_decide(f=strlit "htab_new")
|panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "ak") &&bool_decide(f=strlit "htab_set")
|_=>false end.
Example storage_writers_exclusion:forallb(YaG Yd3L writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_init_exclusion:forallb(YaG Yd3L Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd3M {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Yd3L p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT Yd3L Yje storage_init_exclusion YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel Yd3L storage_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaaX.

Module QaaY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS Qa1 QaaT QaaU QaaV QaaW QaaX Qhm.
Definition storage_table_state {F}(s:state 64 F)tab:=
(exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\Yd6 s tab/\Ybcc s keys nodes order 16) \/storage_layout s tab.

Lemma Yd3N {F}(start s t:state 64 F)tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start storage_set s ->
mapped s ->Ya s(strlit "ak")tab ->sourceBase<=w2n tab ->storage_table_state s tab ->
eval s Yuk=Some(ValWord key) ->w2n key+59<=w2n tab ->evaluate(storage_set,s)=(None,t) ->
storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Map Base At M Ak Below[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Table)]Key Fit Run.
- exact(Yd3I s t tab keys nodes order M Ak Fresh Empty Back Run).
- destruct(N.le_gt_cases(w2n next+1)cap)as[Room|Full].
+destruct(N.lt_ge_cases(w2n pos)cap)as[Pos|Over].
*apply(Yd3J s t tab cap keys nodes order pos next key M Ak Table Room Pos Key);[right;lia|pose proof(w2n_lt tab);lia|exact Run].
*destruct Table as(_&_&Min&Front&Pos&Occ&Even);lia.
+destruct(Yd3M start s storage_set Map Base eq_refl At)as(hp&Hp&_&Lim&Al).
assert(Floor:w2n tab+88<=w2n hp).
{ destruct Table as(((((H&N&O) &_) &_) &_) & (_&_&_&h&Hh&End&_) &_);unfold Yo in Hp;rewrite Hp in Hh;injection Hh as<-;lia. }
exact(Yd3K s t tab cap keys nodes order pos next key hp M Ak Table(or_introl Full)Key Fit Below Hp Floor Lim Al Run).
Qed.

Lemma Yd3O {F}(start s t:state 64 F)tab array count j:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd3G s ->
mapped s ->Ya s(strlit "ak")tab ->sourceBase<=w2n tab ->storage_table_state s tab ->
Ya s(strlit "al_keys")array ->Ya s YuQ(n2w j) ->j<count ->w2n array+52*count+7<=w2n tab ->
evaluate(Yd3G,s)=(None,t) ->
Ya t(strlit "ak")tab/\Ya t YuQ(n2w(j+1)) /\storage_layout t tab/\
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Map Base Site M Ak Low Table A I J Bound Run;rewrite storage_iteration_syntax in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_set,s))as[[r|]u]eqn:Call in Run;[discriminate|].
assert(Key:eval s Yuk=Some(ValWord(Ygp array(n2w j)52)))by(exact(Yus s(strlit "al_keys")YuQ array(n2w j)52 A I)).
assert(Fit:w2n(Ygp array(n2w j)52)+59<=w2n tab).
{ unfold Ygp;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(Yd3N start s u tab _ Map Base(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Ak Low Table Key Fit Call)as(Layout&Keep).
pose proof(YhE _ _ _ _ Call)as Loc.
assert(Iu:Ya u YuQ(n2w j))by(unfold Ya;rewrite Loc;exact I).
rewrite evaluate_eqn in Run;cbn[Ybcp evaluate_body]in Run;rewrite(Ybd u YuQ _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate].
rewrite word_add_n2w;split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Ak]|split;[apply YaS|split;assumption]].
Qed.
End QaaY.

Module QaaZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaT QaaU QaaV QaaW QaaX Qhm QaaY.
Definition storage_guard:=Cmp Less(Var Local YuQ)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard Yd3G.
Definition Yd3P:=match Yd3D with Seq _(Seq _ b)=>b|_=>panLang.Skip end.
End QaaZ.

Module Qaaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaZ QaaT QaaY QaaU QaEo QQb.
Definition Yd3Q(hp:word 64) (old:Yyy):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End Qaaa.

Module QDF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa1 Qbz Qaaa QdM QaaY.
Definition Yd3R {F}(s:state 64 F) (aa ak hp:word 64):=
exists ks ns ord cap pos next sn so sc,
Yd2c s aa cap ks ns ord pos next/\w2n ord+(cap+1)*8<=w2n ak/\
YlW ak sn so sc/\w2n so+(sc+1)*8<=w2n hp/\holds(Yd3A F ak(n2w 52)sn so sc)(memory s).
End QDF.

Module QiU.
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

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD QaZX QaAB QcA Qad QaZY QaZZ QaZa QCK Qah Qbz QDF.
Definition Yd3S(name:funname):=existsb(fun f=>bool_decide(name=f))
[strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";
strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")Yd3S)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")Yd3S(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YUN {F}(s t:state 64 F)parent kind msg hp fp sp ret:
mapped s ->Ybh s ->YaL s hp fp sp ->YbI hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
Yo t hp/\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
exists child,ret=ValWord child/\scratchStart<=w2n child/\YdS child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:Y8 s)by(exists hp,fp,sp;auto).
pose proof(Yap _ _ opening_heap_table(Yh guestFn_frame_open,s) (proj1 Map)opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp&Fp&Sp);destruct Order as(_&Limit&InitialFloor&Ord&_).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child/\scratchStart<=w2n child/\YdS child).
{
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yd0f entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:Y8 v)by exact(YbQo entry u _ Map Arenas New Logic.I).
destruct(YbQp v z child parent kind msg ret Cv Av Arena(YaXb _ _ _ _(Cont:Yqb entry)New))
as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(Yd1M v z child parent kind msg ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New))as(ptr2&Cur2&Gap&Written);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
rewrite Cur in Cur2;injection Cur2 as<-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(Yd1H entry u msg fp sp(Yaa(memory s)msg 120)(Yaa(memory s)msg 40)(Yaa(memory s)msg 48) (ValWord child)Map Arenas Empty eq_refl Fp Sp Ord Sep Room
(Ybp s msg 120)
Fit(Ybp s msg 40)
(Ybp s msg 48)New a Below).
}
exact(conj Ht Post).
Qed.
End QiU.

Module Qmb.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp Qe3 Qbz QiU QcA.
Definition YgX {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart/\w2n te+200<=w2n msg/\
Yj s msg 8=panSem.Word te/\Yj s te 152=panSem.Word(n2w 0).
Theorem YXI input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg,Ya x(strlit "msg")msg ->w2n msg+176<=scratchStart ->
Yj t child 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfs en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWn en t _ Run)as Strict.
pose proof(Y3l start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Y9X in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye9 v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L.
pose proof(YGi en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(YS1 en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Fit(Ybp en msg 40)(Ybp en msg 48)Run)as(ch&_&Ret&_&_&Field&_).
injection Ret as<-.
destruct(YUN en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exact(conj Field Keep).
Qed.
Theorem Yd3T input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->YgX x msg te ->
Yj t child 112=panSem.Word msg/\YgX t msg te/\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named(Sized&OrderEnv&Link&Zero).
destruct(YXI input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field&Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Link|rewrite Yq by(pose proof(w2n_lt msg);unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem Yd3U input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->YgX x msg te ->
Yj t child 112=panSem.Word msg/\YgX t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(Yd3T input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field&Env&_);auto.
Qed.
End Qmb.

Module QNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY.
Definition empty_root {F}(s:state 64 F)child:=exists msg te,Yj s child 112=panSem.Word msg/\YgX s msg te.
Lemma Yd3V {F}(s b:state 64 F)msg:
caller_path(Yn0(strlit "frame_open"))root_open b Ych s ->Ya s(strlit "msg")msg ->
Ya b(strlit "msg")msg/\memory b=memory s.
Proof.
intros Path Msg;pose proof(Y4E _ _ _ _ _ Path)as Steps.
change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]
(Seq YbQO YbQM)s root_open b)in Steps.
destruct Steps as(x&u& [= <-] &Guard&x1&v& [= <-] &Skip&x2&w& [= <-] &Parent&x3&z& [= <-] &Cont&_& <-).
inversion Guard;subst;match goal with E:evaluate(YbQO,_)=(None,_) |- _=>apply YbQS in E;subst end.
unfold YbQM in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbQL in Parent;inversion Parent;subst;unfold YbQK in Cont;inversion Cont;subst.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End QNE.

Module QJ7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw QaM Qpy QAo QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC Qad QaNU QaNV Qw5 QbI Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Theorem Y8s input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->
exists te,sourceBase<=w2n te/\w2n te+200<=w2n msg/\w2n msg+176<=scratchStart/\
Yj last msg 8=panSem.Word te/\Yj last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YcQy start last C Site)as(sys&mid&ex&ef&ptr&ev&mark&after&Root&Route&_&_&_&Target&_).
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YP _ _ C _ _ Root)Route);exact Target. }
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdO _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
destruct(YcRl input ctxt s0 k en ptr D At T)as(te&Te&Low&Top&Al&Zero&Next&Gap).
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;
destruct(Ybvn st _ _(proj1 Map)B)as(base&Old&Ret&Keep);
change(Yo en base)in Old;unfold Yo in Old,Next;rewrite Next in Old;injection Old as<-;
destruct(YbSA st _ _(proj1 Map)Arena B)as(m&Eqm&Region);rewrite Ret in Eqm;injection Eqm as<-;subst end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")(Yab te(n2w 200)))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(m:=Yab te(n2w 200))in*.
assert(Tb:Ya entry(strlit "te")te)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te).
assert(Range:w2n m+176<=scratchStart)by(destruct Region as(hp&fp&sp&Ptr&Order' &Bound);destruct Order' as(_&Hi&_);change(w2n hp<=scratchStart)in Hi;lia).
assert(Room:w2n m+176<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n m+176<=2952790016)in Range;lia).
set(slot:=(te+n2w 152)%w).
assert(A:w2n slot=w2n te+152)by(unfold slot;rewrite Yq by lia;reflexivity).
assert(Z:memory entry slot=panSem.Word(n2w 0)).
{ unfold entry;cbn[set_var set_locals memory];rewrite Keep by lia;exact Zero. }
assert(Fact:YcRx te slot(panSem.Word(n2w 0))false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(YcS8 te slot(panSem.Word(n2w 0))entry last m Fact Rest)as(_&Ml&_&_&Field&_&Clean).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exists te;auto 6.
Qed.
End QJ7.

Module QyC.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Q8M Qqv Qjq QaF QQ7 QdR QaBO.
Definition Yd3W(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition Yd3X:=Cmp NotEqual(Ykn(strlit "te")152)(Const(n2w 0)).
Definition Yd3Y:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If Yd3X Yd3Y Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(YaG Yd3W Y5D)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd3Z {F}(s:state 64 F)te w:
Ya s(strlit "te")te ->Yj s te 152=panSem.Word(n2w 0) ->
eval s Yd3X=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold Yd3X in Test;cbn[eval]in Test.
destruct(eval s(Ykn(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(YKK s _ _ val R)as(p&P&Read);unfold Ya in P,Te;rewrite Te in P;injection P as<-.
rewrite V in Read;injection Read as<-;now injection Test.
Qed.
Lemma Yd3a {F}(s t:state 64 F)te site:
code s=Yi ->Ya s(strlit "te")te ->Yj s te 152=panSem.Word(n2w 0) ->
reached depth_authorizations s site t ->Yd3W site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ Yd3X=Some(ValWord ?w) |- _=>rewrite(Yd3Z _ te w Te V H)in Tail end.
exact(YaT _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition Yd3b:=match YboT with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:YboT=Dec(strlit "te")One(Ykn(strlit "msg")8)
(Seq depth_authorizations Yd3b).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site Yd3W Y5D Yd3b=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd3c {F}(en t:state 64 F)ev msg te site:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaY en site t ->Yd3W site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[reflexivity|];inversion Edge;subst.
- exact(YaT _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[reflexivity|];unfold YboU in E;inversion E;subst.
match goal with H:eval en _=Some _|- _=>rewrite(YeI en ev 112 msg Ev De Msg)in H;injection H as<- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(Bind:Ya ms(strlit "msg")msg)by(unfold ms,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(Ykn(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold Ykn in H;cbn[eval]in H;rewrite(Ybd ms _ _(n2w 8)Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(Yj en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _|- _=>pose proof(Read _ H)as ->end.
destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[reflexivity|];inversion Step';subst.
+refine(Yd3a(set_var(strlit "te")(ValWord te)ms)t te site C _ Zero Rest);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YaT _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
Qed.
End QyC.

Module Q0e.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Theorem Yd3d input ctxt s0 k before out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YcSt start lower ->
reached QG.entry_call start Yfc before ->Ya before(strlit "out")out ->lower<=clock before ->
YcSK before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Yd0S start before out C Parent Out)as(call&en&ret&msg&Site&Msg&Enter&In&Run&Frame&Mem&T&Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(YH7 start call msg(lower+1)M B Site U P ltac:(lia)Msg)as(ptr&Low&Region&Value).
assert(R:Ypq en msg/\ Yj en msg 24=panSem.Word ptr).
{ change(Ypq(Yl en)msg/\Yj(Yl en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R&V).
assert(Packet:YcSK ret out).
{ refine(Yd0U en ret msg ptr out(YP _ _ C _ _ Enter)In R V Low Run _).
intros x mid frame At Call Cut;pose proof(Yn _ _ _ _ _ _ Enter At)as Root.
destruct(YcSQ start x mid Ych frame lower M B U P(or_introl eq_refl)Root Call ltac:(lia))as(Floor&Fit&_).
destruct(YcSu input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp&fp&X&Y&Bound&Al&Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp&fp&H&Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End Q0e.

Module Q5p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe3 Qi3 Qr6 QdQ Qac QY QaO QN QT QJ Qaf QfF Qoe QaZR QaJR Qag Qdk Qg7 QaJp Qa3 QU Qam.
Open Scope N_scope.


Definition Yd3e:=Yh guestFn_state_restore.






Local Opaque evaluate Yi Yd3e.
End Q5p.

Module QrA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qi1 Qdi Qhu Qe6.
Local Opaque YdI evaluate guestAst Yi.
Import QuJ.
Lemma YLG {F}(s t:state 64 F)q hp fp sp:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->follows_route YoZ Yhm s q t ->
let next:=Yab hp(n2w 96)in YaL t next fp sp/\YbI next fp sp/\w2n hp+96<=w2n next/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite YbS6 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS5 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;
destruct(YAw _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS4 in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS2,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YPd st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS3 in Decl;inversion Decl;subst;split;[unfold YaL;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End QrA.

Module QTh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw QaM Qpy QAo QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC Qad QaNU QaNV Qw5 QbI Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaNW QaNX Qf1 QaNY Q41 QdL.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context(slot:N)(slot_range:56<=slot<=80).
Definition Yd3f(early:bool)(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\Ypq s msg/\
Yj s msg slot=Yj entry msg slot/\(early=true ->locals s=locals entry/\globals s=globals entry).
Definition Yd3g early ds p:=forall s last,Yd3f early s ->follows_route ds p s Yhe last ->Yj last msg slot=Yj entry msg slot.
Lemma value_store early off e ds b:
(early=true/\ off+8<=slot/\List.In e YcSA \/slot<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->
Yd3g early ds b ->Yd3g early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map&M&Region&Old&Eq) (q&u& [= <-] &Edge&Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybj _ _ _ _ W)as(L&G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YQ;eassumption|split;[unfold Ya;now rewrite L|split;[eapply YZP;eassumption|split]]].
- destruct Region as(hp&fp&sp&Ptr&Ord&End);pose proof(w2n_lt hp)as Top;rewrite<-Old;unfold Yj.
destruct Bound as[(-> &Small&Member)|Large].
+destruct(Eq eq_refl)as(Le&Ge).
destruct(YLh _ _ s u None _ 8(Ybd s _ msg(n2w off)M)
ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_&Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+apply(YrW s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybd _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma Yd3h early key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->
Yd3g false ds b ->Yd3g early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map&M& (hp&fp&sp&Ptr&Ord&End) &Old&Eq) (q&u& [= <-] &Edge&Tail).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(proj1(YbDE _ _ _ _ _ _ _(msg+n2w slot)%w L Map B))as Frame;
pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma Yd3i early ds b:Skip<>b ->Yd3g early ds b ->Yd3g early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end;eapply More;eassumption.
Qed.
Theorem Yd3j:scalar_inputs entry ->Yd3g true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[YcSA List.In];tauto]]]|discriminate|exact Width|]|
apply Yd3h;[discriminate|discriminate|]|apply Yd3i;[discriminate|]].
intros s last(_&_&_&Old&_) (_& <-);exact Old.
Qed.
End Flag.

Theorem Yd3k {F}(entry last:state 64 F)slot(slot_range:56<=slot<=80)msg te target data len be sender c n:
mapped entry ->Ya entry(strlit "m")msg ->Ypq entry msg ->
Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->
Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry Yhe last ->
Yj last msg slot=Yj entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(Yd3j entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in*;cbn[YcSA List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as<-;reflexivity.
Qed.
Lemma Yd3l {F}(s t:state 64 F)ret j:j<22 ->code s=Yi ->Y8 s ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\Ypq t m/\Yj t m(8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(YbSA s t ret C Arena Run)as(m& -> &R).
destruct(Ybvn s t _ C Run)as(p&Hp&V&_);injection V as<-.
destruct Arena as(hp&fp&sp& (H&_) &Ord);unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h&f&a&_&_&Bound);pose proof(w2n_lt h);lia).
destruct(YcS9 s t hp _ C H ltac:(unfold YbI in Ord;tauto)Fit Run)as(_&Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem Yd3m input ctxt s0 k last msg lower j:7<=j<=10 ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Yj last msg(8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Steps))as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YcRn _ _ C At)as(ptr&d&n&c&len&T&Data&Len&Code).
destruct(YcRl input ctxt s0 k en ptr D At T)as(te&Te&_).
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start Qpy.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,YhL s0 key ->YhL u key).
{ intros key H;apply(YqJ _ _ _ _ _ Ru);exact H. }
assert(Be:YhL u(strlit "be"))by(apply Glob;eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:YhL u(strlit "vm_system_address"))by(apply Glob;eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be&Be);destruct Send as(sender&Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;destruct(Yd3l st _ _ j ltac:(lia) (proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Yl6 _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
rewrite(Yd3k entry last(8*j)ltac:(lia)m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QTh.

Module QTk.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QaNS Qdn.
Definition Yd3n {F}(s:state 64 F)msg:=
(exists ptr,sourceBase<=w2n ptr/\Yj s msg 24=panSem.Word ptr/\Yj s msg 32=panSem.Word ptr) /\
forall j,7<=j<=10 ->Yj s msg(8*j)=panSem.Word(n2w 0).
End QTk.

Module QE7.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Q8M Qqv Qjq QaF QQ7 QdR QaBO QyC.
Lemma Yd3o {F}(en s t:state 64 F)ev msg te:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaY en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s Yd3X)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run Yd3X Yd3Y Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached YaY en Yd3Y s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached YaY en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(Yd3c en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.

Import Qac.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition Yd3p p:=forall s t,reached YaY en p s ->
evaluate(p,s)=(None,t) ->Yl t=Yl s.
Fixpoint frame_path(p:prog 64):Prop:=
if excludes_site YboX Y5D p then True else match p with
|Dec _ _ _ b=>frame_path b
|Seq a b=>frame_path a/\frame_path b/\
(excludes_site YboX Y5D b=false ->Yd3p a)
|Call(Some(None,None))f _=>Y5D f=true
|_=>False end.
Local Opaque Yi evaluate.
Lemma Yd3q p:frame_path p ->forall s site t,code s=Yi ->
reached YaY en p s ->reached p s site t ->YboX site=true ->Yl t=Yl s.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn[frame_path]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(Ya2 _ _ _ _ R)as[(_& ->)|(x&u&E&Tail)];try reflexivity;
pose proof(Yfb _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L&Right&Fr);inversion E;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with|- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Lemma Yd3r:Yd3p Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. Qed.
Lemma Yd3s:Yd3p depth_authorizations ->frame_path YaY.
Proof.
intro Auth;change(True/\ (True/\ (True/\ ((Y5D(strlit "prepare_dispatch")=true) /\ True/\ (true=false ->Yd3p(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->Yd3p Skip)) /\ (false=false ->Yd3p depth_authorizations)) /\ (false=false ->Yd3p Skip)).
repeat split;intros;try discriminate;try exact Auth;apply Yd3r.
Qed.
End Paths.
Theorem Yd3t {F}(en st:state 64 F)ev msg te site args:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaY en site st ->YN site(strlit "prepare_dispatch")args ->
Yl st=Yl en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:YboX site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Auth:Yd3p en depth_authorizations).
{ intros s t P E;rewrite(Yd3o en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(Yd3q en YaY(Yd3s en Auth)en site st C(reached_root _ _)At Mark).
Qed.
Import Qck QaT QaEz.
Definition Yd3u(p:prog 64):=match p with
|Dec k One _(Seq(If _(DecCall _ _ f _ _)_)_)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account")
|_=>false end.
Definition Yd3v(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:YBf Yd3u Ymj Yd3v.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:Yd3u YaI=true.
Proof. reflexivity. Qed.
Theorem Yd3w {F}(en st:state 64 F)ev msg te:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaY en YaI st ->Yl st=Yl en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D&Parents).
destruct(Yf8 _ _ _ D Parents YaY en st YaI C eq_refl eq_refl At dispatch_body_marked)
as(site&s&R&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold Yd3v in Name;apply bool_decide_spec in Name;subst f.
exact(Yd3t en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End QE7.

Module Qaab.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Definition Yd3x:exp 64:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).


Lemma Yd3y {F}(s:state 64 F)msg w:
Ya s(strlit "msg")msg ->Yd3n s msg ->eval s YK3=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg((ptr&Low&Cell&Recipient) &_)G.
change(eval s(Cmp Equal YZt(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZt)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIq s _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as<-;rewrite Cell in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma Yd3z {F}(s:state 64 F)msg v:
Ya s(strlit "msg")msg ->Yd3n s msg ->eval s Yd3x=Some v ->v=zero256.
Proof.
intros Msg(_&Values)Read;unfold Yd3x in Read;cbn[eval]in Read;rewrite(Ybd _ _ _ _ Msg)in Read.
change(mem_load(Comb[One;One;One;One])(msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some v)in Read.
cbn[mem_load mem_load_f]in Read.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Read.
repeat rewrite<-WORD_ADD_ASSOC in Read;repeat rewrite word_add_n2w in Read.
change(56+8)with 64 in Read;change(56+(8+8))with 72 in Read;change(56+(8+(8+8)))with 80 in Read.
repeat match type of Read with context[classical_dec ?R]=>destruct(classical_dec R);try discriminate Read end.
pose proof(Values 7 ltac:(lia))as A;pose proof(Values 8 ltac:(lia))as B;pose proof(Values 9 ltac:(lia))as C;pose proof(Values 10 ltac:(lia))as D.
unfold Yj in A,B,C,D;change(8*7)with 56 in A;change(8*8)with 64 in B;change(8*9)with 72 in C;change(8*10)with 80 in D.
rewrite A,B,C,D in Read;now injection Read as<-.
Qed.
Theorem Yd40 {F}(s t:state 64 F)msg pc ls sh vs ret:
code s=Yi ->Ya s(strlit "msg")msg ->Yd3n s msg ->
extra.OPT_MMAP(eval s)[Yd3x]=Some vs ->lookup_code Yi(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s Yd3x)as[x|]eqn:E;try discriminate A.
rewrite(Yd3z s msg x M V E)in A;injection A as<-;exact(YaJi pc ls sh(dec_clock s)t ret C L Run).
Qed.
End Qaab.

Module QL8.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0.
Definition YGe:=match YbR7 with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq _ r)))=>r|_=>Skip end.
Definition Yd41:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition Yd42:=match YbR7 with Seq(If _ a _)_=>a|_=>Skip end.
Definition Yd43:=match YbR7 with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq(If _ a _)_)))=>a|_=>Skip end.
Definition Yd44:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:YbR7=Seq(If YK3 Yd42 Skip)
(Dec(strlit "recipient")One Yd41(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd3x]
(Seq(If Yd44 Yd43 Skip)YGe))).
Proof. reflexivity. Qed.
Local Opaque YGe Yd43 Yd42 YK3 YbR7.
Local Lemma Yd45 {F}(s u:state 64 F)g arm rest q f args:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->YN q f args ->
reached(Seq(If g arm Skip)rest)s q u ->reached rest s q u/\
reached(Seq(If g arm Skip)rest)s rest s.
Proof.
intros Zero Here Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- &_)|(p&st&Edge&Tail)];[contradiction|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(b&t&Branch&Sub)];[contradiction|].
inversion Branch;subst;match goal with E:eval _ _=Some(ValWord ?w) |- _=>rewrite(Zero w E)in Sub end.
lazymatch type of Sub with reached _ ?src _ _=>change(reached Skip src q u)in Sub end;destruct(Ya2 _ _ _ _ Sub)as[(<- &_)|(? & ? &Bad&_)];[contradiction|inversion Bad].
- match goal with E:evaluate(If _ _ _,_)=(None,_) |- _=>pose proof E as Run end.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
specialize(Zero w eq_refl);subst w;cbn in Run.
rewrite(evaluate_eqn Skip)in Run;injection Run as<-.
split;[exact Tail|eapply reached_child;[apply reached_root|apply seq_right_run;assumption]].
Qed.
End QL8.

Module QKg.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac.
Definition Yd46:=local_tail YGe.
Definition Yfh:=match Yd46 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition Yd47 i:=RField i(Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:Yd46=Dec(strlit "code")One(Yd47 0)(Dec(strlit "code_n")One(Yd47 1)
(DecCall(strlit "da")One(strlit "get_delegated_code_address")[Yd47 0;Yd47 1]Yfh)).
Proof. reflexivity. Qed.
Lemma Yd48 {F} name sh e p root(start s t:state 64 F)ret:
reached root start(Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,reached root start p(set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Site Run;destruct(YDe _ _ _ _ _ _ _ _ _ Site Run)as(v&last&Read&_&At&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final);rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma Yd49 {F} : @Qac.Ya8e F _(fun x=>x)(Yh guestFn_get_delegated_code_address).
Proof.
apply(YB9(fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@YaIH F(strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (Yh guestFn_is_valid_delegation)One Fn _).
exact(@Qac.YB9 F _(fun x=>x)(fun _=>false)YaII(Yh guestFn_is_valid_delegation)eq_refl).
Qed.
Theorem YJy {F} root(start s t:state 64 F)msg ret:
code s=Yi ->reached root start Yd46 s ->Ya s(strlit "msg")msg ->
evaluate(Yd46,s)=(Some(panSem.Return ret),t) ->
exists u z,reached root start Yfh u/\Ya u(strlit "msg")msg/\Yl u=Yl s/\evaluate(Yfh,u)=(Some(panSem.Return ret),z) /\Yl t=Yl z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd48 _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd48 _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(YJS _ _ _ _ _ _ _ _ _ _ A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd49 callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End QKg.

Module QAE.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK.
Definition Yd4A(off:N):exp 64:=if off=?0 then Var Local(strlit "r")else increment(strlit "r")(n2w off).
Definition Yd4B(fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e)q=>Seq(Store(Yd4A off)e)q)tail fields.
Definition Yd4C:list(N*exp 64):=[
(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition Yd4D(slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma Yd4E {F}(s:state 64 F)slot off:Ya s(strlit "r")slot ->
eval s(Yd4A off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold Yd4A;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(Ybd _ _ _ _ W)]. Qed.
Lemma Yd4F {F} root(start s t:state 64 F)fields tail slot ret:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->
Ya s(strlit "r")slot ->
(forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->
reached root start(Yd4B fields tail)s ->evaluate(Yd4B fields tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\YvJ(Yd4D slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[Yd4B fold_right]in Run,At.
destruct(YaD(Store(Yd4A off)e)_ s t ret eq_refl Run)as(u&Write&Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w&Scalar).
pose proof(Yd4E s slot off R)as Addr.
pose proof(Yblo _ _ _ _ _ _ Addr Scalar Write)as(_&_&Away).
assert(Same:locals u=locals s/\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as<-;auto|discriminate Write]. }
destruct Same as(L&G);destruct(evaluate_invariants _ _ _ _ Write)as(D&_&B&_).
destruct(IH u(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R)
(fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H))
(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))Tail)as(z&Next&Ev&Lz&Gz&Dz&Bz&Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold Yd4D;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.
End QAE.

Module Qth.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QlH QAE.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)])Skip.
Definition YFw:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition YgQ(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition Yd4G:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma Yd4H {F}(s t:state 64 F)cap:code s=Yi ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->
t=s/\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Ya8B s t _ None C E).
Qed.
Lemma YxY(log n:word 64):w2n n<YbE ->w2n log+YJ<=dimword 64 ->
w2n(YgQ log n)=w2n log+w2n n*32/\ w2n(YgQ log n)+32<=w2n log+YJ.
Proof.
intros N Fit;unfold YgQ,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32||idtac;
change(YbE)with 524288 in*;change(YJ)with 16777216 in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma Yd4I {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s Yd4G=Some(ValWord(YgQ log n)).
Proof. intros G N;cbn[Yd4G eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(YgQ log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yd4J {F}(s:state 64 F)t kc x y:
FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)Yd4C ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L[E|[E|[E|[E|[]]]]];injection E as<- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End Qth.

Module Qaac.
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
Import QT QU Qbf QaO QaC QAE Qth QaN QJ Qac QN QaZ.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One Yd4G(Yd4B Yd4C YFw)).


Theorem Yd4K {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->w2n log+YJ<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\
locals z=locals s|+(strlit "r",ValWord(YgQ log n)) /\
YvJ(fun a=>w2n log<=w2n a<w2n log+YJ)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd4I s log n J N)as Addr.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Shape&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YgQ log n))s)in*.
destruct(YxY log n Room Fit)as(Pos&End).
assert(Sizes:forall off e,List.In(off,e)Yd4C ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Yd4C ->exists v,eval u e=Some(Val v)).
{ eapply(Yd4J en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(Yd4F root start en last Yd4C YFw(YgQ log n)ret Sizes ltac:(lia)
ltac:(apply YaS)Types In Ev)as(z&Next&Final&L&G&D&B&W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold Yd4D;intro Inside;apply Away;lia.
Qed.
End Qaac.

Module QgO.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yd4L:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition Y7o:=Dec(strlit "klen")One Yd4L(Yd0P(Dec(strlit "r")One Yd4G(Yd4B Yd4C YFw))).
Definition Yxi {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Definition YQA {F}(s t:state 64 F)(hp next log:word 64):=
forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Lemma Yd4M {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbE ->w2n log+YJ<=dimword 64 ->
Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Y7o s ->evaluate(Y7o,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\
YQA s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd4K root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
exists z,fin,(Yab hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QgO.

Module Qaad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO.
Lemma Yd4N {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
Y19 s t ->memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp(w_log w) ->
withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old&a&d&e&P&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Gr).
unfold Yo in Hp,P;rewrite Hp in P;injection P as<-.
assert(H:Yczm s t w bo).
{ intros b n cell Header[Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)YJ(or_intror(conj eq_refl eq_refl)));lia. }
refine(Yczp s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(YczE s t hp next(YWQ w bo arr)(Yczo w a d e)Gr(proj1 Span)D B).
intros x Old Away;apply(W x Old);apply(Away(w_log w)YJ);unfold YWQ,Yczi,journal_output_regions;auto 8.
Qed.
End Qaad.

Module Qaae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2.
Lemma Yd4O {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->Yo s hp ->forall b n,YWQ w bo arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(old&a&d&e&P&_&_&_&_&_&_&_&Low&Key&Past&Gap&Fit&Floor&BGap&Bt&Lr&Lw&Ls&End&_)H.
unfold Yo in H,P;rewrite H in P;injection P as<-;change(w2n YG)with 2701132496 in Floor.
intros b n[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in*;change sourceBase with 2701131776 in*;change YJ with 16777216 in*;lia.
Qed.
Lemma Yd4P w bo arr(key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
forall cell,Ycy key 20 cell ->exists b n,YWQ w bo arr b n/\YB b n cell.
Proof.
intros Lo Hi cell(j&J& ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold YWQ,Yczi;auto 8|].
unfold YB;rewrite(Yns key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in*;lia.
Qed.
Theorem Yd4Q {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&_&_&_&_&_&_&_&_&Group).
pose proof(Yd4O s bo arr idx w hp State Hp)as Bounds;pose proof(Yd4P w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=Ymn dest a \/target=Ymn dest d \/target=Ymn dest e ->
(forall q,List.In q others ->Yx target<>Yx q) ->
(forall q,List.In q(target::others) ->List.In q(Yczo w a d e)) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdP t stop(YWQ w bo arr)(YdA target new::others) /\Yczm s t w bo).
{ intros target others Which Diff Included.
assert(Group':YdP s hp(YWQ w bo arr)(target::others))by(exact(YczD _ _ _ _ _ Included Group)).
assert(Addr:Yx target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yau target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(YcTh s t hp(YWQ w bo arr)target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b&n&O&C);exists b,n;split;[left;exact O|exact C])
ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)
as(stop&new&H&A&R&Gr&Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(Yczn _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
YdP t stop(YWQ w bo arr)(Yczo w a' d' e') ->Yczm s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(Yczp s t bo arr idx w hp stop State Hp P A Sz(Yczl s t ret(proj1 M)Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[Ymn Yx]in Eq;lia.
Ltac members:=intros q;cbn[Yczo List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(Ymn(w_bt w)a)[Ymn(w_rd w)d;Ymn(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
exact(Final stop new d e H A Span' G W).
- destruct(Work(Ymn(w_rd w)d)[Ymn(w_bt w)a;Ymn(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
refine(Final stop a new e H A Span' _ W);eapply YczD;[|exact G];members.
- destruct(Work(Ymn(w_wr w)e)[Ymn(w_bt w)a;Ymn(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
refine(Final stop a d new H A Span' _ W);eapply YczD;[|exact G];members.
Qed.
End Qaae.

Module Qaaf.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0 QaZ7 QaS2 QaB Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB.
Definition Yd4R {F}(root s:state 64 F)(floor hp:word 64):=
globals s=globals root|+(strlit "heap_ptr",ValWord hp) /\
forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition Yd4S {F}(root s:state 64 F)floor:=exists base used cap hp,
Ya s(strlit "dep")base/\Ya s(strlit "dep_n")used/\Ya s(strlit "dep_cap")cap/\
deposit_buffer_bounds floor base used cap hp/\Yd4R root s floor hp.
Lemma Yd4T {F}(s t:state 64 F)bo arr idx floor hp:
Yo s floor ->YIH s bo arr idx ->Yd4R s t floor hp ->
w2n floor<=w2n hp<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
YIH t bo arr idx.
Proof.
intros Q(old&buf&bs&tab&H&Sk&Low&Gap& (Bo&Bound& (cap&Pc&Fits&Hi) &Cells) &Rows) (G&W)Size D B.
unfold Yo in Q,H;rewrite Q in H,Pc;injection H as<-;injection Pc as<-.
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz&Dom&V);split;[exact Sz|split;[rewrite D;exact Dom|unfold Yj;rewrite W;[exact V|rewrite Yq by(pose proof(w2n_lt floor);lia);lia]]].
- apply(Ycvo t floor hp bs tab _);[|lia].
apply(YcTS s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma Yd4U {F}(root s t:state 64 F)floor hp next:
Yd4R root s floor hp ->globals t=globals s|+(strlit "heap_ptr",ValWord next) ->
memory t=memory s ->Yd4R root t floor next.
Proof.
intros(G&W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma Yd4V {F}(root s t:state 64 F)floor hp low len:
Yd4R root s floor hp ->globals t=globals s ->w2n floor<=low ->
YdH s t low len ->Yd4R root t floor hp.
Proof. intros(G&W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qaaf.

Module Qaag.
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
Import QT QU QZ QdL QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yd4W:=match Yh guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YVy:=match Yd4W with Seq _ q=>q|_=>Skip end.
Definition YYx:=match Yd4W with Seq p _=>p|_=>Skip end.
Definition Yd4X:=match YVy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YwG:=match Yd4X with Seq _ q=>q|_=>Skip end.
Lemma YSh {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_&&_)%bool eqn:Check;[apply andb_true_iff in Check as(X&_);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma Yd4Y {F}(s t:state 64 F)hp v:
Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(YLh _(Var Local(strlit "nb"))s t None dst 32 E ltac:(lia)Width Run)as(G&W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Qaag.

Module Qaah.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yd4Z:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard Y7o).
Example journal_set_shape:Yh guestFn_jset=Yd4Z.
Proof. reflexivity. Qed.
Lemma Yd4a {F} root(start s t:state 64 F)hp log tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin next n,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbE/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s/\be z=be s/\YQA s z hp next log/\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd4M root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)
as(z&fin&h&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaah.

Module QiX.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QlH QAE Qth QaD Qfd Qgv Qo0 Qaaf Qad QiZ QdI Qbc Qaac.

Import QgO Qaag QbD Qaah Qdb.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition Yd4b:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem YDf {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(Yh guestFn_htab_set)en/\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbE/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\YQA s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(Yd4a root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaD journal_increment(Seq Yd4b(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd4b u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yd4b _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.

Theorem YYa {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(Yh guestFn_htab_set)en/\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbE/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\Yxi s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(YDf root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)
as(en&fin&rv&next&n&Visit&Tail&Frame&Clock&T' &K' &V' &Align&Span&Count&Names&Domain&Byte&Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End QiX.

Module Qaai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab.
Theorem Yd4c {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYa(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y19 s en).
{ intros k Mem;rewrite G;cbn[YwA List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4N s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yd4Q en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(Yl t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End Qaai.

Module Qaaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ QeE QaC QaZK QdS QaQ QbQ QaW QaO QaZM QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qcr QbA QaZL QVj.
Lemma Yd4d {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->Y2N s.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Slot& (Root&Count) &_).
exists(w_ts w),(w_storage w);auto.
Qed.
End Qaaj.

Module Qaak.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY.
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.


Definition Yd4e(P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->
memaddrs t=memaddrs s ->be t=be s ->P s ->P t.






End ReturnPost.
End Qaak.

Module QAa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaaj Qaak Qay Qak QY.
Lemma Yd4f {F} bo arr idx w:@Yd4e F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp&a&d&e&H&Al&Hi&Rest).
apply(Yd4N s t bo arr idx w hp hp St H);[unfold Yo;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition Yd4g name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma YBR {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yan s base off tab ->
eval s(Yd4g name off)=Some(ValWord tab).
Proof.
intros G(D&V);cbn[Yd4g eval extra.OPT_MMAP];rewrite G.
change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yj in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition YDW f:=match f with BlockRead=>Yd4g "bs" 72|TransactionRead=>Yd4g "ts" 8|TransactionWrite=>Yd4g "ts" 16 end.
Definition YI0 w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition Yd4h f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>Yh guestFn_jset|_=>Yh guestFn_htab_set end.
Definition YDV f key v:=Call(Some(None,None))(Yd4h f)[YDW f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP Yi(Yd4h f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma Yd4i {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YI0 w f=w_bt w \/YI0 w f=w_rd w \/YI0 w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;
first[exact(Yd4Q en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|
exact(Yd4c en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QAa.

Module QRg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaaj Qaak Qay Qak QY.
Import alist.
Import QAa Qbo Qa1 QgB.
Definition Yzk f args:=Call(Some(None,None))f args:prog 64.
Lemma Yd4j {F}(s t:state 64 F)f e name body arg:
code s=Yi ->FLOOKUP Yi f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->
evaluate(Yzk f[e],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en name arg/\
Yl en=Yl s/\Yl t=Yl fin.
Proof.
intros C Fn V Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&A&L&E&_& ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma Yd4k {F}(s t:state 64 F)f e1 e2 body addr val:
code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yzk f[e1;e2],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en(strlit "addr")addr/\Ya en(strlit "a")val/\
Yl en=Yl s/\Yl t=Yl fin.
Proof.
intros C Fn V1 V2 Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&A&L&E&_& ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma YAs {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(Yl t)bo arr idx w);rewrite E;exact S. Qed.
Lemma Yd4l {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(YAs u t _ _ _ _(YjD _ _ _ _ End));exact(Yd4i s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma Yd4m {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd4k s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(YAs fin t _ _ _ _ Exit(Yd4l en fin bo arr idx w addr val rv Me(YAs s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End QRg.

Module QCU.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB Qn4 QXl Quz.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qno Qam.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qcw Qxj QgB.
Local Abbreviation opttail:=(YmO(Yh guestFn_get_account_optional)).
Theorem Yd4n {F} root(start s t:state 64 F)addr val:
reached root start opttail s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(opttail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists mark done_ fin rv,
Yl mark=Yl s/\Ya mark(strlit "addr")addr/\evaluate(YdX 8 "addr",mark)=(None,done_) /\
reached root start block_lookup_tail done_/\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin.
Proof.
intros At C Key Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&v&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yyj st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a")))),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Test in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;rewrite Final;exact Frame.
- change(evaluate(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),after)=(Some(panSem.Return val),last))in Tail.
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
assert(Go:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Test;reflexivity]. }
assert(Fn:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(YcUZ root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn)K Tail)as(m&f&v' &Pre&A' &Entry&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaD(YdX 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QCU.

Module Qkc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yqs)(functions guestAst)&&keeps_key k Yqs after_block_read)YwA=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Theorem Yd4o input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&Sto&Root&Sep&Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yczp en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run).
- exact Dom.
- intros b n x Header[Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(Yw6 en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Yda en hp row b n(proj1(proj1 Gr row In))Seg)as(L&R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yx Ymn]in L;lia.
Qed.
End Qkc.

Module QgK.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Lemma Yd4p {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
YaZ last bs pl rows n bo arr tx log builder.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(Yw6 en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Yda en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia.
Qed.
End QgK.

Module QAn.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW.
Lemma YHg {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
YaU s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YaU t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yw6 s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
pose proof(proj2(Yda s hp r b len(proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.

Lemma Yd4q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
YcV s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YcV t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YHg s t bs tx msg fence first _ hp stop). Qed.
End QAn.

Module Qbp.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QgK QAn.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:Yo s hp;
table_heap_after:Yo t stop;
table_heap_aligned:aligned 3 stop;
table_heap_span:w2n hp<=w2n stop<=w2n Yz;
table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");
table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");
table_memory_domain:memaddrs t=memaddrs s;
table_byte_order:be t=be s;
table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a
}.
Lemma YBY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
YcV s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
YcV t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(Yd4q s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma Y49 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
YaZ s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->
YaZ t bs pl rows n bo arr tx log builder.
Proof. intros G[H E A Span B T D By W];exact(Yd4p s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By(fun a _=>W a)). Qed.
Lemma Yd4r {F}(s t u:state 64 F)hp stop:
Yl u=Yl t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq[Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal(@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal(@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal(@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal(@be _ _)Eq).
constructor;unfold Yo in*;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qbp.

Module Qbj.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS.
Lemma YcA {F}(s:state 64 F)hp tab size stride a:
YYd s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,YJQ tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End& (pos&next&live&slots&Layout&_))Low Str.
destruct Layout as((F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcZ in*;repeat split;nia.
Qed.
Lemma YkD {F}(s t:state 64 F)hp stop owns rows:
YcY s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->YZ r b n ->YB b n a ->memory t a=memory s a) ->
YcY t stop owns rows.
Proof.
intros(Items&Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yly s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma YVb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;lia.
Qed.

Import Qbp.
Lemma YH0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(YVb s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qbj.

Module Qkk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe.
Definition YDH r a:=exists b n,YZ r b n/\YB b n a.
Lemma Yd4s {F}(s:state 64 F)r hp a:
let tab:=Yx r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=YcZ arr in
Ybe s hp r ->Yd0B tab ns ord cap a ->YDH r a.
Proof.
intros tab arr ns ord cap(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
change(YdE s tab(array_keys arr)ns ord pos(Yau r)(table_stride r)cap)in Layout.
destruct Layout as((Floor&NR&OR) &KF&KN&_).
intros[(off&Off& ->)|[(i&off&B&Off& ->)|(i&B& ->)]].
- exists tab,88;split;[left;auto|unfold YB;destruct Off as[->|[->| ->]];rewrite Yq by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold YB].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(Yq7 ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold YB;rewrite(YMy ord i cap OR B);lia].
Qed.
Theorem Yd4t {F}(s t:state 64 F)r hp root pos live tag ret:
let tab:=Yx r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=YcZ arr in
Ybe s hp r ->YCz s tab ns ord root(n2w(Yau r))pos cap live tag ->0<w2n pos ->
code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YvJ(YDH r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(YiB a(memory s a))(memory t)).
apply(Yd0L s t tab ns ord root(n2w(Yau r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(Yd4s s r hp a Ready J).
- pose proof(YaXt s t ret Code Run Miss)as E;rewrite(f_equal(@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import QaJT QcN QJn.
Theorem YvG {F}(s t:state 64 F)r hp ret:
Ybe s hp r ->code s=Yi ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YvJ(YDH r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&_&_&_&_&_&_&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Index&_)].
- pose proof(YcAf s t _ ret Code T Empty Run)as ->.
pose proof(YaXt s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(Yd4t s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qkk.

Module QB1.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qkk QaI Qbj QlS Qfi QaO.
Lemma Yd4u r b n a:
Yav(fun c k=>c=b/\k=n)r ->YB b n a ->~YDH r a.
Proof. intros Sep[Lo Hi](c&k&Seg&L&H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem Yd4v {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
YcY s hp owns members ->List.NoDup(map Yx members) ->
memaddrs t=memaddrs s ->be t=be s ->YvJ(YDH r)(memory s)(memory t) ->
YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r) ->
YcY t hp owns members/\
forall b n a,owns b n ->YB b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yx r<>Yx q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx prefix)(map Yx suffix)(Yx r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(Yly s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(Yd4u r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(Yd4u r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(proj2(Items r R)b n d l O S).
Qed.
End QB1.

Module QgD.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaF]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import QcW.
Theorem Yd4w {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YaU s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaU t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczL s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczl s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(Yczr pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Yczs(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(Yczs old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Yczt t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Yczt t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Yczt t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End QgD.

Module QlP.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Theorem Yd4x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s(owner_record o bs tx msg)row r ->Ybe s hp r ->
YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yx r))by(congruence).
pose proof(YvG s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(YaXt s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base&Width&Wide&Rep);apply(Yly s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yd4v s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
split;[|split;[exact W|intros a High;apply Writes;intros(b&len&Seg&Lo&Hi);destruct Ready as(Base&Width&Wide&Rep);destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End);lia]];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
End QlP.

Module QkF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Definition Y5y:list N:=[0;64;104;184].
Definition Y7C:=List.map strlit["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:
forallb(Yax7(Ydr Y7C)Y5y)Y7C=true/\
forallb(preserves_key(strlit "ev")5)Y7C=true.
Proof. vm_compute;auto. Qed.
Definition Yd4y op:=
match Ygc op dispatcher with
|Some(_,Some p)=>frame_writes(Ydr Y7C)Y5y p&&Ypk p
|_=>false end.


Local Opaque dispatcher evaluate Yi.



Import Qr6 Qb4.
End QkF.

Module Qqa.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk QiG.
Lemma Yd4z {F}(s t:state 64 F)m parent gas bank ret:
Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Yaoo s gas bank ->
evaluate(Yadj,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis).
rewrite checked_message_program;intro E.
destruct(Yaoj Yaof _ _ _ _ _ M Sc Yaom E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcO _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcO _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcO _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(Yaon x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybj _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(Yaoj Yaog _ _ _ _ _ My Sy Yaol T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(Yadp z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);
try solve[unfold Ya;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn[Yaof Yaog List.map fst List.In]in In;intuition lia.
Qed.
Theorem YVK {F}(s t:state 64 F)fp sp gas bank ret:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Yaoo s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,w2n fp<=w2n m/\w2n m+176<=w2n sp/\
forall a,Yxa m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(eval s(Yba(strlit "ev")112)=Some pv)in Read.
destruct(YQU _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaop alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold Yxa in Out;subst addr;rewrite Yq in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(Yd4z entry z m parent gas bank ret M P
(Yaoq s u parent m gas bank Args)Fields addr Apart).
exact(Clean addr Out).
Qed.
Import Qk4 Qbn.
End Qqa.

Module QnE.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk QiG QhL Qqa Qbn Qk4.
Definition Yd50:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP Yi(strlit "child_message")=Some(Yd50,(Yh guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YJa {F}(s:state 64 F)vs p ls rt:
lookup_code Yi(strlit "child_message")vs=Some(p,(ls,rt)) ->
p=Yh guestFn_child_message/\exists gas bank,Yaoo(set_locals ls s)gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_&&_)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_&Types);apply bool_decide_spec in Types;unfold Yd50 in Types.
inversion Types as[|? scaller ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? starget ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? scurrent ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? sgas ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? sbank ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? svalue ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? sdata ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? slen ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? saddress ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? scode ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? scodelen ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? stransfer ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? sstatic ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? sdisable ? ? ty13 tail13];subst;clear tail12.
inversion tail13;subst.
intros[= <- <- <-];split;[reflexivity|].
destruct scaller as[[w0]| |];try discriminate ty0.
destruct starget as[[w1]| |];try discriminate ty1.
destruct scurrent as[[w2]| |];try discriminate ty2.
destruct sgas as[[w3]| |];try discriminate ty3.
destruct sbank as[[w4]| |];try discriminate ty4.
destruct(YIP svalue(eq_sym ty5))as(a&b&c&d& ->).
destruct sdata as[[w6]| |];try discriminate ty6.
destruct slen as[[w7]| |];try discriminate ty7.
destruct saddress as[[w8]| |];try discriminate ty8.
destruct scode as[[w9]| |];try discriminate ty9.
destruct scodelen as[[w10]| |];try discriminate ty10.
destruct stransfer as[[w11]| |];try discriminate ty11.
destruct sstatic as[[w12]| |];try discriminate ty12.
destruct sdisable as[[w13]| |];try discriminate ty13.
exists w3,w4;split.
- intros k In;cbn[scalar_args List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;eexists;reflexivity.
- split;[reflexivity|split;[reflexivity|split;[exists a,b,c,d|exists w11,w12,w13;repeat split];reflexivity]].
Qed.
End QnE.

Module QkQ.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk QiZ Qfc.
Lemma Yd51 {F}(s t:state 64 F)fp sp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(Yh guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals t=globals s|+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&sh&value&u&v&A&L&Alloc&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w 176)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S&F0&Above&Room& -> &Mem&Globals).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;rewrite Sp in S;injection S as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(m:=Yp4(n2w 176)sp)in*;specialize(Room Ordered);change(w2n m+176<=w2n sp)in Room.
assert(Al:aligned 3 m=true)by(unfold m,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(vs&p&lc&rt&rv&z&Args&Look&Clear&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite M in Args;injection Args as<-.
destruct(YaGn entry z m _ _ _ _(eq_trans Cu C)Look Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(Restored&Clean).
pose proof(YtR _ _ _ _ End)as V;change(FLOOKUP(locals entry) (strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s|+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:
globals_check(fun _=>false)Yadj=true/\checked_return 48(strlit "m")Yadj=true.
Proof. vm_compute;auto. Qed.
Theorem YP7 {F}(s t:state 64 F)fp sp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals t=globals s|+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yd51 alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 48 _ _(proj2 child_field_effects)entry z _ m M Fields)as Ret.
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C)).
pose proof(globals_check_sound(fun _=>false)ltac:(intros f H;discriminate H)Yadj(proj1 child_field_effects)entry z _ Code Fields)as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s|+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End QkQ.

Module Qs3.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qq7.Yn0 Ybn.
Example child_binding_cut:prefix_target child_msg_mark[] (snd YxF)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition Yd52:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma Yd53 {F}:@read_env F Yd52.
Proof.
apply Ya8k;[apply Ya8k;[apply Yg5|]|].
- apply(Ya8j no_reads _[] (Yh guestFn_frame_mem_mark)One);[vm_compute;reflexivity|apply Yg5|reflexivity].
- apply(Ya8j no_reads _[] (Yh guestFn_scratch_mark)One);[vm_compute;reflexivity|apply Yg5|reflexivity].
Qed.
Example child_prefix_is_read_only:Ylx Yd52(before_mark child_msg_mark(snd YxF))=true.
Proof. vm_compute;reflexivity. Qed.
End Qs3.

Module Qup.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk QiG.

Import Qqa QaN QJ QjP Qaf Qc6 Qbz Qow Qa3 Qr4 Qac ProtectedGlobal.
Definition Yd54:=match Yadl with Seq _ tail=>tail|_=>Skip end.
Definition Yd55(p:prog 64):=match p with Seq(Store a _)_=>
match Yyi(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target Yd55[strlit "m";strlit "disable_pre"]Yadj=Some Yd54.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd56 {F}(s t:state 64 F)m ev dst src:
Ya s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Store(message_slot dst)(Yba(strlit "ev")src),s)=(None,t) ->
Yj t m dst=Yj s ev src/\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(YtD _ _ _ _ Run)as(v&R).
destruct(YcNb s _ _ _ R)as(h&tab&G&_&C& ->);rewrite Ev in G;injection G as<-.
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ M)R Run)as(_&Value&Other);rewrite C;auto.
Qed.
Lemma Yd57 {F}(s t:state 64 F)m ev disable ret:
Ya s(strlit "m")m ->Ya s(strlit "disable_pre")disable ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall off,off=168 \/off=176 ->Yadm m(ev+n2w off)%w[152;160;168]) ->
evaluate(Yd54,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m/\Yj t m 152=Yj t ev 168/\Yj t m 160=Yj t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&P&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Q&Next).
destruct(YcO _ _ _ _ _ _ Next)as(z&W&End).
destruct(Ybj _ _ _ _ P)as(L&G);destruct(Ybj _ _ _ _ Q)as(L' &G').
destruct(Yd56 s u m ev 152 168 M Ev P)as(A&K1).
destruct(Yd56 u v m ev 160 176 ltac:(unfold Ya;rewrite L;exact M)ltac:(rewrite G;exact Ev)Q)as(B&K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold Ya;rewrite L',L;exact M)ltac:(unfold Ya;rewrite L',L;exact D)W)as(Lz&_&K3).
pose proof(YtR _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as<-.
apply YK1 in End;subst t;split;[reflexivity|].
change(Yj z m 152=Yj z ev 168/\ Yj z m 160=Yj z ev 176).
unfold Yj in*;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.

Theorem Yd58 {F}(s t:state 64 F)ev fp sp gas bank ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Yaoo s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\memaddrs s m/\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\
Yj t m 152=Yj s ev 168/\Yj t m 160=Yj s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(YbG(strlit "ev")_(Ybx(strlit "ev")8)_ child_ev_check s t _ C Whole)as EndEv.
destruct(YVK s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other&_&Bound&Outside).
assert(Parent:forall off,off<280 ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Outside;right;rewrite Yq by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(eval s(Yba(strlit "ev")112)=Some pv)in Read.
destruct(YQU _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaop alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).

change(evaluate(Yadj,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(YgF _ _ _ _ handle_copy_path _ _ _ _ _(reached_root Yadj entry)Fields)
as(copy&lastCopy&Path&At&Slots&BodyCopy).
destruct(YjO _ _ _ _ _ Path _ _ BodyCopy)as(end_&End&Data);rewrite Fields in End;injection End as<-.
assert(Mc:Ya copy(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(Yaoq s u parent m gas bank Args)as(_&_&_&_&tr&st&dis&_&_&Dis).
assert(Dc:Ya copy(strlit "disable_pre")dis)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal(@globals 64 _)Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal(@memory 64 _)Data).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite<-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(Yaz5(strlit "ev")Yd54 eq_refl copy lastCopy _(YP _ _ Ce _ _ At)BodyCopy). }
destruct(Yd57 copy lastCopy m ev dis ret Mc Dc Gc ltac:(
intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);
rewrite !Yq in Eq by(pose proof(w2n_lt sp);lia);lia)BodyCopy)as(Ret&First&Second).
assert(Dom:memaddrs s m).
{ destruct(YcO _ _ _ _ _ _ Fields)as(a&Put&_).
destruct(YtD _ _ _ _ Put)as(x&X).
destruct(YQU _ _ _ X)as([n] & ->).
destruct(YbH _ _ _ _ _ _(Ybd entry _ _(n2w 0)M)X Put)as(Valid&_).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite<-(Parent 168 ltac:(lia));change(Yj z m 152=Yj z ev 168);unfold Yj;rewrite CopyM;exact First.
- rewrite<-(Parent 176 ltac:(lia));change(Yj z m 160=Yj z ev 176);unfold Yj;rewrite CopyM;exact Second.
Qed.
End Qup.

Module QCg.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qq7.Yn0 Ybn.
Example child_binding_cut:prefix_target child_msg_mark[] (snd YxF)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.



Import QtD.
End QCg.

Module Qaal.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QFo Q2a QcA QgM QQ QaN QJ Qac QjP Qap Qak QbI QG Qab QaO Qbz Qaj Qow.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _)_=>match Yyi(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some Yd0n.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QFo Q2a QcA QgM QQ QaN QJ Qac QjP Qap Qak QbI QG Qab QaO Qbz Qaj Qow.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QC4 Qgp Qk4 Qdt Qaw QaZ Qim Qnu QQt QZ Qap Qig Qav QaK QjK QaG QbD Qa6 QX0 QaD QaAB QbF Qaf Qda QdU Qdu QY QbK QbI QcZ.
Local Transparent Yi.
Import QaZa QcA QC4 QCK.
Theorem Yd59 input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->
Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbI hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child/\Yd12 s msg t child/\YPI t child 168 264/\YPI t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_&Fp&Sp);pose proof Arenas as(_&_&Floor&Order&Upper&_).
destruct(Yd1J input ctxt s0 k s t msg ret D At Msg Run)
as(u&e&Site&R&_&_&Suffix&Publish).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yi)by exact(YP _ _ C _ _ At).
destruct(YaMf s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child&R' & (Low&Fit&_) &Gap);rewrite R in R';injection R' as<-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(Yd1H s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas))))Empty Msg Fp Sp Order(or_introl Old)Room
(Ybp s msg 120)FitCode(Ybp s msg 40)(Ybp s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate||reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite Yq by lia;lia).
assert(Stable:forall i,i<=160 ->Yaa(memory u)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;rewrite<-(Suffix _(Yd1K e(msg+n2w i)%w ltac:(lia) (or_introl(MsgAbove i I)))).
rewrite Preserved by(rewrite Yq by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->Yd10 e(msg+n2w i)%w/\Yd10 e(Yaa(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply Yd1K;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yq by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_&Handles&Pair);split;[unfold Yd12 in*;destruct Handles as(A&B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem Yd5A input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbI hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory s)msg i)+32<=scratchStart) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yd12 s msg t child/\YPI t child 168 264/\YPI t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeE input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent&Ev).
assert(Prev:Yqb s)by exact(YeE input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(YaXd s t parent kind msg ret Ev Prev Kind Msg Run)as(active&record&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
assert(Tick:=YZU _ _ _ _ _ _ _ _ Body).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Look&New&Tail& ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in*;lia]]. }
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(Yd59 input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e& -> &Handles&A&B).
destruct(YbPe entry u _ Ms New)as(e' & [= <-] &Arena&Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=YYc _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:Y8 v)by exact(YbQo entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:Yqb v)by exact(YaXb _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent/\Ya v(strlit "kind")kind/\Ya v(strlit "msg")msg)
by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P&K&M).
destruct(Yd1M v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec&Cur&Gap&Keep).
destruct(YbQp v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' &Cur' &Floor);rewrite Cur in Cur';injection Cur' as<-.
destruct Handles as(Addr&Stor).
change(Yaa(memory v)e 168=Yaa(memory s)msg 152)in Addr.
change(Yaa(memory v)e 176=Yaa(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(Yd1N v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' &A').
destruct(Yd1N v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' &B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End Qaal.

Module QEr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QFo Q2a QcA QgM QQ QaN QJ Qac QjP Qap Qak QbI QG Qab QaO Qbz Qaj Qow.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _)_=>match Yyi(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some Yd0n.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QFo Q2a QcA QgM QQ QaN QJ Qac QjP Qap Qak QbI QG Qab QaO Qbz Qaj Qow.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QC4 Qgp Qk4 Qdt Qaw QaZ Qim Qnu QQt QZ Qap Qig Qav QaK QjK QaG QbD Qa6 QX0 QaD QaAB QbF Qaf Qda QdU Qdu QY QbK QbI QcZ.
Local Transparent Yi.
Import QaZa QcA QC4 QCK Qad QiU Qaal QCq QDF QaaE Q5c QX4 QlA QiT QbZ.
End QEr.

Module Qbh.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qbh.

Module QgG.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QkZ Qbc.
Lemma active_key_region bs pl rows n bo arr tx log builder:
Ydi(Ybq bs pl rows n log bo arr builder tx)tx(YE bs)64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma Y4r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=YE bs in
YaZ s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
YaZ t bs pl rows n bo arr tx log builder.
Proof.
intros buf(hp&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold Yo;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|exact Bounds]].
apply(Yw6 s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len(active_key_region bs pl rows n bo arr tx log builder)Sg).
unfold YU in Away;apply W;lia.
Qed.
End QgG.

Module Qsm.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qno.
Lemma Yd5B {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaZ t bs pl rows n bo arr tx log builder/\
forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yd0M en fin bs pl rows n bo arr tx log builder true row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (Yxr bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qsm.

Module Qaam.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QaN2 Qqr Q3h Qgb QcN Qas Qa5 QcW QgD.
Lemma Yd5C {F}(s:state 64 F)hp r:
Yo s hp ->w2n hp<=w2n Yz ->YaB s hp r ->YcPO s(Yx r).
Proof.
intros H Hi R;destruct R as(Base&Width&Str&Shape).
pose proof(proj2(Yha _ _ _ _ _ _ Shape Base Str(Yx r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min&Ak&An&Ao&End& [(Lay&Head&Nil)|(pos&next&Ready&Range&Count)]).
- exists hp,hp,(Yau r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(Yau r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma Yd5D {F}(s t:state 64 F)tab key value rv:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YcPO s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V(hp&limit&size&stride&H&Fit&Floor&Hi&W&Shape)E a High.
destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_)|(ks&ns&ord&half&pos&next&R&Range&Count&Min&_)].
- apply(YbcK s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay E);right;lia.
- exact(YcPN s t tab hp ks ns ord pos size stride(2*half)next _ key rv R(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)H ltac:(lia)Hi M T V K W E a High).
Qed.
Lemma Yd5E {F}(s:state 64 F)bs tx msg fence first owns o row tab:
YaU s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->YcPO s tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(Ybl _ _ _ _ _ Tx In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(Ybl _ _ _ _ _ Warm In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item&I& ((_&Field) &_));rewrite Slot in Field;injection Field as ->.
exact(Yd5C s hp item H Limit(proj1(proj1 Group item I))).
Qed.
End Qaam.

Module QIl.
Import Qno QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QaA QgD Qbt Qsm QcW Qaam.
Definition YHb(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len/\YB b len a) \/w2n Yz<=w2n a.
Lemma Y96 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:
mapped s ->YaU s bs tx msg fence first owns ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->
YaU t bs tx msg fence first owns/\
forall a,YHb owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)Ts Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaU en bs tx msg fence first owns)
by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Yd4w en fin bs tx msg fence first owns transaction_fields row(Yx item)key(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done&Words).
pose proof(Yd5E en bs tx msg fence first owns transaction_fields row(Yx item)Ge Member Se)as Live.
pose proof(Yd5D en fin(Yx item)key(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaU(Yl t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;destruct Obs as[(b&len&O&C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Yd5F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:
mapped s ->YaU s bs tx msg fence first owns ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->
YaU t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(Y96 s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep&Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.


Lemma Yd5G {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:
mapped s ->YaU s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,Ycy addr 20 a ->exists b len,owns b len/\YB b len a) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaU t bs tx msg fence first owns/\
forall a,YHb owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaU en bs tx msg fence first owns)
by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Yd4w en fin bs tx msg fence first owns block_fields row(Yx item)addr(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done&Words).
pose proof(Yd5E en bs tx msg fence first owns block_fields row(Yx item)Ge Member Se)as Live.
pose proof(Yd5D en fin(Yx item)addr(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaU(Yl t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;destruct Obs as[(b&len&O&C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Yd5H {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:
mapped s ->YaU s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,Ycy addr 20 a ->exists b len,owns b len/\YB b len a) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaU t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(Yd5G s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep&Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End QIl.

Module Qaan.
Import Qaq QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW.
Lemma Yd5I {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)hp stop buf size protected len:
YaU s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->
YU buf size bs 80 ->YU buf size tx 72 ->YU buf size msg 176 ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->
YaU t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold YU in Ab,At,Am.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(Yw6 s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len0 a I Seg[Low E].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Yda s hp r b len0 Ready Seg)as(Slo&Shi).
specialize(Apart protected len b len0 Owned Seg);unfold YU in Apart.
destruct Ready as(Rlo&_);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Qaan.

Module Qa8.
Import Qbc Qbt QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgG Qaz.
Import alignment.
Import QaA QIl Qaan QAn.
Definition Yaj(bs tx:word 64):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n tx.
Import QcW.
Lemma Yd5J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
let buf:=YE bs in YaU s bs tx msg fence first owns ->Yaj bs tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
YaU t bs tx msg fence first owns.
Proof.
intros buf G(Lo&High)Gl Dom Byte W;pose proof G as(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&_).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(Yd5I s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _(N.le_refl _)_ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.


Lemma Yd5K {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
YaU s bs tx msg fence first owns ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YaU t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(YHg s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.


Lemma Yd5L {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
mapped s ->YaU s bs tx msg fence first owns ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YaU t bs tx msg fence first owns/\forall a,YHb owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(Y96 s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qa8.

Module Qe2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf.
Definition YEy allow f:=arithmetic_reader 5 f||allow f.
Definition Yef allow:=YeR(arithmetic_read_only(arithmetic_reader 5))(YEy allow).
Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcE root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma Yup p:Yef allow p=true ->YdW root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdW root start Lift p).
{ refine(Yyl root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(Ydk _(YbQ 5)q Pass x t r(YP _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbQ 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qe2.

Module QOQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qe2.
Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis Yd5M:forall p,leaf p=true ->YdW root start P p.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcE root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma Yd5N p:YeR leaf(YEy allow)p=true ->YdW root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdW root start Lift p).
{ refine(Yyl root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;split;[exact(Yd5M q Pass x r t At Px E Flow)|].
destruct(Run q x r t At E)as(D&B);auto.
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbQ 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QOQ.

Module QBD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcI Q57 QN QT Qdk QaL QQ Qr6 Qe3 QdQ Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yz0 {F}(s:state 64 F):=FLOOKUP(locals s)(strlit "prep_snapshot")=FLOOKUP(globals s)(strlit "journal_n").
Lemma Yd5O {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s YI9 caller/\Yl caller=Yl s/\Yz0 caller/\
evaluate(YI9,caller)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbA2)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbA2 Y8l panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Y8l s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E).
assert(M:memory t=memory last)by(eapply YbRj;[exact Run|exact A|exact L|exact Snap|exact E]).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9z,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
destruct(YbNX _ _ _ _ _ _ _ _ _ R E)as(loaded&u&_&R1&B&Mu).
destruct(YbNX _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&_&R2&H&Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[exact H|congruence]]]].
unfold Yz0;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma Yd5P {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YI9,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,Yl en=Yl s/\ reached YI9 s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\ reached YI9 s Yj0 handler/\
evaluate(Yj0,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YI9 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaY ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(YaY,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QBD.

Module Qaao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcI Q57 QN QT Qdk QaL QQ Qr6 Qe3 QdQ Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QBD QgB QKg.
Lemma Yd5Q {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s YI9 caller/\Yl caller=Yl s/\Yz0 caller/\FLOOKUP(locals caller)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\
evaluate(YI9,caller)=(Some(panSem.Return ret),last) /\ Yl t=Yl last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbA2)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbA2 Y8l panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Y8l s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E&M).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9z,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
destruct(Yd48 _ _ _ _ _ _ _ _ _ R E)as(loaded&u&R1&B&Mu).
destruct(Yd48 _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&R2&H&Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact H|congruence]]]]].
unfold Yz0;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma Yd5R {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YI9,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,Yl en=Yl s/\ reached YI9 s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ reached YI9 s Yj0 handler/\
evaluate(Yj0,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YI9 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaY ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(YaY,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]]].
Qed.
End Qaao.

Module Qaap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qe2 QOQ Qh0 Qak QkU Qaao QiS QaG.
Definition Yd5S(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.






Local Opaque Yi guestAst evaluate.
End Qaap.

Module QTb.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaF]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import QcW.
Import Qaap Qaam QgD Qh0 QaK QqZ Qgm Qah ProtectedGlobal.
End QTb.

Module QTq.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QO0 QaCN QgP Q23 QyE QRt QaB8 Qaa3.
Theorem Yd5T {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab free next cap stride ->free<>n2w 0 ->YkI s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Yfq t nodes free 0(n2w 0).
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbR entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVx entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YXG pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(Yd2K pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.
End QTq.

Module QTi.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QO0 QaCN QgP.
Theorem Yd5U {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab free next cap stride ->free<>n2w 0 ->YkI s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free/\ globals t=globals s/\ Ydf t tab successor next cap stride/\
YdE t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbR entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVx entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YbWX pre fin tab free successor next size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Id&Gl&Hf&Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End QTi.

Module QTc.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QO0 QaCN QgP Q23 QyE QRt QaB8.
Theorem Yd5V {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab free next cap stride ->free<>n2w 0 ->YkI s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YkI t nodes free 24(n2w(size*8)) /\ memory t(Yfl order pos)=Word free/\ Yfq t nodes free 16 pos/\
(forall off w,off+8<=88 ->off<>24 ->off<>72 ->Yan s tab off w ->Yan t tab off w) /\
forall a,w2n nodes<=w2n a ->~YUF nodes free a ->a<>Yfl order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbR entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVx entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YXG pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
destruct(YbWM pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(Tag&Entry&Back).
rewrite word_mul_n2w in Tag.
split;[exact Tag|split;[exact Entry|split;[exact Back|split]]].
- intros off w Limit CountOff FreeOff Slot.
destruct(YacC pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(_&Frame).
destruct(Post off w Limit FreeOff Slot)as(Dom&Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Dom|change(Yj fin tab off=Word w);rewrite Frame by assumption;exact Cell].
- intros a Above Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YbXl pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Above Out E D).
Qed.
End QTc.

Module Qaaq.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC QO0 QaCN Qsp QxG QgP QsT QRX QaJc QaJb QMS.
Lemma Yd5W nodes cap(i j:word 64):
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->i<>j ->
YbO nodes i(n2w 0)<>YbO nodes j(n2w 0).
Proof.
intros Room I J Diff E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
rewrite(Yq7 nodes i(n2w 0)cap Room I ltac:(reflexivity)),(Yq7 nodes j(n2w 0)cap Room J ltac:(reflexivity))in E;lia.
Qed.
Theorem Yd5X {F}(s:state 64 F)tab nodes frontier live slots i cap:
Yu9 s tab nodes frontier live slots ->live i ->0<w2n i<w2n frontier ->
Yvc tab nodes cap ->w2n frontier<=cap+1 ->
Yu9(set_memory(YV0(memory s)tab nodes i)s)tab nodes frontier(fun j=>live j/\ j<>i)(i::slots).
Proof.
intros([Domain Head] &Unique&All&Links)Live I Sep Limit.
rewrite Forall_forall in All.
assert(Header:(tab+n2w 72)%w<>YbO nodes i(n2w 0)).
{ apply(Yy7 tab nodes cap i(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
assert(H:theWord(memory s(tab+n2w 72)%w)=YrG slots)by(unfold Yj in Head;rewrite Head;reflexivity).
assert(Fresh:~List.In i slots)by(intro In;exact(proj2(All i In)Live)).
split;[split;[exact Domain|unfold Yj,YV0,YPz;cbn[set_memory memory YrG hd];unfold combin.UPDATE;destruct(decide _);congruence]|].
split;[now constructor|split].
- constructor;[split;[exact I|tauto]|rewrite Forall_forall;intros j In;destruct(All j In);split;tauto].
- split.
+unfold Yfq,YV0,YPz;cbn[set_memory memory];unfold combin.UPDATE;repeat destruct(decide _);congruence.
+apply(YcTT s _ nodes slots Links);intros j J.
destruct(All j J)as(B&Dead);assert(D:j<>i)by(intro E;subst j;contradiction).
assert(Header2:(tab+n2w 72)%w<>YbO nodes j(n2w 0)).
{ apply(Yy7 tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
destruct Sep as(_&Room&_);pose proof(Yd5W nodes cap j i Room ltac:(lia)ltac:(lia)D)as Apart.
cbn[set_memory memory];unfold YV0,YPz;unfold combin.UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qaaq.

Module QSV.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC QO0 QaCN Qsp QxG QgP QsT QRX QaJc QaJb QMS Qaaq Qa6.
Lemma Yd5Y {F}(s:state 64 F)tab nodes frontier live slots a v:
Yu9 s tab nodes frontier live slots ->(tab+n2w 72)%w<>a ->
(forall j,List.In j slots ->YbO nodes j(n2w 0)<>a) ->
Yu9(set_memory(YPz(memory s)a v)s)tab nodes frontier live slots.
Proof.
intros([D H] &U&Safe&Links)Head Cells;split;[split;[exact D|unfold Yj,YPz,combin.UPDATE in*;cbn[set_memory memory];destruct(decide _);congruence]|].
split;[exact U|split;[exact Safe|apply(YcTT s _ nodes slots Links)]].
intros j J;specialize(Cells j J);cbn[set_memory memory];unfold YPz,combin.UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yd5Z nodes cap(i j:word 64)off:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->off=8 \/off=16 ->
YbO nodes i(n2w 0)<>YbO nodes j(n2w off).
Proof.
intros Safe I J[->| ->]E;apply(f_equal w2n)in E;
rewrite(Yq7 nodes i(n2w 0)cap Safe I ltac:(reflexivity))in E.
- rewrite(Yq7 nodes j(n2w 8)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+8)in E;lia.
- rewrite(Yq7 nodes j(n2w 16)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+16)in E;lia.
Qed.
Theorem Yd5a {F}(s:state 64 F)tab nodes frontier live slots parent grand sibling leaf cap:
Yu9 s tab nodes frontier live slots ->Yvc tab nodes cap ->w2n frontier<=cap+1 ->
live parent ->live sibling ->live leaf ->leaf<>parent ->
0<w2n parent<w2n frontier ->0<w2n leaf<w2n frontier ->w2n sibling<=cap ->w2n grand<=cap ->
Yu9(set_memory(YV0(YcAu(memory s)tab nodes parent grand sibling)tab nodes leaf)s)
tab nodes frontier(fun i=>(live i/\i<>parent) /\i<>leaf)(leaf::parent::slots).
Proof.
intros Pool Sep Next P S L Diff PB LB SB GB.
pose proof Pool as(_&_&Valid&_);rewrite Forall_forall in Valid.
set(m1:=YPz(memory s)(YbO nodes sibling(n2w 0))grand).
set(s1:=set_memory m1 s).
assert(A:Yu9 s1 tab nodes frontier live slots).
{ apply(Yd5Y s tab nodes frontier live slots _ grand Pool).
- apply(Yy7 tab nodes cap sibling(n2w 0)72 Sep SB ltac:(reflexivity)ltac:(reflexivity)).
- intros j In;destruct(Valid j In)as(B&Dead).
apply(Yd5W nodes cap j sibling(proj1(proj2 Sep))ltac:(lia)SB);intro Eq;subst j;contradiction. }
set(a:=YcAr m1 tab nodes parent grand).
set(s2:=set_memory(YPz m1 a sibling)s1).
assert(B:Yu9 s2 tab nodes frontier live slots).
{ apply(Yd5Y s1 tab nodes frontier live slots a sibling A).
- unfold a,YcAr;destruct(bool_decide(grand=n2w 0));[intro E;apply Ydn in E;[lia|reflexivity|reflexivity]|].
destruct(bool_decide _);[exact(Yy7 tab nodes cap grand(n2w 8)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))|exact(Yy7 tab nodes cap grand(n2w 16)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))].
- intros j In;pose proof(proj1(Valid j In))as Bound;unfold a,YcAr;destruct(bool_decide(grand=n2w 0)).
+intro E;exact(Yy7 tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)(eq_sym E)).
+destruct(bool_decide _);[exact(Yd5Z nodes cap j grand 8(proj1(proj2 Sep))ltac:(lia)GB(or_introl eq_refl))|exact(Yd5Z nodes cap j grand 16(proj1(proj2 Sep))ltac:(lia)GB(or_intror eq_refl))]. }
pose proof(Yd5X s2 tab nodes frontier live slots parent cap B P PB Sep Next)as Released.
exact(Yd5X _ tab nodes frontier _(parent::slots)leaf cap Released(conj L Diff)LB Sep Next).
Qed.
End QSV.

Module QTE.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV Ql1 QmX Qlp QjO Qlj QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC QO0 QaCN Qsp QxG QgP QsT QRX QaJc QaJb QMS Qaaq Qa6 QSV Qjc Qjx QP3 QPF QKe.




Lemma Yd5b {F}(s t:state 64 F)tab nodes frontier live slots:
memory t=memory s ->memaddrs t=memaddrs s ->Yu9 s tab nodes frontier live slots ->
Yu9 t tab nodes frontier live slots.
Proof.
intros Mem Dom([D V] &U&All&Links);split;[split;[rewrite Dom;exact D|unfold Yj in*;rewrite Mem;exact V]|].
split;[exact U|split;[exact All|apply(YcTT s t nodes slots Links);intros;now rewrite Mem]].
Qed.
End QTE.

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
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QSV QsT QTE QWa.
Lemma Yd5c m tab leaf cap:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfS m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
YlW tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Yfl order last)))<=cap ->
Yaa(YTu m tab leaf)tab 72=Yaa m tab 72.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(Yfl order last)))in*.
pose proof(Yy7 tab nodes cap moved(n2w 16)72(Yd02 _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T&N&O).
assert(B:(tab+n2w 72)%w<>Yfl order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YMy _ _ _ O P),Yq in E;pose proof(w2n_lt order);lia. }
unfold YTu;fold nodes last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
unfold Yaa at 1;rewrite YxM by frame_offsets;unfold YcB5;fold order moved;unfold YcB3;
destruct(bool_decide(pos=last));[reflexivity|rewrite YxM by exact A;rewrite YxM by exact B;reflexivity].
Qed.
Theorem Yd5d {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YfS m nodes leaf 0 in let sib:=YcB1 m nodes leaf p in
YCz s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->Yd1Y m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
forall frontier slots,Yu9 s tab nodes frontier live slots ->w2n frontier<=cap+1 ->
(forall i,live i ->0<w2n i<w2n frontier) ->
Yu9(set_memory(YHn m tab leaf)s)tab nodes frontier(YUe live p leaf)(leaf::p::slots).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
pose proof Tree as(Order&RootLive&Idx&Leaves).
assert(N:Yaa m tab 40=nodes)by(unfold m,Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa m tab 48=order)by(unfold m,Yaa,Yj in*;rewrite Ord;reflexivity).
assert(K:Yaa m tab 24=current)by(unfold m,Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa m tab 56=root)by(unfold m,Yaa,Yj in*;rewrite Root;reflexivity).
destruct(Yd1g s nodes root bits live tag leaf Order Links L Nonroot)as(P&IP&Sib&Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=YfS m nodes p 0).
set(ready:=YTu m tab leaf).
destruct(Leaves leaf L Leaf)as(PB&_);change(w2n(YfS m nodes leaf 16)<=cap)in PB.
destruct(Entries _(Yczy current Pos))as(moved&Cell&ML&MT&MP).
assert(M:w2n(theWord(m(Yfl order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:Yaa ready tab 56=root)by(rewrite<-H;apply(Yd05 _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->YfS ready nodes i 0=YfS m nodes i 0).
{ intros i I;rewrite<-N;apply(Yd1a _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->Yd1W off ->YfS ready nodes i off=YfS m nodes i off).
{ intros i off V Internal Lane;rewrite<-N;apply(Yd1b _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YcB1 ready nodes leaf p=sib).
{ unfold sib,YcB1;change(theWord(ready(YbO nodes p(n2w 8))))with(YfS ready nodes p 8);
change(theWord(ready(YbO nodes p(n2w 16))))with(YfS ready nodes p 16);
rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g/\tag g<>bits/\(YfS m nodes g 8=p \/YfS m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YHn m tab leaf=YV0(YcAu ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with|- _= ?rhs=>change(YcB8 ready tab(Yaa m tab 40)leaf=rhs)end;rewrite N;unfold YcB8;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YcAy;fold(YfS ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));
fold p;fold(YfS ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with|- _= ?rhs=>change(YV0(YcAu ready tab nodes p g(YcB1 ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
intros frontier slots Pool Max Bound.
assert(Prepared:Yu9(set_memory ready s)tab nodes frontier live slots).
{ destruct Pool as([Domain Val] &Unique&All&PoolLinks);split.
- split;[exact Domain|change(ready(tab+n2w 72)%w=Word(YrG slots))].
rewrite(loaded_word ready(tab+n2w 72)%w);f_equal;change(Yaa ready tab 72=YrG slots).
unfold ready;rewrite(Yd5c m tab leaf cap);[unfold Yaa,Yj in*;unfold m;rewrite Val;reflexivity| | |];rewrite ?N,?O,?K;assumption.
- split;[exact Unique|split;[exact All|apply(YcTT s(set_memory ready s)nodes slots PoolLinks)]].
intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In))as Range.
change(ready(YbO nodes i(n2w 0))=m(YbO nodes i(n2w 0))).
rewrite(loaded_word ready _),(loaded_word m _);f_equal;apply Pr;lia. }
rewrite Final.
assert(Ne:leaf<>p)by(intro Eq;apply IP;rewrite<-Eq;exact Leaf).
pose proof(Yd5a(set_memory ready s)tab nodes frontier live slots p g sib leaf cap Prepared
(Yd02 _ _ _ _ R)Max P(proj1 Sib)L Ne(Bound _ P)(Bound _ L)(Idx _(proj1 Sib))GB)as Out.
destruct Out as(Header&U&Good&Q);split;[exact Header|split;[exact U|split;[|exact Q]]].
eapply Forall_impl;[|exact Good];intros i[B Dead];split;[exact B|unfold YUe;tauto].
Qed.
End Qaar.

Module Qaas.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QgP.

Import QaBK Qa37 Qa35 QIH Qa0B Qoe Q2U Qac QaP QaBS QaBL QaBG QaBQ QaB9 QaBB QjO QaBo Q8z Qlp QY7 QZc Qwd QYL QN0 QaBr Qjc QaBs Q5C QaZb.
Section Paths.
Context(old new:word 64->N->word 64)(tag:word 64->word 64)(bits:word 64)(survives:word 64->Prop).
Hypothesis edge:forall i(side:bool),survives i ->tag i<>bits ->
let off:=if side then 16 else 8 in survives(new i off) /\child_path old tag bits(old i off)(new i off).
Lemma Yd5e a b c:child_path old tag bits a b ->child_path old tag bits b c ->child_path old tag bits a c.
Proof. intros Left Right;induction Left;[exact Right|eapply below_child;eauto]. Qed.
Lemma Yd5f a b:child_path new tag bits a b ->survives a ->survives b/\child_path old tag bits a b.
Proof.
intro Path;induction Path as[i|i side c leaf Internal Next Tail IH];intro At;[split;[exact At|constructor]|].
destruct(edge i side At Internal)as(C&Via);cbn zeta in C,Via;rewrite Next in C,Via;destruct(IH C)as(End&More).
split;[exact End|eapply below_child;[exact Internal|reflexivity|eapply Yd5e;[exact Via|exact More]]].
Qed.
End Paths.
Theorem Yd5g {F}(s t:state 64 F)nodes bits(live survives:word 64->Prop)tag stored:
(forall i,survives i ->live i) ->
(forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in
survives(Ykd t nodes i off) /\below s nodes tag bits(Ykd s nodes i off)(Ykd t nodes i off)) ->
(forall i q,survives i ->tag i=bits ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q) ->
(forall i,live i ->w2n(tag i)<=w2n bits) ->
YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->
YJ6 t nodes survives tag stored bits/\YOP t nodes survives tag stored bits.
Proof.
intros Sub Edge Keys Bound Partition Prefix.
set(expand:=Yd5f(Ykd s nodes)(Ykd t nodes)tag bits survives Edge).
split.
- intros i side leaf At Int Leaf Path;destruct(Edge i side At Int)as(C&Via);destruct(expand _ _ Path C)as(L&Tail).
assert(Q:w2n(tag i)<w2n bits)by(pose proof(Bound i(Sub i At));assert(w2n(tag i)<>w2n bits)by(intro E;apply Int;rewrite<-(n2w_w2n(tag i)),<-(n2w_w2n bits),E;reflexivity);lia).
rewrite(Keys leaf _ L Leaf Q);apply(Partition i side leaf(Sub i At)Int Leaf).
exact(Yd5e _ _ _ _ _ _ Via Tail).
- intros i x y At X Y A B q Q;destruct(expand _ _ A At)as(L&P);destruct(expand _ _ B At)as(R&T).
assert(Small:w2n q<w2n bits)by(pose proof(Bound i(Sub i At));lia).
rewrite(Keys x _ L X Small),(Keys y _ R Y Small);exact(Prefix i x y(Sub i At)X Y P T q Q).
Qed.
End Qaas.

Module Qaat.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QSV QsT QTE QKe Qaas QJn Q5C QaBs Qlp QaZm QWa.
Theorem Yd5h {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf stored:
let bits:=(bytes*n2w 8)%w in let m:=memory s in let after:=set_memory(YHn m tab leaf)s in
let p:=YfS m nodes leaf 0 in let new:=YUe live p leaf in
Yx0 s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
(forall i q,new i ->tag i=bits ->w2n q<w2n bits ->YcT after(stored i)q=YcT s(stored i)q) ->
YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->
YJ6 after nodes new tag stored bits/\YOP after nodes new tag stored bits.
Proof.
intros bits m after p new Linked Pos L Tag Ne Keys.
pose proof Linked as(T&Links&Entries);pose proof T as(_&_&_&_&_&_&_& (Ord&_) &_).
pose proof(Yd1z s tab nodes order root bytes current cap live tag leaf Linked Pos L Tag Ne)as((_&_&_&_&_&_&_& (Ord' &_) &_) &_).
pose proof(Yd1r s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag Ne)as(_&_&_&Children).
set(sib:=YcB1 m nodes leaf p);fold m bits after p new sib in Children,Ord'.
destruct(Yd1g s nodes root bits live tag leaf Ord Links L Ne)as(P&Internal&Surv&_);fold m p sib in P,Internal,Surv.
apply(Yd5g s after nodes bits live new tag stored);[intros i H;exact(proj1 H)| |exact Keys|intros i H;exact(proj1(proj2(Ord i H)))].
intros i side I Br;set(off:=if side then 16 else 8).
assert(Off:Yd1W off)by(destruct side;[right|left];reflexivity).
assert(N:Ykd after nodes i off=Y81 p sib(Ykd s nodes i off))by(exact(Children i off I Br Off)).
split.
- destruct(proj2(proj2(Ord' i I))Br)as(l&h&LL&HH&VL&VH&_).
destruct side;unfold off;[rewrite(link_value _ _ _ _ _(proj1 HH));exact VH|rewrite(link_value _ _ _ _ _(proj1 LL));exact VL].
- rewrite N;unfold Y81;destruct(bool_decide(Ykd s nodes i off=p))eqn:E;[|apply below_self].
apply bool_decide_spec in E;rewrite E;unfold sib,YcB1.
destruct(bool_decide _);[apply(below_child _ _ _ p true _ _ Internal eq_refl)|apply(below_child _ _ _ p false _ _ Internal eq_refl)];apply below_self.
Qed.
End Qaat.

Module Qaau.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Lemma Yd5i tab keys ns ord cap stride a:
YlW tab ns ord cap ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n ns ->
YB keys((cap+1)*stride)a ->~Yd0B tab ns ord cap a.
Proof.
intros(Floor&NR&OR)KF KN(L&H) [(off&Off&Eq)|[(i&off&B&Off&Eq)|(i&B&Eq)]];apply(f_equal w2n)in Eq.
- destruct Off as[->|[->| ->]];rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia.
- assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(Yq7 ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of in Eq;lia.
- rewrite(YMy ord i cap OR B)in Eq;lia.
Qed.
Theorem Yd5j {F}(s:state 64 F)tab ks ns ord root size pos stride lanes cap live tag leaf i q:
let capbits:=n2w(size*8):word 64 in let addr:=Qlj.slot_address ks i stride in
YCz s tab ns ord root(n2w size)pos cap live tag ->
YdE s tab ks ns ord pos size stride cap ->aligned 3 ks ->stride=8*lanes ->
0<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->w2n i<=cap ->w2n q<w2n capbits ->
YcT(set_memory(YHn(memory s)tab leaf)s)addr q=YcT s addr q.
Proof.
intros bits addr T Layout Ak Step Pos L Tag I Q.
destruct Layout as(R&KF&KN&Pc&Small&_).
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Yblk ks i size stride lanes cap Ak Step Small I Fit)as(_&Cells).
assert(A:addr=(ks+i*n2w stride)%w).
{ unfold addr,Qlj.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Q;rewrite w2n_n2w in Q;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
assert(Same:forall a,Ycy addr size a ->YHn(memory s)tab leaf a=memory s a).
{ intros a K;apply(Yd0F s tab ns ord root(n2w size)pos cap live tag leaf(YiB a(memory s a))T L Tag Pos);[|reflexivity].
intros x Eq Z;change(x=a)in Eq;subst x;eapply(Yd5i tab ks ns ord cap stride a R KF KN);[apply Cells;now rewrite<-A|exact Z]. }
unfold YcT,Yhn,mem_load_byte;cbn[memory be memaddrs set_memory];rewrite Same;[reflexivity|exists(w2n q/8);auto].
Qed.
End Qaau.

Module QHQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QlS.
Definition Yrb {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
YdE s tab ks ns ord pos size stride cap/\Ydf s tab(YrG slots)next cap stride/\
Yu9 s tab ns next live slots/\Ytz pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\
Yx0 s tab ns ord root(n2w size)pos cap live tag/\
YJ6 s ns live tag(fun i=>Qlj.slot_address ks i stride)(n2w(size*8)) /\
YOP s ns live tag(fun i=>Qlj.slot_address ks i stride)(n2w(size*8)).
Theorem Yd5k {F}(s:state 64 F)r pos next live tag slots root leaf:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in
let after:=set_memory(YHn(memory s)tab leaf)s in let p:=YfS(memory s)ns leaf 0 in
aligned 3(array_keys a) ->1<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->leaf<>root ->
Yrb s r pos next live tag slots root ->
Yrb after r(pos-n2w 1)%w next(YUe live p leaf)tag(leaf::p::slots)(Yaa(memory after)tab 56).
Proof.
intros a ns tab size after p Ak Count L Tag Ne(Layout&Head&Pool&Bal&Nx&Bound&Linked&Part&Pref).
set(ks:=array_keys a);set(ord:=array_order a);set(cap:=YcZ a);set(stride:=table_stride r).
change(YdE s tab ks ns ord pos size stride cap)in Layout.
pose proof Layout as(R&KF&KN&C&Width&Len&Str&Keys&Nodes&OldCount&Ord).
pose proof Linked as(Index&Parents&Entries).
assert(Pos:0<w2n pos)by lia.
pose proof(Yd1z s tab ns ord root(n2w size)pos cap live tag leaf Linked Pos L Tag Ne)as Tree.
pose proof(Yd5d s tab ns ord root(n2w size)pos cap live tag leaf Index Parents Entries Pos L Tag Ne next slots Pool ltac:(change(w2n next<=cap+1);change(0<w2n next<=cap)in Nx;lia)Bound)as Free.
fold p after in Free,Tree.
assert(Pred:w2n(pos-n2w 1)%w=w2n pos-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);reflexivity).
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off v ->Yan after tab off v).
{ intros off v O A B D[Dom Word];split;[exact Dom|unfold Yj;change(YHn(memory s)tab leaf(tab+n2w off)%w=panSem.Word v);rewrite(Yd1u s tab ns ord root(n2w size)pos cap live tag leaf off Index L Tag Pos O A B D);exact Word]. }
assert(Cnt:Yan after tab 24(pos-n2w 1)%w)by(exact(proj1(proj2(proj2(proj2(proj1 Tree)))))).
split.
- change(YdE after tab ks ns ord(pos-n2w 1)%w size stride cap).
unfold YdE;repeat first[assumption|solve[lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
- split.
+intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(proj1 Free)|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply Head;auto 8]].
+split;[exact Free|split].
*unfold Ytz in Bal|-*;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;rewrite Pred.
assert(E':(w2n pos-1=?0)=false)by(apply N.eqb_neq;lia);rewrite E';change(w2n next=2*(w2n pos-1)+N.of_nat(S(S(length slots))));rewrite !Nat2N.inj_succ;lia.
*split;[exact Nx|split;[intros i V;exact(Bound i(proj1 V))|split;[exact Tree|]]].
set(stored:=fun i=>Qlj.slot_address ks i stride)in*.
change(YJ6 s ns live tag stored(n2w(size*8)))in Part.
change(YOP s ns live tag stored(n2w(size*8)))in Pref.
change(YJ6 after ns(YUe live p leaf)tag stored(n2w(size*8)) /\YOP after ns(YUe live p leaf)tag stored(n2w(size*8))).
replace(n2w(size*8):word 64)with((n2w size*n2w 8)%w:word 64)in Part,Pref|-*by(apply word_mul_n2w).
apply(Yd5h s tab ns ord root(n2w size)pos cap live tag leaf stored Linked Pos L Tag Ne);[|exact Part|exact Pref].
intros i q V _ Short;apply(Yd5j s tab ks ns ord root size pos stride(table_lanes r)cap live tag leaf i q Index Layout Ak eq_refl Pos L Tag).
-- pose proof(Bound i(proj1 V));change(0<w2n next<=cap)in Nx;lia.
-- rewrite<-word_mul_n2w;exact Short.
Qed.
End QHQ.

Module QVG.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx.
Theorem Yd5l {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->Ytz(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i/\globals t=globals s/\YdE t tab ks ns ord(n2w 1)size stride cap/\
Ydf t tab(YrG rest)next cap stride/\Yu9 t tab ns next(fun j=>j=i)rest/\Ytz(n2w 1)next rest/\
YkI t ns i 24(n2w(size*8)) /\memory t(Yfl ord(n2w 0))=Word i/\Yfq t ns i 16(n2w 0) /\Yfq t ns i 0(n2w 0).
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head(Free&ND&All&Link&Tail)Balance Max M T V Run.
inversion All as[|? ? [Ix _]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Keys&Ns&Count&Ord).
pose proof(Yd02 _ _ _ _ R)as Sep;pose proof R as(Floor&NR&OR).
assert(Access:memaddrs s(YbO ns i(n2w 0))).
{ rewrite(proj2 M);apply Y7f.
- rewrite(Yq7 ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));lia.
- rewrite(Yq7 ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n Yz)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(YbO ns i(n2w 0))mod 8=0).
rewrite(Yq7 ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n i*32+0)with(w2n ns+(w2n i*4)*8)by lia;rewrite N.Div0.mod_add;exact Align. }
assert(L:YkI s ns i 0(YrG rest))by(exact(conj Link Access)).
assert(B:w2n i<=cap)by lia;assert(Zero:w2n(n2w 0:word 64)<cap)by(change(0<cap);lia).
destruct(Yd5U s t tab i(YrG rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Id&G&H&Lay).
destruct(Yd5V s t tab i(YrG rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Tag&Cell&Back&_&Keep).
pose proof(Yd5T s t tab i(YrG rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as Parent.
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|split]]]].
- split;[apply H;left;reflexivity|split;[exact Unique|split]].
+rewrite Forall_forall in Others|-*;intros j J;split;[exact(proj1(Others j J))|intro E;subst j;contradiction].
+apply(YcTT s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB.
apply Keep.
*rewrite(Yq7 ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl);lia.
*intros(off&Off&Eq);assert(Small:off<32)by(destruct Off as[<-|[<-|[<-|[<-|[]]]]];lia);apply(YbXg ns ord cap j i 0 off NR ltac:(lia)B ltac:(reflexivity)Small)in Eq;destruct Eq as[Eq _];subst j;contradiction.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq7 ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl),(YMy ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
*intro Eq;exact(Yy7 tab ns cap j(n2w 0)24 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
*intro Eq;exact(Yy7 tab ns cap j(n2w 0)72 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- split;[|exact(conj Tag(conj Cell(conj Back Parent)))];unfold Ytz in Balance|-*.
change(w2n next=1+N.of_nat(S(length rest)))in Balance;change(w2n next=2+N.of_nat(length rest));rewrite Nat2N.inj_succ in Balance;lia.
Qed.
End QVG.

Module Qaav.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QSV QsT QTE QKe Qaas QJn Q5C QaBs Qlp QaZm QWa.
Lemma Yd5m {F}(s:state 64 F)ns root bits live tag:
YqV s ns bits live tag ->journal_parent_links(memory s)ns root bits live tag ->tag root=bits ->
forall i,live i ->i=root.
Proof.
intros Ord Links Terminal;destruct Links as[Nz Root Children Dist Parent].
intros i;remember(w2n(tag i))as rank eqn:Size;revert i Size;induction rank as[n IH]using(well_founded_induction N.lt_wf_0).
intros i E Alive;destruct(classical_dec(i=root))as[Eq|Different];[exact Eq|].
destruct(Parent i Alive Different)as(P&Int&Edge);set(p:=YfS(memory s)ns i 0)in P,Int,Edge.
destruct(proj2(proj2(Ord p P))Int)as(l&h&LL&HH&VL&VH&SL&SH).
rewrite(Y1I _ _ _ _ _ LL),(Y1I _ _ _ _ _ HH)in Edge.
assert(Lt:w2n(tag p)<n)by(destruct Edge as[<-|<-];lia).
pose proof(IH _ Lt p eq_refl P)as Eq;rewrite Eq,Terminal in Int;contradiction.
Qed.
Lemma Yd5n {F}(s:state 64 F)tab ns ord root bytes pos cap live tag:
Yx0 s tab ns ord root bytes pos cap live tag ->1<w2n pos ->tag root<>(bytes*n2w 8)%w.
Proof.
intros((Ranges&Count&Len&Pos&Nodes&Order&Root& (Tree&_) &_) &Parents&Entries)Many Terminal.
pose proof(Yd5m s ns root _ live tag Tree Parents Terminal)as Unique.
destruct(Entries(n2w 0)ltac:(change(0<w2n pos);lia))as(a&_&La&_&A).
destruct(Entries(n2w 1)ltac:(change(1<w2n pos);lia))as(b&_&Lb&_&B).
rewrite(Unique a La)in A;rewrite(Unique b Lb),A in B;discriminate.
Qed.
End Qaav.

Module Qaaw.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN.
Definition Yd5o {F}(s:state 64 F)r:=
let arr:=table_arrays_at r in let tab:=Yx r in let ns:=array_nodes arr in let size:=Yau r in let stride:=table_stride r in let cap:=YcZ arr in
exists root next slots,YdE s tab(array_keys arr)ns(array_order arr)(n2w 1)size stride cap/\
Ydf s tab(YrG slots)next cap stride/\ Yu9 s tab ns next(fun i=>i=root)slots/\
Ytz(n2w 1)next slots/\0<w2n root<w2n next/\w2n next<=cap/\Yan s tab 56 root/\
YqV s ns(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) /\Yfq s ns root 16(n2w 0).
Lemma Yd5p {F}(s t:state 64 F)r hp:
Ybe s hp r ->Yd5o s r ->code s=Yi ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&_) (root&next&slots&Layout&Head&Pool&Bal&R&Lim&Root&Tree&Back)C T Run.
exact(proj1(YcTi s t hp(Yx r)(table_arrays_at r)(Yau r)(table_stride r)root next slots Min Ak An Ao End Layout Head Pool Bal R Lim Root Tree Back C T Run)).
Qed.
Import QaQ QaK Qh0 Qaap Qbj Qap Qak Qas.
End Qaaw.

Module Qaax.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QSV QsT QTE QKe Qaas QJn Q5C QaBs Qlp QaZm QWa.
Lemma Yd5q {F}(s:state 64 F)tab nodes next(live:word 64->Prop)slots:
Yu9 s tab nodes next live slots ->Ytz(n2w 1)next slots ->
(forall i,live i ->0<w2n i<w2n next) ->forall i j,live i ->live j ->i=j.
Proof.
intros(_&Unique&Valid&_)Bal Range i j I J;destruct(classical_dec(i=j))as[Eq|Diff];[exact Eq|exfalso].
rewrite Forall_forall in Valid;set(items:=i::j::slots).
assert(ND:List.NoDup items).
{ constructor;[intros[Eq|Hit];[congruence|exact(proj2(Valid i Hit)I)]|constructor;[intro Hit;exact(proj2(Valid j Hit)J)|exact Unique]]. }
set(num:=fun w:word 64=>N.to_nat(w2n w)).
assert(Inj:forall x y,num x=num y ->x=y).
{ intros x y Eq;unfold num in Eq;apply N2Nat.inj in Eq;rewrite<-(n2w_w2n x),<-(n2w_w2n y),Eq;reflexivity. }
assert(Mapped:List.NoDup(map num items)).
{ induction ND as[|x xs Sep ND IH];[constructor|constructor;[intro In;apply in_map_iff in In as(y&Eq&Y);apply Sep;rewrite<-(Inj y x Eq);exact Y|exact IH]]. }
assert(Sub:List.incl(map num items)(List.seq 1(N.to_nat(w2n next)-1))).
{ intros x X;apply in_map_iff in X as(y& <- &Y);apply in_seq.
assert(B:0<w2n y<w2n next).
{ destruct Y as[<-|[<-|Hit]];[exact(Range i I)|exact(Range j J)|exact(proj1(Valid y Hit))]. }
unfold num;lia. }
pose proof(NoDup_incl_length Mapped Sub)as Too;rewrite length_map,length_seq in Too;unfold items in Too;cbn[length]in Too.
unfold Ytz in Bal;change(w2n next=2+N.of_nat(length slots))in Bal;lia.
Qed.
End Qaax.

Module QCJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QlS QTE QHQ Qaav.
Lemma YJi {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
Yrb s r pos next live tag slots root ->Yrb t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree&Part&Pref).
pose proof(Yd5b s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|split;[exact Tree|exact(conj Part Pref)]]]]]]].
Qed.
Theorem Yd5r {F}(s t:state 64 F)r pos next live tag slots root:
let tab:=Yx r in let ns:=array_nodes(table_arrays_at r)in let size:=Yau r in
aligned 3(array_keys(table_arrays_at r)) ->1<w2n pos ->Yrb s r pos next live tag slots root ->
code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf/\tag leaf=(n2w size*n2w 8)%w/\leaf<>root/\
let p:=YfS(memory s)ns leaf 0 in
Yrb t r(pos-n2w 1)%w next(YUe live p leaf)tag(leaf::p::slots)(Yaa(memory t)tab 56).
Proof.
intros tab ns size Ak Many Rep C T Run;pose proof Rep as(_&_&_&_&_&_&Linked&_).
pose proof Linked as(Index&_).
destruct(Yd0K s t tab ns _ root(n2w size)pos _ live tag Index C T Run)as(leaf&L&Tag&_&M).
assert(D:leaf<>root)by(intro E;apply(Yd5n _ _ _ _ _ _ _ _ _ _ Linked Many);now rewrite<-E).
exists leaf;split;[exact L|split;[exact Tag|split;[exact D|]]].
pose proof(Yd5k s r pos next live tag slots root leaf Ak Many L Tag D Rep)as Post.
set(after:=set_memory(YHn(memory s)tab leaf)s).
rewrite M;apply(YJi after t);[exact M|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact Post].
Qed.
Lemma Yd5s {F}(s:state 64 F)r hp pos next live tag slots root:
let a:=table_arrays_at r in 1<=array_half a ->aligned 3(array_keys a) ->aligned 3(array_nodes a) ->aligned 3(array_order a) ->
w2n(array_order a)+(YcZ a+1)*8<=w2n hp ->0<w2n pos ->Yrb s r pos next live tag slots root ->
YYd s hp(Yx r)(Yau r)(table_stride r)a.
Proof.
intros a Min Ak An Ao End Pos(Layout&Head&Pool&Bal&Nx&Bound& (Index&_) &Part&Pref).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists pos,next,live,slots;split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|right;split;[exact Pos|exists root,tag;exact(conj Index(conj Part Pref))]]]]]]].
Qed.
End QCJ.

Module QoX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QlS QTE QHQ Qaav QaJT Qaaw Qaax QCJ QSI.
Lemma Yd5t {F}(s:state 64 F)r next live tag slots root:
Yrb s r(n2w 1)next live tag slots root ->Yd5o s r.
Proof.
intros(Layout&Head&Pool&Bal&Nx&Bound& (Index&Links&Entries) &Part&Pref).
pose proof Index as(Ranges&P&Len&Count&Ns&O&Root& (Ord&Live&_) &Last).
pose proof(Yd5q s _ _ _ _ _ Pool Bal Bound)as Single.
destruct(Entries(n2w 0)ltac:(reflexivity))as(i&Cell&I&Bits&Back).
pose proof(Single i root I Live)as Eq;subst i.
exists root,next,slots;split;[exact Layout|split;[exact Head|split]].
- destruct Pool as(H&U&Valid&L);split;[exact H|split;[exact U|split;[|exact L]]].
eapply Forall_impl;[|exact Valid];intros i[B D];split;[exact B|intros ->;contradiction].
- split;[exact Bal|split;[exact(Bound root Live)|split;[exact(proj2 Nx)|split;[exact Root|split]]]].
+intros i ->;destruct(Ord root Live)as(Tag&_);rewrite Bits in Tag;split;[exact Tag|split;[lia|tauto]].
+unfold Yfq;rewrite(loaded_word _ _);f_equal;exact Back.
Qed.
Definition YCB {F}(s:state 64 F)r:=
Yd6 s(Yx r) \/exists pos next live tag slots root,0<w2n pos/\Yrb s r pos next live tag slots root.
Theorem Yd5u {F}(s t:state 64 F)hp r ret:
Ybe s hp r ->YCB s r ->code s=Yi ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r) /\YCB t r.
Proof.
intros Ready Shape C T Run;destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(YaXt s t ret C Run Miss)as Eq.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)Eq).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct Ready as(Base&Width&Wide&Rep);split.
- apply(Yly s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte);intros;now rewrite Mem.
- destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Rep')].
+left;unfold Yd6,Yj in*;now rewrite Mem.
+right;exists pos,next,live,tag,slots,root;split;[exact P|exact(YJi s t _ _ _ _ _ _ _ Mem Dom Byte Rep')]. }
subst ret;destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Rep)].
{ pose proof(YcAf s t _ _ C T Empty Run);discriminate. }
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite<-(n2w_w2n pos),One;reflexivity);subst pos.
pose proof(Yd5t s r next live tag slots root Rep)as Single;split;[exact(Yd5p s t r hp Ready Single C T Run)|left].
destruct Single as(i&frontier&free&Layout&Head&Pool&Bal&I&Limit&Root&Order&Back).
destruct Layout as(Ranges&_&_&_&_&Len&_&_&Nodes&Count&_).
exact(proj2(proj1(proj2(YcTd s t _ _ i _(YcZ(table_arrays_at r))frontier free Pool Bal I ltac:(lia) (Yd02 _ _ _ _ Ranges)C T Len Nodes Root Count Order Back Run)))).
- destruct Ready as(_&_&_&Min&Ak&An&Ao&End&_).
destruct(Yd5r s t r pos next live tag slots root Ak ltac:(lia)Rep C T Run)as(i&L&Tag&D&Post).
assert(Pred:0<w2n(pos-n2w 1)%w)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);change(0<w2n pos-1);lia).
split;[eapply Yd5s;[exact Min|exact Ak|exact An|exact Ao|exact End|exact Pred|exact Post]|right;do 6 eexists;exact(conj Pred Post)].
Qed.
End QoX.

Module Qaay.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP QgD QaA Qbb QcN QoX Qaaw QHQ QCJ Qaa4 Q5C QaBs QaQ QTb QaCI QaCJ Qsp QeT Qa5 Qg0 Qfi QaJo QaCH QWa QaZi QaZe QSV QJn Qdz Qjx Qjc QR4.
Lemma Yd5v {F}(s:state 64 F)r idx next slots:
let a:=table_arrays_at r in let tab:=Yx r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
0<w2n idx<w2n next ->w2n next<=cap ->
YdE s tab keys nodes order(n2w 1)size stride cap ->Ydf s tab(YrG slots)next cap stride ->
Yu9 s tab nodes next(fun i=>i=idx)slots ->Ytz(n2w 1)next slots ->Yan s tab 56 idx ->
YqV s nodes(n2w(size*8))(fun i=>i=idx)(fun _=>n2w(size*8)) ->
memory s(Yfl order(n2w 0))=Word idx ->Yfq s nodes idx 16(n2w 0) ->Yfq s nodes idx 0(n2w 0) ->
Yrb s r(n2w 1)next(fun i=>i=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap B Max Layout Head Pool Bal Root Tree Entry Back Parent.
split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[change(0<w2n next<=cap);lia|split;[intros i ->;exact B|]]]]]].
split;[|split;[apply YbbL|apply YbbM]].
change(Yx0 s tab nodes order idx(n2w size)(n2w 1)cap(fun j=>j=idx)(fun _=>n2w(size*8))).
destruct Layout as(R&_&_&P&_&Len&_&_&Ns&Count&Ord).
split.
- split;[exact R|split;[exact P|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
+split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;change(w2n idx<=cap);lia|]]].
intros i ->_;split;[unfold Ykd,Yfq in*;rewrite Back;apply N.le_0_l|contradiction].
+intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite<-(n2w_w2n j),E;exists idx;auto.
- rewrite word_mul_n2w;split.
+constructor;[intros i ->Eq;rewrite Eq in B;change(0<0<w2n next)in B;lia|unfold YfS,Yfq in*;rewrite Parent;reflexivity|intros i off Alive Int;contradiction|intros i Alive Int;contradiction|intros i ->D;contradiction].
+intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite<-(n2w_w2n j),E.
exists idx;split;[exact Entry|split;[reflexivity|split;[reflexivity|unfold YfS,Yfq in*;rewrite Back;reflexivity]]].
Qed.
End Qaay.

Module QVH.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP QgD QaA Qbb QcN QoX Qaaw QHQ QCJ Qaa4 Q5C QaBs QaQ QTb QaCI QaCJ Qsp QeT Qa5 Qg0 Qfi QaJo QaCH QWa QaZi QaZe QSV QJn Qdz Qjx Qjc QR4 Qaay QQc QkV.
Theorem Yd5w {F}(s t:state 64 F)r idx next slots ret:
let a:=table_arrays_at r in let tab:=Yx r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
0<w2n idx<w2n next ->w2n next<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->
YdE s tab keys nodes order(n2w 1)size stride cap ->Ydf s tab(YrG slots)next cap stride ->
Yu9 s tab nodes next(fun j=>j=idx)slots ->Ytz(n2w 1)next slots ->
YkI s nodes idx 24(n2w(size*8)) ->memory s(Yfl order(n2w 0))=Word idx ->Yfq s nodes idx 16(n2w 0) ->Yfq s nodes idx 0(n2w 0) ->
evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yrb t r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap Inside Max T I Layout Head Pool Bal Tag Entry Back Parent Run.
assert(Ix:w2n idx<=cap)by lia;set(pos:=n2w 0:word 64);assert(P:w2n pos<=cap)by apply N.le_0_l.
pose proof(Yd2M s t tab nodes order cap idx ret(proj1 Layout)Ix T I Parent Run)as Parent'.
destruct Layout as(R&KL&KR&PC&Width&L&S&K&N&C&O).
destruct(YbWQ s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)
as(ns&ord&capacity&_&_&_&_&_&NewN&NewO&Root&Order&Tree).
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbH _ _ _(Var Local(strlit "nl"))_ _(Ybd _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yj;rewrite Other;[exact Old|]].
intro Eq;apply Ydn in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yan u tab 40 ns)in NewN;change(Yan u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as<-;injection EO as<-.
split;[exact(proj2(Ybj _ _ _ _ Put))|].
apply(YJi u(empty_locals u)r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx eq_refl eq_refl eq_refl).
apply(Yd5v u r idx next slots Inside Max).
- change(YdE u tab keys nodes order(n2w 1)size stride cap);unfold YdE;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- destruct Pool as(H&Unique&All&Links);split;[eapply Keep;[reflexivity|discriminate|exact H]|split;[exact Unique|split;[exact All|]]].
apply(YcTT s u nodes slots Links);intros j J;rewrite Forall_forall in All;pose proof(proj1(All j J))as JB;apply Other;intro Eq;exact(Yy7 tab nodes cap j(n2w 0)56(Yd02 _ _ _ _ R)ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- exact Bal.
- exact Root.
- exact Tree.
- exact Order.
- unfold Yfq;rewrite Other;[exact Back|intro Eq;exact(Yy7 tab nodes cap idx(n2w 16)56(Yd02 _ _ _ _ R)Ix eq_refl eq_refl(eq_sym Eq))].
- exact Parent'.
Qed.
End QVH.

Module QV2.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE.
Theorem Yd5x {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->Ytz(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\Yrb t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PoolEn:Yu9 entry tab ns next(fun _=>False)(i::rest))by(exact(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd5l entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yu9 pre tab ns next(fun j=>j=i)rest)by(exact(Yd5b z pre _ _ _ _ _ eq_refl eq_refl New)).
destruct(Yd5w pre u r i next rest ret Inside Max(Yat s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Lay H PoolPre B Tag Cell Back Parent Tail)as(Glob&Linked).
split;[change(globals u=globals s);rewrite Glob;exact G|eapply(YJi u);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QV2.

Module QWm.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT.
Theorem Yd5y {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord(n2w 0)size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next(fun _=>False)(i::rest) ->Ytz(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\Yrb t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyK entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ymm YrC panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrC,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab i next cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdE z tab ks ns ord(n2w 0)size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yu9 st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd5b s st0 _ _ _ _ _ Mem Dom Pool)).
destruct(Yd5x st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YQ _ entry _ _ Call M)T0 V0 R)as(Globals&Linked).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|apply(YJi fin);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QWm.

Module QWb.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP QJn QgD QaA Qbb QcN QoX Qaaw QHQ QCJ Qaa4 Q5C QaBs QaQ QTb QaCI QaCJ Qsp QeT Qa5 Qg0 Qfi.
Theorem Yd5z {F}(s t:state 64 F)r hp value ret:
let tab:=Yx r in let a:=table_arrays_at r in let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
YYq s hp tab size stride a ->Yd6 s tab ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\Yrb t r(n2w 1)(n2w 2)(fun i=>i=n2w 1)(fun _=>n2w(size*8))[](n2w 1).
Proof.
intros tab a size stride cap(Min&_&_&_&_&Shape)Empty M T V Run.
assert(Cap:2<=cap)by(unfold cap,YcZ;lia).
assert(LayHead:YdE s tab(array_keys a)(array_nodes a)(array_order a)(n2w 0)size stride cap/\Ydf s tab(n2w 0)(n2w 1)cap stride).
{ destruct Shape as[(L&H&_)|(pos&next& (_&root&live&tag& (Index&_) &Bound) &_)];[exact(conj L H)|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd6 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
destruct LayHead as(Layout&Head).
destruct(YbWh s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as(G&Ready).
pose proof(Yd2O s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as Parent.
split;[exact G|];pose proof Ready as(L&H&_).
split;[exact L|split;[exact H|split;[eapply YcTa;exact H|split;[reflexivity|split;[change(0<2<=cap);lia|split;[intros i ->;change(0<1<2);lia|]]]]]].
split;[exact(Yd2P t tab(array_keys a)(array_nodes a)(array_order a)size stride cap ltac:(lia)Ready Parent)|split;[apply YbbL|apply YbbM]].
Qed.
End QWb.

Module Qaaz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMu Qa1 QgM Q5c QaaP QaaQ QaaR QX4 Qbz QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QY Qad Qak Qc7 QpO QCq QmG QeX QcK Qap Qat QaE Qa0 QaJt QaJr QsB QaAm QQB.



Definition Yd60(m:Yyy)child ti ni:=
w2n(Yaa m(Yaa m child ti)24)-w2n(Yaa m child ni).

Lemma Yd61 {F} tab bytes saved m:
@Yd36 F tab bytes m ->
exists fuel n,rollback_pass_bound fuel(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n/\
N.of_nat n<=YbWN/\ N.of_nat n<=w2n(Yaa m tab 24)-w2n saved.
Proof.
intros Layout;destruct Layout as[Empty|(st&nodes&order&root&count&cap&live&tag& <- &Linked)].
- destruct(N.leb_spec(w2n(Yaa m tab 24))(w2n saved))as[Idle|Active].
+exists O,O;split;[cbn[rollback_pass_bound];assert((w2n(Yaa m tab 24)<=?w2n saved)=true)as A by(apply N.leb_le;exact Idle);rewrite A;reflexivity|cbn;lia].
+destruct(Yd39(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved Empty)as(n&R&B).
exists 1%nat,n;split;[exact R|rewrite reflected_heap_node_limit;lia].
- assert(L:@Yd36 F tab bytes(memory st))by(right;exists st,nodes,order,root,count,cap,live,tag;auto).
destruct(Yd38 tab bytes saved(memory st)L)as(n&R&B).
eexists;exists n;split;[exact R|split;[|exact B]].
pose proof Linked as((Range&Pos&_& [_ Count] &_) &_);unfold Yaa,Yj in*;rewrite Count in B;
change(N.of_nat n<=w2n count-w2n saved)in B.
pose proof(YbWO _ _ _ _ Range).
lia.
Qed.
End Qaaz.

Module Qab0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU QaMu QG QJ QQ QaJt QaJr Qbz QaJY QsB.
Open Scope N_scope.

Import Qat QaE QaMv QoX QCJ QHQ QaaQ Qaaz QcN Qas Qa5 QaAm Qc9 QQB QY Qjc.
Lemma Yd62 {F}(s:state 64 F)r:
YCB s r ->@Yd36 F(Yx r)(n2w(Yau r))(memory s).
Proof.
intros[Empty|(pos&next&live&tag&slots&root&P&_&_&_&_&_&_&Linked&_)].
- left;unfold Yaa,Yd6,Yj in*;rewrite Empty;reflexivity.
- right;exists s,(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),root,pos,(YcZ(table_arrays_at r)),live,tag;auto.
Qed.
End Qab0.

Module Qcp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QTE QHQ Qaav QaJT Qaaw Qaax QCJ QSI QoX QlS Qab0 QPj QsB Qoe.
Definition YaP {F}(s:state 64 F)hp r:=Ybe s hp r/\YCB s r.
Lemma YhG {F}(s t:state 64 F)hp r:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YaP s hp r ->YaP t hp r.
Proof.
intros M D B((Base&Width&Wide&Rep) &L);split.
- split;[exact Base|split;[exact Width|split;[exact Wide|]]];apply(Yly s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl D B);intros;now rewrite M.
- destruct L as[Empty|(pos&next&live&tag&slots&root&Pos&Linked)];[left;unfold Yd6,Yj in*;now rewrite M|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(YJi s t _ _ _ _ _ _ _ M D B Linked)].
Qed.
Lemma Yh3 {F}(s t:state 64 F)hp r:Yl t=Yl s ->YaP s hp r ->YaP t hp r.
Proof. intro E;apply(YhG s t hp r(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). Qed.
Theorem Yd63 {F}(s t:state 64 F)hp r:
mapped s ->Ya s(strlit "t")(Yx r) ->YaP s hp r ->evaluate(truncate_body,s)=(None,t) ->
locals t=locals s/\YaP t hp r.
Proof.
intros M T Live Run;destruct(YaXx s t(proj1 M)Run)as(Loc&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
split;[exact Loc|];destruct(Yh3 s en hp r At Live)as(Ready&Links).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
destruct(Yd5u en last hp r ret Ready Links Code(Tab _ T)Del)as(Rep&Shape).
apply(Yh3 last t hp r End);split;[destruct Ready as(Base&Width&Wide&_);exact(conj Base(conj Width(conj Wide Rep)))|exact Shape].
Qed.
Theorem Yd64 {F}(s t:state 64 F)hp r saved:
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "n")saved ->YaP s hp r ->truncate_reached s t ->
mapped t/\Ya t(strlit "t")(Yx r) /\Ya t(strlit "n")saved/\YaP t hp r.
Proof.
intros M T N Live Reach;induction Reach as[|st u Path IH On Body];[auto|].
destruct IH as(Map&Tab&Cut&Row).
assert(Dec:YaP(dec_clock st)hp r)by(apply(Yh3 st _ hp r);[unfold Yl,dec_clock;destruct st;reflexivity|exact Row]).
destruct(Yd63(dec_clock st)u hp r Map Tab Dec Body)as(Loc&Kept).
split;[exact(YQ _ _ _ _ Body Map)|split;[unfold Ya;rewrite Loc;exact Tab|split;[unfold Ya;rewrite Loc;exact Cut|exact Kept]]].
Qed.
End Qcp.

Module QDq.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX.
Theorem Yd65 {F}(s t:state 64 F)hp r value ret:
Ybe s hp r ->Yd6 s(Yx r) ->mapped s ->Ya s(strlit "t")(Yx r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\YaP t hp r.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd6 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
assert(Post:globals t=globals s/\exists frontier idx rest,Yrb t r(n2w 1)frontier(fun j=>j=idx)(fun _=>n2w(Yau r*8))rest idx).
{ destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold Ytz in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:YYq s hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(Yd5z s t r hp value ret Fresh Empty M T V Run)as(G&L);split;[exact G|do 3 eexists;exact L].
- assert(Pool':Yu9 s(Yx r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(Yd5y s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(G&L);split;[exact G|do 3 eexists;exact L]. }
destruct Post as(G&frontier&idx&rest&L);split;[exact G|split].
- split;[exact Base|split;[exact Width|split;[exact Wide|eapply Yd5s;[exact Min|exact Ak|exact An|exact Ao|exact End| |exact L];reflexivity]]].
- right;do 6 eexists;split;[|exact L];reflexivity.
Qed.
End QDq.

Module QXI.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QaaC Qaa2.
Lemma Yd66 {F}(s:state 64 F)r pos next live tag root:
let a:=table_arrays_at r in Yrb s r pos next live tag[]root ->
Y28 s(Yx r)(array_keys a)(array_nodes a)(array_order a)(Yau r)(table_stride r)(YcZ a)pos next.
Proof.
intros a(Lay&Head&Pool&Balance&Nx&Bound&Journal&Part&Prefix).
split;[exact(conj Lay Head)|exists root,live,tag;split;[exact(conj(conj(proj1 Journal)(conj Part Prefix))Journal)|exact Bound]].
Qed.
Lemma Yd67 {F}(s:state 64 F)r pos next:
let a:=table_arrays_at r in
Y28 s(Yx r)(array_keys a)(array_nodes a)(array_order a)(Yau r)(table_stride r)(YcZ a)pos next ->
Ytz pos next[] ->0<w2n next<=YcZ a ->
exists live tag root,Yrb s r pos next live tag[]root.
Proof.
intros a((Lay&Head) &root&live&tag& ((Index&Part&Prefix) &Journal) &Bounds)Balance Nx.
exists live,tag,root;split;[exact Lay|split;[exact Head|split;[apply(YcTa s _ _ _ _ _ live Head)|]]].
exact(conj Balance(conj Nx(conj Bounds(conj Journal(conj Part Prefix))))).
Qed.
End QXI.

Module QpK.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QXI QaaC QaaG QaaH QlV Ql2.
Definition relocated_row r keys nodes order:=
Build_table_instance(Yx r)(Yau r)(table_lanes r)
(Build_table_arrays keys nodes order(YcZ(table_arrays_at r))).
Theorem Yd68 {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let cap:=YcZ a in let size:=Yau r in
Ybe s hp r ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd66 s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Ytz in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcZ,a;lia).
destruct(Yd2o s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd67 t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split;[exact(conj Base(conj Width(conj Wide(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':Ytz cnt next[])by(unfold Ytz;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=YcZ(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd67 t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd5s t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
End QpK.

Module Qab1.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE Q23 QIX QkV QxG QgP QTc.
Theorem Yd69 {F} (s t:state 64 F)tab next successor frontier size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab next frontier cap stride ->next<>n2w 0 ->YkI s nodes next 0 successor ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(Yfl order j)=memory s(Yfl order j)).
Proof.
intros M T V H NZ Link B P Lay Run;destruct(Yd5V s t tab next successor frontier size stride keys nodes order pos cap value ret M T V H NZ Link B P Lay Run)as(_&_&_&_&Keep).
pose proof(proj1 Lay)as R;pose proof R as(Lo&NR&OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(YbO nodes i(n2w off)))by(rewrite(Yq7 nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YbXE tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k&In&Eq);apply D;exact(proj1(YbXg nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Yfl order j)=w2n order+w2n j*8)by exact(YMy _ _ _ OR J).
assert(A:w2n nodes<=w2n(Yfl order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+intros(k&In&Eq);apply(proj1(YbXE tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YMy _ pos _ OR ltac:(lia))in Eq;lia.
Qed.
End Qab1.

Module Qab2.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7 QTc Qab1 QTi QaZy QWa QaZs QaZi QaJo.
Theorem Yd6A {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab next frontier cap stride ->YkI s nodes next 0 successor ->
((successor=n2w 0/\ ni=frontier) \/ (successor=ni/\ exists tail,YkI s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits).
Proof.
intros count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head Link Mode B BI Dist IZ Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yd5U entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd5V entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd69 entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkI pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(Yx0 fin tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits)).
apply(Yd28 pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(YXG pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(Yd21 s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
- exact B.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply Yat;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(Ykd z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold YfS;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold YfS,Yfq in*;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End Qab2.

Module Qab3.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa.
Definition YQ3(frontier:word 64)(rest:list(word 64)):=match rest with[]=>frontier|j::_=>j end.
Definition YRi(frontier:word 64)(rest:list(word 64)):=match rest with[]=>(frontier+n2w 1)%w|_=>frontier end.
Lemma Yd6B {F}(s:state 64 F)r j:
let a:=table_arrays_at r in let tab:=Yx r in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcZ a in
mapped s ->sourceBase<=w2n tab ->aligned 3 ns ->YlW tab ns ord cap ->w2n j<=cap ->memaddrs s(YbO ns j(n2w 0)).
Proof.
intros a tab ns ord cap M Low Align R B;pose proof(Yd02 _ _ _ _ R)as Sep;destruct R as(Floor&NR&OR).
rewrite(proj2 M);apply Y7f.
- rewrite(Yq7 ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);lia.
- rewrite(Yq7 ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n Yz)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(YbO ns j(n2w 0))mod 8=0).
rewrite(Yq7 ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n j*32+0)with(w2n ns+(w2n j*4)*8)by lia;rewrite N.Div0.mod_add;exact Align.
Qed.
Theorem Yd6C {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab ns ord(YpI p ni root)(n2w size)(pos+n2w 1)%w cap(Yj5 live ni i)(Ylb tag ni i d bits) /\
Ytz(pos+n2w 1)%w(YRi frontier rest)(tl rest) /\w2n(YRi frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&_)Sub Path Cut M T D V N P Run.
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:YlW tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold Ytz in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrG rest=n2w 0/\ni=frontier) \/ (YrG rest=ni/\exists tail,YkI s ns ni 0 tail)) /\
w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YQ3;split.
+right;split;[reflexivity|exists(YrG rest);split;[exact JLink|exact(Yd6B s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
split;[exact(Yd6A s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrG rest)frontier ni n p d live tag value ret Lay Linked Head L Mode ltac:(lia)IB Dist IZ Room Nz NotLive Dead Sub Path Cut M T D V N P Run)|].
assert(Inc:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
unfold Ytz;rewrite Inc;assert(E:(w2n pos+1=?0)=false)by(apply N.eqb_neq;lia);rewrite E;destruct rest as[|j rest].
- change(w2n frontier=2*w2n pos+1)in Bal;unfold YRi;rewrite Yq by lia;unfold cap,YcZ in*;cbn[tl length];lia.
- change(w2n frontier=2*w2n pos+N.of_nat(S(S(length rest))))in Bal;rewrite !Nat2N.inj_succ in Bal;change(w2n frontier=2*(w2n pos+1)+N.of_nat(length rest) /\w2n frontier<=cap);lia.
Qed.
End Qab3.

Module Qab4.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx Qab3 QaZx QaZw.
Theorem Yd6D {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord pos size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i/\YdE t tab ks ns ord pos size stride cap/\
Ydf t tab(YrG rest)next cap stride/\Yu9 t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
destruct(Yd27 s t tab ns ord i(YrG rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id&Mark&Fields&Old&Orders).
destruct(Yd26 s t tab ns i(YrG rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_&_&Mem).
pose proof(Yd02 _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yj t tab off=if decide((tab+n2w off)%w=(tab+n2w 72)%w)then Word(YrG rest)else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Mem,YTb;[reflexivity|].
intros(k&In&Eq);exact(Yy7 tab ns cap i(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>72 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply Ydn in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydf t tab(YrG rest)next cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- split;[rewrite Dom;exact(proj1 Free)|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB&JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YcTT s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End Qab4.

Module Qab5.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx Qab3 QaZx QaZw QaAp.
Lemma Yd6E {F}(s t:state 64 F)r pos next live bit ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
YdE s tab ks ns ord pos size stride cap ->Ydf s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\YdE t tab ks ns ord pos size stride cap/\
Ydf t tab(n2w 0)(next+n2w 1)%w cap stride/\Yu9 t tab ns(next+n2w 1)%w live[].
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
assert(U:YDT s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_&N&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbWY s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id&Mem).
pose proof(Yd02 _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yj t tab off=if decide((tab+n2w off)%w=(tab+n2w 64)%w)then Word(next+n2w 1)%w else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Mem,YTb;[reflexivity|].
intros(k&In&Eq);exact(Yy7 tab ns cap next(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>64 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply Ydn in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydf t tab(n2w 0)(next+n2w 1)%w cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- apply Slot;[lia|discriminate|apply Head;auto].
- split;[rewrite Dom;exact(proj1(Head 64 next ltac:(auto)))|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[constructor|split;constructor]].
Qed.
End Qab5.

Module Qab6.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx Qab3 QaDw Q2F Q0E.
Theorem Yd6F {F}(s t:state 64 F)r count next live slots ni nl n p ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
YdE s tab ks ns ord count size stride cap ->Ydf s tab(YrG slots)next cap stride ->
Yu9 s tab ns next live slots ->w2n next<=cap+1 ->
live ni ->live nl ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YdE t tab ks ns ord count size stride cap/\Ydf t tab(YrG slots)next cap stride/\Yu9 t tab ns next live slots.
Proof.
intros a tab ks ns ord size stride cap Layout Head(Free&ND&All&Links)Max Li Ll Ln Bi Bl Bn Bp T I L N P Run.
pose proof Layout as(R&KF&KN&Pos&W&Len&Str&Key&Ns&Count&Ord);pose proof R as(HR&NR&OR).
assert(Read:eval s(Yez 40)=Some(ValWord ns))by(exact(Ydg s tab 40 ns T(proj1 Ns)(proj2 Ns))).
pose proof(Yd02 _ _ _ _ R)as Sep.
assert(Slot:forall off w,off+8<=88 ->off<>56 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
assert(Dist:(tab+n2w off)%w<>(tab+n2w 56)%w)by(intro E;apply Ydn in E;[lia|change(off<18446744073709551616);lia|reflexivity]).
assert(Away:QBI.YvA(tab+n2w off)%w ns((cap+1)*32))by(left;rewrite Yq by(pose proof(w2n_lt ns);lia);lia).
unfold Yj;rewrite(Ybjg s t tab ns ord cap ni nl n p ret(tab+n2w off)%w R Dist Away Bi Bl Bn Bp T Read I L N P Run);exact V. }
assert(H:Ydf t tab(YrG slots)next cap stride).
{ intros off v Case;apply Slot;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|exact(Head off v Case)]. }
split;[unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]].
split;[apply H;left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(YcTT s t ns slots Links);intros j J;rewrite Forall_forall in All;destruct(All j J)as(JB&Dead);assert(BJ:w2n j<=cap)by lia.
destruct(YbXn s t tab ns ni nl n p ret T Read I L N P Run(YbO ns j(n2w 0)))as[Same|(v&Val&In)];[exact Same|exfalso].
assert(Hdr:(tab+n2w 56)%w<>YbO ns j(n2w 0))by(exact(Yy7 tab ns cap j(n2w 0)56 Sep BJ eq_refl eq_refl)).
unfold YPF in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbO _ ?i(n2w ?k)=_=>destruct(YbXg ns ord cap i j k 0 NR ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];first[discriminate EO|subst j;contradiction]end.
Qed.
End Qab6.

Module Qab7.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa Qab3 Qab4 Qab5.
Lemma Yd6G {F}(s:state 64 F)tab ns next live more slots:
Yu9 s tab ns next live slots ->(forall j,more j ->live j) ->Yu9 s tab ns next more slots.
Proof. intros(H&U&All&Links)Sub;split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros j(B&Dead);split;[exact B|auto]. Qed.
Theorem Yd6H {F}(s t:state 64 F)r count frontier live nl rest d ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in let ni:=YQ3 frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord count size stride cap ->
Ydf s tab(YrG rest)frontier cap stride ->Yu9 s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni/\YdE t tab ks ns ord count size stride cap/\
Ydf t tab(YrG(tl rest))(YRi frontier rest)cap stride/\
Yu9 t tab ns(YRi frontier rest)(Yj5 live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni Low Al Layout Head Pool Max M T D Run;destruct rest as[|j tail].
- exact(Yd6E s t r count frontier(Yj5 live ni nl)d ret Layout Head Max M T D Run).
- destruct(Yd6D s t r count frontier j tail(fun i=>live i \/i=nl)d ret Low Al Layout Head Pool Max M T D Run)as(Id&Lay&H&New).
split;[exact Id|split;[exact Lay|split;[exact H|]]];apply(Yd6G t tab ns frontier _ _ tail New).
unfold ni,YQ3,Yj5;tauto.
Qed.
End Qab7.

Module Qab8.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa Qab3 Qab4 Qab5 QTE Qab6 Qab7.
Theorem Yd6I {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in let ni:=YQ3 frontier rest in let next:=YRi frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord count size stride cap ->
Ydf s tab(YrG rest)frontier cap stride ->Yu9 s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YdE t tab ks ns ord count size stride cap/\Ydf t tab(YrG(tl rest))next cap stride/\
Yu9 t tab ns next(Yj5 live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6H entry z r count frontier live nl rest d id Low Al Layout Head(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yu9 pre tab ns next(Yj5 live ni nl)(tl rest))by(exact(Yd5b z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Z:Yj5 live ni nl ni)by(right;left;reflexivity).
assert(Y:Yj5 live ni nl nl)by(right;right;reflexivity).
assert(X:Yj5 live ni nl n)by(left;exact Ln).
destruct(Yd6F pre fin r count next(Yj5 live ni nl)(tl rest)ni nl n p ret Lay H PoolPre Max' Z Y X BI BL BN BP Tp Ip Lp Np Pp Tail)as(Lt&Ht&End).
split;[exact Lt|split;[exact Ht|exact(Yd5b fin(YcQ s fin(strlit "ni"))tab ns next(Yj5 live ni nl)(tl rest)eq_refl eq_refl End)]].
Qed.
End Qab8.

Module Qab9.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx Qab3 Qab1.
Theorem Yd6J {F}(s t:state 64 F)r pos next i rest live value ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord pos size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next live(i::rest) ->
w2n next<=cap ->w2n pos<cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i/\globals t=globals s/\YdE t tab ks ns ord(pos+n2w 1)%w size stride cap/\
Ydf t tab(YrG rest)next cap stride/\Yu9 t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max Pos M T V Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al(proj1 Layout)B)]).
destruct(Yd5U s t tab i(YrG rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Id&G&H&Lay).
destruct(Yd69 s t tab i(YrG rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Old&_).
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|]]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB&JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YcTT s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End Qab9.

Module QabA.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QTE Qab8 Qab9 Qab3.
Theorem Yd6K {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YdE t tab(array_keys a)ns ord(pos+n2w 1)%w size(table_stride r)cap/\
Ydf t tab(YrG(tl rest))(YRi frontier rest)cap(table_stride r) /\
Yu9 t tab ns(YRi frontier rest)(Yj5 live ni i)(tl rest) /\
Yx0 t tab ns ord(YpI p ni root)(n2w size)(pos+n2w 1)%w cap(Yj5 live ni i)(Ylb tag ni i d bits) /\
Ytz(pos+n2w 1)%w(YRi frontier rest)(tl rest) /\w2n(YRi frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd6C s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YQ3;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6J entry z r pos frontier i rest live value id Low Al Lay Head(Yd5b s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yu9 pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd5b z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YQ _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YRi frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YRi frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
destruct(Yd6I pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail)as(Lt&Ht&Pt).
split;[exact Lt|split;[exact Ht|split;[exact(Yd5b fin(YcQ s fin(strlit "nl"))tab ns(YRi frontier rest)(Yj5 live ni i)(tl rest)eq_refl eq_refl Pt)|exact(conj Journal(conj Balance NewMax))]]].
Qed.
End QabA.

Module QabB.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QTE Qab8 Qab9 Qab3 QabA.
Lemma Yd6L {F}(s:state 64 F)r pos frontier live tag i rest root:
let ni:=YQ3 frontier rest in let next:=YRi frontier rest in
Yrb s r pos frontier live tag(i::rest)root ->
0<w2n next/\forall j,Yj5 live ni i j ->0<w2n j<w2n next.
Proof.
intros ni next(Layout&Head&Pool&Bal&Nx&Bound&_).
destruct Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Tail];subst.
pose proof Layout as((_&_&Lim) &_);change(w2n Yz)with 2952790016 in Lim.
set(cap:=YcZ(table_arrays_at r))in*.
assert(Fit:w2n frontier+1<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct rest as[|k tail].
- unfold next,YRi;rewrite Yq by exact Fit;unfold ni,YQ3.
split;[lia|intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia]].
- inversion Tail as[|? ? [K _]Rem];subst;unfold next,YRi,ni,YQ3;split;[lia|intros j[J|[->| ->]];auto].
Qed.
End QabB.

Module QabC.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE.
Import alignment.
Import QaC6 Q23 Q4J Qlj QjO Qlp QO0.
Theorem Yd6M {F} (s t:state 64 F)tab next frontier size stride keys nodes order pos cap value key ret:
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w) ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab next frontier cap stride ->next<>n2w 0 ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->YcT t(slot_address keys next stride)bit=YcT s key bit/\
forall old,old<>next ->w2n old<=cap ->YcT t(slot_address keys old stride)bit=YcT s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head NZ Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

destruct(Head 72 next(or_introl eq_refl))as(Fd&Fv).
destruct(YbVx entry z tab next id eq_refl Fd Fv NZ Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yat;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 72)%w ->Yhn pre a=Yhn s a).
{ intros a Safe;change(Yhn z a=Yhn entry a);unfold Yhn,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom&_&End&_);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(Ybay pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(YaS _ _ _)Kp SR Sep Vp(YXG _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Width Tail bit B)as(New&Prior).
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(YcT fin(slot_address keys next stride)bit=YcT s key bit);rewrite New;unfold YcT;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes)by nia.
change(YcT fin(slot_address keys old stride)bit=YcT s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold YcT;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply Ybax;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 72)%w)in Eq;rewrite(Yq tab 72 ltac:(pose proof(w2n_lt keys);lia))in Eq;lia.
Qed.
End QabC.

Module QabD.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QO0 QaCN QgP Q23 QyE QRt QaB8 QaDl.
Theorem Yd6N {F} (s t:state 64 F)tab free next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab free next cap stride ->free<>n2w 0 ->w2n free<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n free*stride \/w2n keys+w2n free*stride+size<=w2n a) ->~YUF nodes free a ->a<>Yfl order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbVx entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YXG pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
intros a Away Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YbjK pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Away Out E D).
Qed.
End QabD.

Module QabE.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C Qdj QaCR QyD Qxy Q7o QaCU QfB QaCa QaCZ QabC Qab1 QabD QTc.
Theorem Yd6O {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->Ydf s tab nl frontier cap stride ->nl<>n2w 0 ->YkI s nodes nl 0 successor ->
YIM s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YSs t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzq by(pose proof(w2n_lt nodes);nia);unfold YzG,YbYx in Above;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj1(YbZ1 tab nodes order cap key size Ranges Above SR j J))as Where.
rewrite Eq,Yq in Where by(pose proof(w2n_lt keys);lia);destruct Ranges as(Floor&_);lia. }
pose proof(Yd6M s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run)as Copy.
destruct(Yd69 s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YIM t nodes root bits cap live tag).
{ apply(YZX s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ykd;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcT t(stored i)q=YcT s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbbP s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:YcT t key d=YcT s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZ1 tab nodes order cap key size Ranges Above SR j J)as(Loc& (Hdr&Node) &Ord).
unfold YcT;fold j;f_equal;apply(YbY3 _ _ _ _ _ Run).
apply(Yd6N s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
rewrite N.mul_add_distr_r,N.mul_1_l in Room;destruct Loc as[Ge|Le];[right|left];clear -Ge Room Prod Width||clear -Le Low;lia.
- intros(off&In&Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybat s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QabE.

Module QabF.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C QjO QaZw QaZx.
Definition Yd6P tab nodes cap cell:=YbY1 tab nodes cap cell/\cell<>(tab+n2w 72)%w.
Lemma Yd6Q tab nodes order cap a:YlW tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->Yd6P tab nodes cap(byte_align a).
Proof.
intros R Lo Hi;split;[exact(YbY2 _ _ _ _ _ R Lo Hi)|intro E;apply(f_equal w2n)in E].
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
rewrite Lane,(Yq tab 72 ltac:(pose proof(w2n_lt a);lia))in E;lia.
Qed.
Lemma Yd6R tab nodes order cap key size j:
YlW tab nodes order cap ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->j<size ->
Yd6P tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YbZ1 tab nodes order cap key size R S Fit j J)as(Loc&Away&_).
split;[exact Away|intro E;rewrite E,Yq in Loc by(destruct R as(Floor&_);pose proof(w2n_lt nodes);lia);destruct R as(Floor&_);lia].
Qed.
Lemma Yd6S {F}(s t:state 64 F)tab nodes i successor cap bit ret:
w2n i<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yan s tab 72 i ->i<>n2w 0 ->YkI s nodes i 0 successor ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,Yd6P tab nodes cap(byte_align a) ->Yhn t a=Yhn s a.
Proof.
intros B Code T Bit Head NZ Link Ns Run a((_&Nodes) &No72).
destruct(Yd26 s t tab nodes i successor bit ret Code T Bit Head NZ Link Ns Run)as(_&_&Mem).
apply(YbY3 _ _ _ _ _ Run);rewrite Mem,YTb.
- destruct(decide _);congruence.
- intros(off&In&Eq);apply(Nodes i off B ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End QabF.

Module QabG.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C QabF QaZw QaZx.
Theorem Yd6T {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzx s tab ni size stride keys nodes order count cap ->YIR s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YSs s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->
Yan s tab 72 ni ->YkI s nodes ni 0 successor ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbO nodes ni(n2w off))).
{ intros off Test;destruct(Yd26 entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_&Dom&_);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yd27 entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzx pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbbU pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(Yd6S entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcT pre(stored i)q=YcT s(stored i)q).
{ intros i q B Q;change(YcT pre)with(YcT z);unfold YcT;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzq;pose proof(w2n_lt nodes);nia).
apply(Yd6Q _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzq by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ykd;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbbP s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybat pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored).
apply(Ybby pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(YcT z key d=Some side);unfold YcT;rewrite Bytes;[exact Query|apply(Yd6R tab nodes order cap key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(YcT pre(stored nl)q=YcT pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End QabG.

Module QabH.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Qlp QaCM QmX Qlj QaC6 Q4J QaBC Q2O QaCQ Q5N QJn QaBs Q5C QaCc QabG.
Theorem Yd6U {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzx s tab ni size stride keys nodes order count cap ->YIR s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YSs s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(YDT s tab ni(n2w cap) \/(Yan s tab 72 ni/\exists successor,YkI s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head&succ&Next)].
- exact(Ybc0 s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(Yd6T s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.
End QabH.

Module QabI.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QabE QabH QTi Qab1 QTc.
Theorem Yd6V {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab next frontier cap stride ->YkI s nodes next 0 successor ->
((successor=n2w 0/\ni=frontier) \/(successor=ni/\exists tail,YkI s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
YuM t tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored.
Proof.
intros count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yd5U entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd5V entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd69 entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkI pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YIR pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yd6O entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YuM fin tab nodes order(YpI p ni root)size count cap(Yj5 live ni next)(Ylb tag ni next d bits)stored).
exact(Yd6U pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YXG pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
End QabI.

Module QabJ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QaCM Qab3 QabA QabB QabI QfB QaCd Qlp Qlj QaBs QaCh QaZz QXI.
Theorem Yd6W {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w((ni+n2w 1)%w)(Yj5 live ni frontier)(Ylb tag ni frontier d bits)[](YpI p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yz)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold Ytz in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybc8 s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd2A s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybc1 s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcTa t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold Ytz;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End QabJ.

Module QabK.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QaCM Qab3 QabA QabB QabI QfB QaCd Qlp Qlj QaBs.
Theorem Yd6X {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=YQ3 frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w(YRi frontier rest)(Yj5 live ni i)(Ylb tag ni i d bits)(tl rest)(YpI p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(Yd6K s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT&HT&PoolT&LinkedT&BalanceT&MaxT).
destruct(Yd6L s r pos frontier live tag i rest root Row)as(NxT&BoundT).
destruct Row as(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&Part&Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:YlW tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold Ytz in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrG rest=n2w 0/\ni=frontier) \/ (YrG rest=ni/\exists tail,YkI s ns ni 0 tail)) /\
w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YQ3;split.
+right;split;[reflexivity|exists(YrG rest);split;[exact JLink|exact(Yd6B s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(Yd6V s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrG rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&PT&ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
End QabK.

Module QV3.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QaCM Qab3 QabA QabB QabI QfB QaCd Qlp Qlj QaBs QabJ QabK.
Definition Yd6Y(frontier:word 64)(slots:list(word 64)):=hd frontier slots.
Definition Yd6Z(frontier:word 64)(slots:list(word 64)):=match slots with[]=>(frontier+n2w 1)%w|_::rest=>YQ3 frontier rest end.
Definition Yd6a(frontier:word 64)(slots:list(word 64)):=match slots with[]=>((frontier+n2w 1)+n2w 1)%w|_::rest=>YRi frontier rest end.
Definition Yd6b(frontier:word 64)(slots:list(word 64))cap:=slots=[] ->w2n frontier+2<=cap.
Theorem Yd6c {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YzG tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d bits)(tl(tl slots))(YpI p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(Yd6W s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd6X s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QV3.

Module QabL.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O.
Import alignment.
Import Parameters.
Import QV3 QHQ QabK Qab3 QCJ Qas Qa5.
Theorem Yd6d {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
YzG tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists p,Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d bits)(tl(tl slots))(YpI p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YJ6 s ns live tag stored(n2w(size*8)))in Parts;change(YOP s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaL s t Yjy ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 ns T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yrb u r pos frontier live tag slots root).
{ apply(YJi s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YCb u ns bits live tag stored n leaf d side)by(change(YCb(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yk7 u ns)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:YcT u key d=Some side)by(change(YcT(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->YcT u key q=YcT u(stored leaf)q)by(change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(Yd6c u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YJi fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End QabL.

Module QabM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QlS QTE QHQ Qaav QLY Qkk QaC8 QaC3 QaZr QaC2 Qdz Qa2z QSV QaA QcN.
Theorem Yd6e {F}(s t:state 64 F)r pos next live tag slots root idx value ret:
let size:=Yau r in let tab:=Yx r in let a:=table_arrays_at r in let nodes:=array_nodes a in let cap:=YcZ a in
Yrb s r pos next live tag slots root ->live idx ->tag idx=n2w(size*8) ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
Yrb t r pos next live tag slots root/\YvJ(YDH r)(memory s)(memory t).
Proof.
intros size tab a nodes cap(Layout&Head&Pool&Bal&Nx&Bound&Linked&Part&Pref)Li Leaf T I V Run.
set(ks:=array_keys a);set(ord:=array_order a);set(stride:=table_stride r).
change(YdE s tab ks nodes ord pos size stride cap)in Layout.
pose proof Layout as(Ranges&Low&Room&P&W&Len&Str&Keys&Ns&Count&Order).
assert(B:w2n idx<=cap)by(pose proof(Bound idx Li);change(0<w2n next<=cap)in Nx;lia).
pose proof(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ybaq _ _ _ _ _ _ Read I V Run)as(Dom&Mem).
assert(Sep:=Yd02 _ _ _ _ Ranges).
assert(Keep:forall off v,off<88 ->Yan s tab off v ->Yan t tab off v).
{ intros off v Fit(D&Cell);split;[now rewrite Dom|unfold Yj;rewrite Mem;[exact Cell|exact(Yy7 tab nodes cap idx(n2w 8)off Sep B ltac:(reflexivity)Fit)]]. }
pose proof(Ybb0 s t tab ks nodes ord root size stride pos cap live tag idx value ret(conj(proj1 Linked)(conj Part Pref))Low Room W Li Leaf T I V Run)as(_&Part' &Pref').
pose proof(Yd20 s t tab nodes ord root(n2w size)pos cap live tag idx value ret Linked Li ltac:(rewrite word_mul_n2w;exact Leaf)T I V Run)as Tree.
split.
- split.
+change(YdE t tab ks nodes ord pos size stride cap);unfold YdE;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split;[apply Keep;[lia|assumption]|]|split;[assumption|]].
+split.
*intros off v Cases;apply Keep;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head _ _ Cases)].
*split.
-- destruct Pool as(H&U&A&Links);split;[apply Keep;[lia|exact H]|split;[exact U|split;[exact A|apply(YcTT s t nodes slots Links)]]].
intros j J;rewrite Forall_forall in A;pose proof(proj1(A j J))as Valid;apply Mem;apply(Yd5Z nodes cap j idx 8(proj1(proj2 Sep)));[change(0<w2n next<=cap)in Nx;lia|exact B|left;reflexivity].
-- exact(conj Bal(conj Nx(conj Bound(conj Tree(conj Part' Pref'))))).
- intros addr Out;apply Mem;intros ->;apply Out;exists nodes,((cap+1)*32);split;[right;right;left;auto|].
unfold YB;rewrite(Yq7 nodes idx(n2w 8)cap(proj1(proj2 Sep))B ltac:(reflexivity));change(w2n(n2w 8:word 64))with 8;lia.
Qed.
End QabM.

Module QW0.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCe Q2O QabL QV3 Qdz Qab3 QHQ QabM QCJ Qas Qa5.
Definition Yd6f {F}(s:state 64 F)r pos frontier live tag slots root:=
Yrb s r pos frontier live tag slots root \/
let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in exists p d,Yrb s r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d(n2w(Yau r)*n2w 8)%w)(tl(tl slots))(YpI p ni root).
Theorem Yd6g {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Yd6f t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrb pre r pos frontier live tag slots root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd6e pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YJi fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrb pre r pos frontier live tag slots root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yd6d pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YJi fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
End QW0.

Module QW9.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QW0 QV3 Qdz QHQ Qab3 QCJ Qas Qa5.
Lemma Yd6h {F}(s t:state 64 F)r pos frontier live tag slots root:
Yl t=Yl s ->Yd6f s r pos frontier live tag slots root ->Yd6f t r pos frontier live tag slots root.
Proof.
intros Fr[Old|(p&d&New)].
- left;exact(YJi s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YJi s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
Qed.
Theorem Yd6i {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yd6f t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd6h last);[reflexivity|].
apply(Yd6g st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJi s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QW9.

Module QabN.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QabD QBI Qaq.
Theorem Yd6j {F}(s t:state 64 F)tab i next size stride ks ns ord pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab i next cap stride ->i<>n2w 0 ->w2n i<=cap ->w2n pos<cap ->
YdE s tab ks ns ord pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab ks ns ord cap stride ->
YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Nz Ix P Layout Call base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YU in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
apply(Yd6N s t tab i next size stride ks ns ord pos cap value ret M T V Head Nz Ix P Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybje tab ns ord cap i cell(proj1 Layout)Ix);unfold YvA;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy ord pos cap OR ltac:(lia))in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QabN.

Module QabO.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx Qab3 QaZx QaZw Qaq QaAp QBI.
Lemma Yd6k {F}(s t:state 64 F)r pos next bit ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
YdE s tab ks ns ord pos size stride cap ->Ydf s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
assert(U:YDT s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_&N&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbWY s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id&Mem).
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi);unfold YU in HT,NS.
rewrite Mem,YTb.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H&_);pose proof(w2n_lt ns);lia);destruct R as(H&_);lia|reflexivity].
- apply(Ybje tab ns ord cap next cell R B);unfold YvA;lia.
Qed.
Theorem Yd6l {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcZ a in
sourceBase<=w2n tab ->aligned 3 ns ->YdE s tab ks ns ord pos size stride cap ->
Ydf s tab i next cap stride ->Yu9 s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,YnB base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkI s ns i 0(YrG rest))by(split;[exact Link|exact(Yd6B s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
destruct(Yd27 s t tab ns ord i(YrG rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id&Mark&Fields&Old&Orders).
destruct(Yd26 s t tab ns i(YrG rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_&_&Mem).
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi);unfold YU in HT,NS.
rewrite Mem,YTb.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H&_);pose proof(w2n_lt ns);lia);destruct R as(H&_);lia|reflexivity].
- apply(Ybje tab ns ord cap i cell R B);unfold YvA;lia.
Qed.
End QabO.
