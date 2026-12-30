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
Module QaaT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qx4 Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZd QaZh QaZi QaZj QaZf QaZk QaZg QaZl QaZm QaZn QaZo QaZp QaZq QaZr QaZs QXt QaaQ QaZV QaZU QaaS QaJv QaAl Qaa QJ.
Lemma Yd3F depth m tab saved:Yaa m tab 56=n2w 0 ->exists n,rollback_pass_bound 1 depth m tab saved=Some n/\(n<=1)%nat.
Proof.
intro Empty;cbn[rollback_pass_bound];destruct(w2n(Yaa m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End QaaT.
Module QCL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMw QaZ QgQ Q42 QaaR QaaS QaaT QYh Qby QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yd3G(F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=Yd3A tab nodes order cap;holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same[Empty|(s&root&count&live&tag& <- &T)].
- left;unfold Yaa in*;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(Yd3B s other tab nodes order root bytes count cap live tag T Same).
Defined.
End QCL.
Module QaaU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Ql6 QaEo Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4.
Lemma Yd3H tab nodes order cap a:Yl5 tab nodes order cap ->Yd3A tab nodes order cap a ->w2n tab<=w2n a/\w2n a+8<=w2n order+(cap+1)*8.
Proof.
intros(H&N&O) [(off&Small& ->)|[(i&off&I&Small& ->)|(i&I& ->)]].
- rewrite Yq by(pose proof(w2n_lt nodes);lia);lia.
- assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yri nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)I ltac:(lia)),Off;lia.
- rewrite(YMW order i cap O I);lia.
Qed.
Theorem Yd3I {F}(s t:state 64 F)aa hp ret:mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->Yd2j s aa ->Ya s(strlit "key_len")(n2w 52) ->Ya s(strlit "cap")(n2w 16) ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists an ao ac sk sn so,fresh_layout t hp sk sn so(n2w 0)52 56 16(n2w 1) /\Yd7 t hp/\
Ybce t sk sn so 16/\owned_below(Yd3G F aa(n2w 20)an ao ac)hp/\
holds(YbBn(Yd3G F aa(n2w 20)an ao ac)(Yd3G F hp(n2w 52)sn so 16))(memory t).
Proof.
intros M Hp0 Base Limit Al(ac&ak&an&ao&pos&next& ((Lay&Head) &root&live&tag& [Route Journal] &Before) &Back&Rest)K C Run.
apply aligned_iff in Al.
change(w2n hp mod 8=0)in Al.
destruct(YbWW s t hp 52 56 16 ret M Hp0 Base Limit Al K C ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Run)as(-> &sk&sn&so&Storage&H&Empty).
destruct Back as(_&_&_&h&Hp&End&_);change(Yo s h)in Hp;unfold Yo in Hp;rewrite Hp0 in Hp;injection Hp as<-.
pose proof(proj1 Lay)as Range;pose proof(proj1 Storage)as Range2.
assert(Below:owned_below(Yd3G F aa(n2w 20)an ao ac)hp).
{ intros a Read;pose proof(Yd3H _ _ _ _ _ Range Read);lia. }
split;[reflexivity|exists an,ao,ac,sk,sn,so;split;[exact(conj Storage H)|split;[exact Empty|]]].
assert(Init:YaJ 0(globals s))by(exists hp;split;[exact Hp0|lia]).
pose proof(Y2v s t _ _ 0 Ybcj M Init Run(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(Ybcb s t hp(n2w 52)(n2w 16)_(proj1 M)Hp0 Limit K C ltac:(reflexivity)Run)as Arrays.
split;[exact(Ybcf t hp sk sn so(n2w 0)52 56 16 Storage Arrays Top)|split;[exact Below|split]].
- intros a A B;pose proof(Below a A);pose proof(Yd3H _ _ _ _ _ Range2 B);lia.
- split.
+apply(YbBp _ hp(memory s));[|exact Below|right;exists s,root,pos,live,tag;auto].
exact(YbnA s t hp(ValWord hp)M Hp0 Limit Run).
+left;unfold Yaa;change(memory t(hp+n2w 56)%w=Word(n2w 0))in Empty;rewrite Empty;reflexivity.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU.
Definition Yd3J:=match Ybdz with Seq _(DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
Lemma Yd3K:Ybdz=Seq panLang.Skip(DecCall(strlit "ak")One(strlit "htab_new")
[Const(n2w 52);Const(n2w 16)]Yd3J).
Proof. reflexivity. Qed.
Theorem Yd3L {F}(s t:state 64 F)aa hp:mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->Yd2j s aa ->Ya s(strlit "aa")aa ->follows_route[seq_second;binding_tail]Ybdz s Yd3J t ->Ya t(strlit "aa")aa/\Ya t(strlit "ak")hp/\exists an ao ac sk sn so,fresh_layout t hp sk sn so(n2w 0)52 56 16(n2w 1) /\Yd7 t hp/\
Ybce t sk sn so 16/\owned_below(Yd3G F aa(n2w 20)an ao ac)hp/\
holds(YbBn(Yd3G F aa(n2w 20)an ao ac)(Yd3G F hp(n2w 52)sn so 16))(memory t).
Proof.
intros M Hp Base Lim Al Table Aa Path;rewrite Yd3K in Path;destruct Path as(q&v& [= <-] &Skip&b&z& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Call;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;try discriminate Look.
injection Look as BP LS RT;subst.
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?u) |- _=>destruct(Yd3I entry u aa hp v M Hp Base Lim Al Table eq_refl eq_refl E)as(-> &an&ao&ac&sk&sn&so&Ready&Empty&Back&Below&Pair)end.
split;[apply Yat;[discriminate|exact Aa]|split;[apply YaS|exists an,ao,ac,sk,sn,so;exact(conj Ready(conj Empty(conj Back(conj Below Pair))))]].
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU QaCH QaaV Qaa6 QaCI QaCJ.
Definition Yd3M:=match Yd3J with Seq _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Yus:=match Yd3M with Seq(Call _ _[_;k;_])_=>k|_=>Const(n2w 0)end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";Yus;Const(n2w 1)].
Example storage_iteration_syntax:Yd3M=Seq storage_set Ybcr.
Proof. reflexivity. Qed.
Definition Yd3N {F}(s:state 64 F)tab cap keys nodes order pos next:=Y3v s tab keys nodes order 52 56 cap pos next/\Ybce s keys nodes order cap/\2<=cap/\0<w2n next<=cap+1/\w2n pos<=cap/\w2n next=2*w2n pos/\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,Yd3N s tab cap keys nodes order pos next.
Local Opaque Yus.
Theorem Yd3O {F}(s t:state 64 F)tab keys nodes order:mapped s ->Ya s(strlit "ak")tab ->fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) ->Yd7 s tab ->Ybce s keys nodes order 16 ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Ak(Lay&H)Empty Back E.
pose proof(Ybcg s t storage_set None keys nodes order 16(Ybck _)M Back E(or_introl eq_refl))as Bt.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yus;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Ak in Args;destruct(eval s Yus);[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look.
2:discriminate Look.
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbWi en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body)as(_&Ready).
pose proof(Yd2U en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body)as Parent.
split.
- exists 16,keys,nodes,order,(n2w 1),(n2w 2);split.
+split;[exact(proj1(YbcW mid tab keys nodes order 52 56 16 ltac:(lia)Ready))|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _:word 64=>n2w 416);split;[split|intros i ->;change(0<1<2);lia].
*split;[exact(YbbL mid tab keys nodes order 52 56 16 ltac:(lia)Ready)|split;[apply YbbN|apply YbbO]].
*exact(Yd2V mid tab keys nodes order 52 56 16 ltac:(lia)Ready Parent).
+split;[exact Bt|change(2<=16/\0<2<=17/\1<=16/\2=2*1/\exists half,16=2*half);repeat split;try lia;exists 8;reflexivity].
- intros cell Low;apply(YbcM en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body);left;exact Low.
Qed.
End QaaW.
Module QaaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 QaaE Qaa4 Qaa3 QaaF QlD QaaW.
Local Opaque Yus.
Lemma Yd3P {F}(s t:state 64 F)tab cap keys nodes order pos next key:mapped s ->Ya s(strlit "ak")tab ->Yd3N s tab cap keys nodes order pos next ->w2n next+1<=cap ->w2n pos<cap ->eval s Yus=Some(ValWord key) ->YzT tab order cap key 52 ->w2n key+52<=dimword 64 ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Fused&Back&Min&Nonzero&Count&Occupancy&Even)Room Pos K Sep Fit E.
destruct Fused as(Fresh&root&live&tag& [Route Link] &Before).
assert(Ready:YvL s tab keys nodes order 52 56 cap pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(Ybcg s t(storage_set)None keys nodes order cap(Ybck _)M Back E(or_introl eq_refl))as Bt.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yus;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(YbcG en mid tab keys nodes order pos 52 56 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Out.
pose proof(Yd2h en mid tab keys nodes order pos 52 56 cap root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Sep Fit Before M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Routed.
pose proof(Yd2K en mid tab keys nodes order pos 52 56 cap root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Linked.
pose proof(proj1(proj1 Fresh))as(_&_&Lim);change(w2n Yz)with 2952790016 in Lim.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd2N mid tab keys nodes order root 52 56 pos next cap live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists cap,keys,nodes,order,pos,next;split;[split;[exact F0|exists root,live,tag;auto]|exact(conj Bt(conj Min(conj Nonzero(conj Count(conj Occupancy Even)))))].
+destruct(Yd2L mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd2L mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+exists cap,keys,nodes,order,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
*split;[exact F1|];eexists _,_,_;split;[exact New|];intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*split;[exact Bt|repeat split;try exact Even;lia].
- intros cell Low;apply(YbcV en mid tab keys nodes order pos 52 56 cap next _ key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body).
left;exact Low.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Q6o Qy8 QYM QmC QiU QaS QlD Q6F QaaG QaaI QaaE QaaW.
Local Opaque Yus.
Lemma Yd3Q {F}(s t:state 64 F)tab cap keys nodes order pos next key heap:mapped s ->Ya s(strlit "ak")tab ->Yd3N s tab cap keys nodes order pos next ->(cap<w2n next+1 \/cap<=w2n pos) ->eval s Yus=Some(ValWord key) ->w2n key+59<=w2n tab ->sourceBase<=w2n tab ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->aligned 3 heap ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa Table Full K KeyLow Base Hp Floor Lim Ah E.
assert(Ready:YvL s tab keys nodes order 52 56 cap pos next).
{ destruct Table as((F0&r&l&g& [Route Link] &Before) &_);split;[exact F0|exists r,l,g;auto]. }
destruct Table as(Both&Back&Min&Bounds&Count&Occupancy& (half&Even)).
pose proof(Ybcg s t(storage_set)None keys nodes order cap(Ybck _)M Back E(or_introl eq_refl))as Bt.
destruct Back as(Ak&An&Ao&h&Hh&End&Limit);unfold Yo in Hp;rewrite Hp in Hh;injection Hh as<-.
assert(Init:YaJ 0(globals s))by(exists heap;split;[exact Hp|lia]).
pose proof(Y2v s t _ _ 0(Ybck _)M Init E(or_introl eq_refl))as Top.
assert(KB:sourceBase<=w2n keys)by(pose proof Ready as(((_&L&_) &_) &_);lia).
assert(Edge:w2n next=cap)by lia;assert(Pos:w2n pos<cap)by lia.
assert(Sep:YzT tab order cap key 52)by(right;lia).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yus;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- destruct(Yd2q en mid tab heap keys nodes order pos 52 56 7 cap next(panSem.Word(n2w 1))key ret Both ltac:(lia)Edge Pos Hp Lim KB Ak An Ao Ah End eq_refl Min ltac:(lia)M eq_refl eq_refl eq_refl(or_introl(or_intror(or_introl eq_refl)))Body)as[Hit|(ns&ord&Insert&Storage)].
+exists cap,keys,nodes,order,pos,next;unfold Yd3N;split;[exact Hit|];split;[exact Bt|repeat split;try lia;exists half;exact Even].
+exists(2*cap),heap,ns,ord,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;unfold Yd3N;split;[exact Insert|];split;[exact(Ybcf mid tab heap ns ord _ 52 56(2*cap) (proj1(proj1 Insert))Storage Top)|].
pose proof Ready as((((_&_&High) &_) &_) &_);change(w2n Yz)with 2952790016 in High.
assert(N1:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;try lia;exists cap;reflexivity.
- intros cell Low;apply(YbvQ en mid tab heap keys nodes order pos 52 56 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body).
exact Low.
Qed.
End QaaY.
Module QaaZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Definition Yd3R(p:prog 64):=match p with|Seq panLang.Skip(DecCall k _ f _ _)=>bool_decide(k=strlit "ak") &&bool_decide(f=strlit "htab_new")
|panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "ak") &&bool_decide(f=strlit "htab_set")
|_=>false end.
Example storage_writers_exclusion:forallb(YaG Yd3R writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_init_exclusion:forallb(YaG Yd3R Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd3S {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yd3R p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU Yd3R Yjn storage_init_exclusion Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:Ygg a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YUe YnL a 0)by(apply(Yb2I YnL a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YnL a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcw YnL a 0 C B Rel Yd3R storage_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU QaZ QaaV QaaW QaaX QaaY QaaZ Qg5.
Definition storage_table_state {F}(s:state 64 F)tab:=
(exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\Yd7 s tab/\Ybce s keys nodes order 16) \/storage_layout s tab.
Lemma Yd3T {F}(start s t:state 64 F)tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start storage_set s ->mapped s ->Ya s(strlit "ak")tab ->sourceBase<=w2n tab ->storage_table_state s tab ->eval s Yus=Some(ValWord key) ->w2n key+59<=w2n tab ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Map Base At M Ak Below[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Table)]Key Fit Run.
- exact(Yd3O s t tab keys nodes order M Ak Fresh Empty Back Run).
- destruct(N.le_gt_cases(w2n next+1)cap)as[Room|Full].
+destruct(N.lt_ge_cases(w2n pos)cap)as[Pos|Over].
*apply(Yd3P s t tab cap keys nodes order pos next key M Ak Table Room Pos Key);[right;lia|pose proof(w2n_lt tab);lia|exact Run].
*destruct Table as(_&_&Min&Front&Pos&Occ&Even);lia.
+destruct(Yd3S start s storage_set Map Base eq_refl At)as(hp&Hp&_&Lim&Al).
assert(Floor:w2n tab+88<=w2n hp).
{ destruct Table as(((((H&N&O) &_) &_) &_) & (_&_&_&h&Hh&End&_) &_);unfold Yo in Hp;rewrite Hp in Hh;injection Hh as<-;lia. }
exact(Yd3Q s t tab cap keys nodes order pos next key hp M Ak Table(or_introl Full)Key Fit Below Hp Floor Lim Al Run).
Qed.
Lemma Yd3U {F}(start s t:state 64 F)tab array count j:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd3M s ->mapped s ->Ya s(strlit "ak")tab ->sourceBase<=w2n tab ->storage_table_state s tab ->Ya s(strlit "al_keys")array ->Ya s YuX(n2w j) ->j<count ->w2n array+52*count+7<=w2n tab ->evaluate(Yd3M,s)=(None,t) ->Ya t(strlit "ak")tab/\Ya t YuX(n2w(j+1)) /\storage_layout t tab/\
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Map Base Site M Ak Low Table A I J Bound Run;rewrite storage_iteration_syntax in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_set,s))as[[r|]u]eqn:Call in Run;[discriminate|].
assert(Key:eval s Yus=Some(ValWord(Ygr array(n2w j)52)))by(exact(YuA s(strlit "al_keys")YuX array(n2w j)52 A I)).
assert(Fit:w2n(Ygr array(n2w j)52)+59<=w2n tab).
{ unfold Ygr;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(Yd3T start s u tab _ Map Base(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Ak Low Table Key Fit Call)as(Layout&Keep).
pose proof(YhL _ _ _ _ Call)as Loc.
assert(Iu:Ya u YuX(n2w j))by(unfold Ya;rewrite Loc;exact I).
rewrite evaluate_eqn in Run;cbn[Ybcr evaluate_body]in Run;rewrite(Ybe u YuX _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate].
rewrite word_add_n2w;split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Ak]|split;[apply YaS|split;assumption]].
Qed.
End Qaaa.
Module Qaab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU QaaV QaaW QaaX QaaY QaaZ Qg5 Qaaa.
Definition storage_guard:=Cmp Less(Var Local YuX)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard Yd3M.
Definition Yd3V:=match Yd3J with Seq _(Seq _ b)=>b|_=>panLang.Skip end.
End Qaab.
Module Qaac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU Qaab QaaV Qaaa QaaW QaEo QQw.
Definition Yd3W(hp:word 64) (old:YyE):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End Qaac.
Module QDQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QaaU QaaR QaP QCL Q42 Qk0 Qab Qzz QaZ Qby Qaac QdO Qaaa.
Definition Yd3X {F}(s:state 64 F) (aa ak hp:word 64):=exists ks ns ord cap pos next sn so sc,Yd2i s aa cap ks ns ord pos next/\w2n ord+(cap+1)*8<=w2n ak/\
Yl5 ak sn so sc/\w2n so+(sc+1)*8<=w2n hp/\holds(Yd3G F ak(n2w 52)sn so sc)(memory s).
End QDQ.
Module QiZ.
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
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC QaZZ QaA9 Qcx Qae QaZa QaZb QaZc QC3 Qag Qby QDQ.
Definition Yd3Y(name:funname):=existsb(fun f=>bool_decide(name=f))
[strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")Yd3Y)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")Yd3Y(Yi guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YVm {F}(s t:state 64 F)parent kind msg hp fp sp ret:mapped s ->Ybh s ->YaK s hp fp sp ->Ybz hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->w2n(Yaa(memory s)msg 120)+63<dimword 64 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Yo t hp/\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
exists child,ret=ValWord child/\scratchStart<=w2n child/\YdT child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:Y8 s)by(exists hp,fp,sp;auto).
pose proof(Yar _ _ opening_heap_table(Yi guestFn_frame_open,s) (proj1 Map)opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp&Fp&Sp);destruct Order as(_&Limit&InitialFloor&Ord&_).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child/\scratchStart<=w2n child/\YdT child).
{
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yh(strlit "frame_new")=Some([(strlit "msg",One)],(Yi guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yd0l entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:Y8 v)by exact(YbQp entry u _ Map Arenas New Logic.I).
destruct(YbQq v z child parent kind msg ret Cv Av Arena(YaXa _ _ _ _(Cont:Yqo entry)New))as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(Yd1S v z child parent kind msg ret Cv Arena(YaXa _ _ _ _(Cont:Yqo entry)New))as(ptr2&Cur2&Gap&Written);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
rewrite Cur in Cur2;injection Cur2 as<-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(Yd1N entry u msg fp sp(Yaa(memory s)msg 120)(Yaa(memory s)msg 40)(Yaa(memory s)msg 48) (ValWord child)Map Arenas Empty eq_refl Fp Sp Ord Sep Room(Ybp s msg 120)Fit(Ybp s msg 40)
(Ybp s msg 48)New a Below).
}
exact(conj Ht Post).
Qed.
End QiZ.
Module Qmi.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp Qe2 Qby QiZ Qcx.
Definition Yg1 {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart/\w2n te+200<=w2n msg/\
Yj s msg 8=panSem.Word te/\Yj s te 152=panSem.Word(n2w 0).
Theorem YWT input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg,Ya x(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yj t child 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfv en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y3I start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Ybpv in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Yfh v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L.
pose proof(YGE en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(YTD en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Fit(Ybp en msg 40)(Ybp en msg 48)Run)as(ch&_&Ret&_&_&Field&_).
injection Ret as<-.
destruct(YVm en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exact(conj Field Keep).
Qed.
Theorem Yd3Z input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->Yg1 x msg te ->Yj t child 112=panSem.Word msg/\Yg1 t msg te/\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named(Sized&OrderEnv&Link&Zero).
destruct(YWT input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field&Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Link|rewrite Yq by(pose proof(w2n_lt msg);unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem Yd3a input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->Yg1 x msg te ->Yj t child 112=panSem.Word msg/\Yg1 t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(Yd3Z input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field&Env&_);auto.
Qed.
End Qmi.
Module QNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QbB Qap QcH QCb Qdq QiT Qaf Qe2 QdL Qaa Qaj Qai QbE QaK Qfe QjL Qe9 Qac.
Import Parameters SourceSemantics.
Local Opaque Yh guestAst evaluate.
Import Qmi Qrn QuT QlW QaX Qdg QY.
Definition empty_root {F}(s:state 64 F)child:=exists msg te,Yj s child 112=panSem.Word msg/\Yg1 s msg te.
Lemma Yd3b {F}(s b:state 64 F)msg:caller_path(Yn9(strlit "frame_open"))root_open b Ycj s ->Ya s(strlit "msg")msg ->Ya b(strlit "msg")msg/\memory b=memory s.
Proof.
intros Path Msg;pose proof(Y41 _ _ _ _ _ Path)as Steps.
change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]
(Seq YbQP YbQN)s root_open b)in Steps.
destruct Steps as(x&u& [= <-] &Guard&x1&v& [= <-] &Skip&x2&w& [= <-] &Parent&x3&z& [= <-] &Cont&_& <-).
inversion Guard;subst;match goal with E:evaluate(YbQP,_)=(None,_) |- _=>apply YbQT in E;subst end.
unfold YbQN in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbQM in Parent;inversion Parent;subst;unfold YbQL in Cont;inversion Cont;subst.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End QNF.
Module QJ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QaM QpN QAH Qp3 QpV QqW QiH Qbw QvS Qai QbE Quk Qaa Qab Qbz Qae QaNW QaNX Qxx QbG Qav Qaj.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Theorem Y8T input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhl last ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->exists te,sourceBase<=w2n te/\w2n te+200<=w2n msg/\w2n msg+176<=scratchStart/\
Yj last msg 8=panSem.Word te/\Yj last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YcR3 start last C Site)as(sys&mid&ex&ef&ptr&ev&mark&after&Root&Route&_&_&_&Target&_).
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YP _ _ C _ _ Root)Route);exact Target. }
destruct(YeG _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdJ _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YL3 start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
destruct(YcRq input ctxt s0 k en ptr D At T)as(te&Te&Low&Top&Al&Zero&Next&Gap).
rewrite(proj1 YbSX),(proj2 YbSX)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YQ _ _ _ _ B Map)as Mu;destruct(Ybvq st _ _(proj1 Map)B)as(base&Old&Ret&Keep);change(Yo en base)in Old;unfold Yo in Old,Next;rewrite Next in Old;injection Old as<-;destruct(YbSB st _ _(proj1 Map)Arena B)as(m&Eqm&Region);rewrite Ret in Eqm;injection Eqm as<-;subst end.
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
assert(Fact:YcS2 te slot(panSem.Word(n2w 0))false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(YcSD te slot(panSem.Word(n2w 0))entry last m Fact Rest)as(_&Ml&_&_&Field&_&Clean).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exists te;auto 6.
Qed.
End QJ6.
Module QyM.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd Q9h QqG Qjx QaF QRm QdS QaBN.
Definition Yd3c(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition Yd3d:=Cmp NotEqual(Ykh(strlit "te")152)(Const(n2w 0)).
Definition Yd3e:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If Yd3d Yd3e Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(YaG Yd3c Y5Z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd3f {F}(s:state 64 F)te w:Ya s(strlit "te")te ->Yj s te 152=panSem.Word(n2w 0) ->eval s Yd3d=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold Yd3d in Test;cbn[eval]in Test.
destruct(eval s(Ykh(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(YKZ s _ _ val R)as(p&P&Read);unfold Ya in P,Te;rewrite Te in P;injection P as<-.
rewrite V in Read;injection Read as<-;now injection Test.
Qed.
Lemma Yd3g {F}(s t:state 64 F)te site:code s=Yh ->Ya s(strlit "te")te ->Yj s te 152=panSem.Word(n2w 0) ->reached depth_authorizations s site t ->Yd3c site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ Yd3d=Some(ValWord ?w) |- _=>rewrite(Yd3f _ te w Te V H)in Tail end.
exact(YaU _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition Yd3h:=match YboV with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:YboV=Dec(strlit "te")One(Ykh(strlit "msg")8)
(Seq depth_authorizations Yd3h).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site Yd3c Y5Z Yd3h=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd3i {F}(en t:state 64 F)ev msg te site:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->reached YaY en site t ->Yd3c site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[reflexivity|];inversion Edge;subst.
- exact(YaU _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[reflexivity|];unfold YboW in E;inversion E;subst.
match goal with H:eval en _=Some _|- _=>rewrite(YeI en ev 112 msg Ev De Msg)in H;injection H as<- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(Bind:Ya ms(strlit "msg")msg)by(unfold ms,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(Ykh(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold Ykh in H;cbn[eval]in H;rewrite(Ybe ms _ _(n2w 8)Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(Yj en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _|- _=>pose proof(Read _ H)as ->end.
destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[reflexivity|];inversion Step';subst.
+refine(Yd3g(set_var(strlit "te")(ValWord te)ms)t te site C _ Zero Rest);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YaU _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
Qed.
End QyM.
Module QXd.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Theorem Yd3j input ctxt s0 k before out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YcSy start lower ->reached QG.entry_call start Yfb before ->Ya before(strlit "out")out ->lower<=clock before ->YcSP before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Yd0Y start before out C Parent Out)as(call&en&ret&msg&Site&Msg&Enter&In&Run&Frame&Mem&T&Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(YIt start call msg(lower+1)M B Site U P ltac:(lia)Msg)as(ptr&Low&Region&Value).
assert(R:YpF en msg/\ Yj en msg 24=panSem.Word ptr).
{ change(YpF(Yl en)msg/\Yj(Yl en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R&V).
assert(Packet:YcSP ret out).
{ refine(Yd0a en ret msg ptr out(YP _ _ C _ _ Enter)In R V Low Run _).
intros x mid frame At Call Cut;pose proof(Yn _ _ _ _ _ _ Enter At)as Root.
destruct(YcSV start x mid Ycj frame lower M B U P(or_introl eq_refl)Root Call ltac:(lia))as(Floor&Fit&_).
destruct(YcSz input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp&fp&X&Y&Bound&Al&Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp&fp&H&Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End QXd.
Module Q5z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe2 Qi7 Qrn QdL Qac QY QaP QN QT QJ Qaf Qfw Qou QaZT QaJT Qah Qdj Qg2 QaJr Qa2 QU Qam.
Open Scope N_scope.
Definition Yd3k:=Yi guestFn_state_restore.
Local Opaque evaluate Yh Yd3k.
End Q5z.
Module QrL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT QiV Qdg Qhm Qe8.
Local Opaque YdG evaluate guestAst Yh.
Import QuT.
Lemma YK8 {F}(s t:state 64 F)q hp fp sp:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->follows_route YoK Yho s q t ->let next:=Yab hp(n2w 96)in YaK t next fp sp/\Ybz next fp sp/\w2n hp+96<=w2n next/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite YbS7 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS6 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS5 in Clear;inversion Clear;subst.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS3,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YPC st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS4 in Decl;inversion Decl;subst;split;[unfold YaK;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End QrL.
Module QTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QaM QpN QAH Qp3 QpV QqW QiH Qbw QvS Qai QbE Quk Qaa Qab Qbz Qae QaNW QaNX Qxx QbG Qav Qaj.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaNY QaNZ Qf2 QaNa Q4Q QdH.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context(slot:N)(slot_range:56<=slot<=80).
Definition Yd3l(early:bool)(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YpF s msg/\
Yj s msg slot=Yj entry msg slot/\(early=true ->locals s=locals entry/\globals s=globals entry).
Definition Yd3m early ds p:=forall s last,Yd3l early s ->follows_route ds p s Yhl last ->Yj last msg slot=Yj entry msg slot.
Lemma value_store early off e ds b:
(early=true/\ off+8<=slot/\List.In e YcSF \/slot<off<176) ->Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->Yd3m early ds b ->Yd3m early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map&M&Region&Old&Eq) (q&u& [= <-] &Edge&Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ W)as(L&G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YQ;eassumption|split;[unfold Ya;now rewrite L|split;[eapply Y0i;eassumption|split]]].
- destruct Region as(hp&fp&sp&Ptr&Ord&End);pose proof(w2n_lt hp)as Top;rewrite<-Old;unfold Yj.
destruct Bound as[(-> &Small&Member)|Large].
+destruct(Eq eq_refl)as(Le&Ge).
destruct(YLG _ _ s u None _ 8(Ybe s _ msg(n2w off)M)ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_&Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+apply(Yr6 s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybe _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma Yd3n early key args b ds:key<>strlit "m" ->b<>Yi guestFn_htab_new ->Yd3m false ds b ->Yd3m early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map&M& (hp&fp&sp&Ptr&Ord&End) &Old&Eq) (q&u& [= <-] &Edge&Tail).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(proj1(YbDF _ _ _ _ _ _ _(msg+n2w slot)%w L Map B))as Frame;pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma Yd3o early ds b:Skip<>b ->Yd3m early ds b ->Yd3m early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end;eapply More;eassumption.
Qed.
Theorem Yd3p:scalar_inputs entry ->Yd3m true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[YcSF List.In];tauto]]]|discriminate|exact Width|]|apply Yd3n;[discriminate|discriminate|]|apply Yd3o;[discriminate|]].
intros s last(_&_&_&Old&_) (_& <-);exact Old.
Qed.
End Flag.
Theorem Yd3q {F}(entry last:state 64 F)slot(slot_range:56<=slot<=80)msg te target data len be sender c n:mapped entry ->Ya entry(strlit "m")msg ->YpF entry msg ->Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->follows_route system_field_steps system_fields entry Yhl last ->Yj last msg slot=Yj entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(Yd3p entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in*;cbn[YcSF List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;injection V as<-;reflexivity.
Qed.
Lemma Yd3r {F}(s t:state 64 F)ret j:j<22 ->code s=Yh ->Y8 s ->evaluate(Yi guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\YpF t m/\Yj t m(8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(YbSB s t ret C Arena Run)as(m& -> &R).
destruct(Ybvq s t _ C Run)as(p&Hp&V&_);injection V as<-.
destruct Arena as(hp&fp&sp& (H&_) &Ord);unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h&f&a&_&_&Bound);pose proof(w2n_lt h);lia).
destruct(YcSE s t hp _ C H ltac:(unfold Ybz in Ord;tauto)Fit Run)as(_&Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem Yd3s input ctxt s0 k last msg lower j:7<=j<=10 ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhl last ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Yj last msg(8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeG _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Steps))as Order.
pose proof(YL3 start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YcRs _ _ C At)as(ptr&d&n&c&len&T&Data&Len&Code).
destruct(YcRq input ctxt s0 k en ptr D At T)as(te&Te&_).
rewrite(proj1 YbSX),(proj2 YbSX)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start QpN.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,YhR s0 key ->YhR u key).
{ intros key H;apply(YqU _ _ _ _ _ Ru);exact H. }
assert(Be:YhR u(strlit "be"))by(apply Glob;eapply(Y1A _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:YhR u(strlit "vm_system_address"))by(apply Glob;eapply(Y1A _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be&Be);destruct Send as(sender&Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YQ _ _ _ _ B Map)as Mu;destruct(Yd3r st _ _ j ltac:(lia) (proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Ymc _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
rewrite(Yd3q entry last(8*j)ltac:(lia)m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QTo.
Module QTu.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QaNU Qdm.
Definition Yd3t {F}(s:state 64 F)msg:=
(exists ptr,sourceBase<=w2n ptr/\Yj s msg 24=panSem.Word ptr/\Yj s msg 32=panSem.Word ptr) /\
forall j,7<=j<=10 ->Yj s msg(8*j)=panSem.Word(n2w 0).
End QTu.
Module QFj.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd Q9h QqG Qjx QaF QRm QdS QaBN QyM.
Lemma Yd3u {F}(en s t:state 64 F)ev msg te:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->reached YaY en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s Yd3d)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run Yd3d Yd3e Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached YaY en Yd3e s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached YaY en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(Yd3i en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.
Import Qac.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition Yd3v p:=forall s t,reached YaY en p s ->evaluate(p,s)=(None,t) ->Yl t=Yl s.
Fixpoint frame_path(p:prog 64):Prop:=if excludes_site YboZ Y5Z p then True else match p with|Dec _ _ _ b=>frame_path b|Seq a b=>frame_path a/\frame_path b/\
(excludes_site YboZ Y5Z b=false ->Yd3v a)
|Call(Some(None,None))f _=>Y5Z f=true|_=>False end.
Local Opaque Yh evaluate.
Lemma Yd3w p:frame_path p ->forall s site t,code s=Yh ->reached YaY en p s ->reached p s site t ->YboZ site=true ->Yl t=Yl s.
Proof.
induction p;intros Check st site fin C At R Mark;cbn[frame_path]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];try contradiction;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(x&u&E&Tail)];try reflexivity;pose proof(Yfi _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L&Right&Fr);inversion E;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with|- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Lemma Yd3x:Yd3v Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. Qed.
Lemma Yd3y:Yd3v depth_authorizations ->frame_path YaY.
Proof.
intro Auth;change(True/\ (True/\ (True/\ ((Y5Z(strlit "prepare_dispatch")=true) /\ True/\ (true=false ->Yd3v(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->Yd3v Skip)) /\ (false=false ->Yd3v depth_authorizations)) /\ (false=false ->Yd3v Skip)).
repeat split;intros;try discriminate;try exact Auth;apply Yd3x.
Qed.
End Paths.
Theorem Yd3z {F}(en st:state 64 F)ev msg te site args:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->reached YaY en site st ->YN site(strlit "prepare_dispatch")args ->Yl st=Yl en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:YboZ site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Auth:Yd3v en depth_authorizations).
{ intros s t P E;rewrite(Yd3u en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(Yd3w en YaY(Yd3y en Auth)en site st C(reached_root _ _)At Mark).
Qed.
Import Qcl QaT QaEz.
Definition Yd40(p:prog 64):=match p with|Dec k One _(Seq(If _(DecCall _ _ f _ _)_)_)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account")
|_=>false end.
Definition Yd41(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:YzL Yd40 YlH Yd41.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:Yd40 YaI=true.
Proof. reflexivity. Qed.
Theorem Yd42 {F}(en st:state 64 F)ev msg te:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->reached YaY en YaI st ->Yl st=Yl en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D&Parents).
destruct(Yf2 _ _ _ D Parents YaY en st YaI C eq_refl eq_refl At dispatch_body_marked)as(site&s&R&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold Yd41 in Name;apply bool_decide_spec in Name;subst f.
exact(Yd3z en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End QFj.
Module Qaad.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Definition Yd43:exp 64:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).
Lemma Yd44 {F}(s:state 64 F)msg w:Ya s(strlit "msg")msg ->Yd3t s msg ->eval s YLm=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg((ptr&Low&Cell&Recipient) &_)G.
change(eval s(Cmp Equal YZT(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZT)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIK s _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as<-;rewrite Cell in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma Yd45 {F}(s:state 64 F)msg v:Ya s(strlit "msg")msg ->Yd3t s msg ->eval s Yd43=Some v ->v=zero256.
Proof.
intros Msg(_&Values)Read;unfold Yd43 in Read;cbn[eval]in Read;rewrite(Ybe _ _ _ _ Msg)in Read.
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
Theorem Yd46 {F}(s t:state 64 F)msg pc ls sh vs ret:code s=Yh ->Ya s(strlit "msg")msg ->Yd3t s msg ->extra.OPT_MMAP(eval s)[Yd43]=Some vs ->lookup_code Yh(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s Yd43)as[x|]eqn:E;try discriminate A.
rewrite(Yd45 s msg x M V E)in A;injection A as<-;exact(YaJh pc ls sh(dec_clock s)t ret C L Run).
Qed.
End Qaad.
Module QMr.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY.
Definition YGA:=match YbR8 with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq _ r)))=>r|_=>Skip end.
Definition Yd47:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition create_arm:=match YbR8 with Seq(If _ a _)_=>a|_=>Skip end.
Definition Yd48:=match YbR8 with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq(If _ a _)_)))=>a|_=>Skip end.
Definition Yd49:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:YbR8=Seq(If YLm create_arm Skip)
(Dec(strlit "recipient")One Yd47(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd43]
(Seq(If Yd49 Yd48 Skip)YGA))).
Proof. reflexivity. Qed.
Local Opaque YGA Yd48 create_arm YLm YbR8.
Local Lemma Yd4A {F}(s u:state 64 F)g arm rest q f args:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->YN q f args ->reached(Seq(If g arm Skip)rest)s q u ->reached rest s q u/\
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
End QMr.
Module QKN.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac.
Definition Yd4B:=local_tail YGA.
Definition Yfl:=match Yd4B with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition Yd4C i:=RField i(Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:Yd4B=Dec(strlit "code")One(Yd4C 0)(Dec(strlit "code_n")One(Yd4C 1)
(DecCall(strlit "da")One(strlit "get_delegated_code_address")[Yd4C 0;Yd4C 1]Yfl)).
Proof. reflexivity. Qed.
Lemma Yd4D {F} name sh e p root(start s t:state 64 F)ret:reached root start(Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->exists v last,reached root start p(set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Site Run;destruct(YDD _ _ _ _ _ _ _ _ _ Site Run)as(v&last&Read&_&At&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final);rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma Yd4E {F} : @Qac.Ya8d F _(fun x=>x)(Yi guestFn_get_delegated_code_address).
Proof.
apply(YCt(fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yh(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@YaIG F(strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (Yi guestFn_is_valid_delegation)One Fn _).
exact(@Qac.YCt F _(fun x=>x)(fun _=>false)YaIH(Yi guestFn_is_valid_delegation)eq_refl).
Qed.
Theorem YJQ {F} root(start s t:state 64 F)msg ret:code s=Yh ->reached root start Yd4B s ->Ya s(strlit "msg")msg ->evaluate(Yd4B,s)=(Some(panSem.Return ret),t) ->exists u z,reached root start Yfl u/\Ya u(strlit "msg")msg/\Yl u=Yl s/\evaluate(Yfl,u)=(Some(panSem.Return ret),z) /\Yl t=Yl z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd4D _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd4D _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(YKa _ _ _ _ _ _ _ _ _ _ A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yh(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd4E callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End QKN.
Module QA1.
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
Import QQ Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QT QN QGA Qbc QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda Qam QaB QaY QaX Qsb QaD QaP QZ Qad QaL.
Definition Yd4F(off:N):exp 64:=if off=?0 then Var Local(strlit "r")else increment(strlit "r")(n2w off).
Definition Yd4G(fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e)q=>Seq(Store(Yd4F off)e)q)tail fields.
Definition Yd4H:list(N*exp 64):=[
(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition Yd4I(slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma Yd4J {F}(s:state 64 F)slot off:Ya s(strlit "r")slot ->eval s(Yd4F off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold Yd4F;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(Ybe _ _ _ _ W)]. Qed.
Lemma Yd4K {F} root(start s t:state 64 F)fields tail slot ret:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->
(forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->reached root start(Yd4G fields tail)s ->evaluate(Yd4G fields tail,s)=(Some(panSem.Return ret),t) ->exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\YvQ(Yd4I slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[Yd4G fold_right]in Run,At.
destruct(YaD(Store(Yd4F off)e)_ s t ret eq_refl Run)as(u&Write&Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w&Scalar).
pose proof(Yd4J s slot off R)as Addr.
pose proof(Yblq _ _ _ _ _ _ Addr Scalar Write)as(_&_&Away).
assert(Same:locals u=locals s/\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as<-;auto|discriminate Write]. }
destruct Same as(L&G);destruct(evaluate_invariants _ _ _ _ Write)as(D&_&B&_).
destruct(IH u(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R)
(fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H))
(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))Tail)as(z&Next&Ev&Lz&Gz&Dz&Bz&Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold Yd4I;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.
End QA1.
Module QtH.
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
Import QQ Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QT QN QGA Qbc QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda Qam QaB QaY QaX Qsb QaD QaP QZ Qad QaL QlJ QA1.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)])Skip.
Definition YFK:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition Yg2(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition Yd4L:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma Yd4M {F}(s t:state 64 F)cap:code s=Yh ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->t=s/\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Ya8A s t _ None C E).
Qed.
Lemma Yx5(log n:word 64):w2n n<YbH ->w2n log+YJ<=dimword 64 ->w2n(Yg2 log n)=w2n log+w2n n*32/\ w2n(Yg2 log n)+32<=w2n log+YJ.
Proof.
intros N Fit;unfold Yg2,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32||idtac;change(YbH)with 524288 in*;change(YJ)with 16777216 in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma Yd4N {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s Yd4L=Some(ValWord(Yg2 log n)).
Proof. intros G N;cbn[Yd4L eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(Yg2 log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yd4O {F}(s:state 64 F)t kc x y:FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)Yd4H ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L[E|[E|[E|[E|[]]]]];injection E as<- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End QtH.
Module Qaae.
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
Import QT QU Qbc QaP QaD QA1 QtH QaN QJ Qac QN QaY.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One Yd4L(Yd4G Yd4H YFK)).
Theorem Yd4P {F} root(start s t:state 64 F)log n table copy x y ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbH ->w2n log+YJ<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start YFK z/\evaluate(YFK,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\
locals z=locals s|+(strlit "r",ValWord(Yg2 log n)) /\
YvQ(fun a=>w2n log<=w2n a<w2n log+YJ)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd4N s log n J N)as Addr.
destruct(YDD _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Shape&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(Yg2 log n))s)in*.
destruct(Yx5 log n Room Fit)as(Pos&End).
assert(Sizes:forall off e,List.In(off,e)Yd4H ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Yd4H ->exists v,eval u e=Some(Val v)).
{ eapply(Yd4O en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(Yd4K root start en last Yd4H YFK(Yg2 log n)ret Sizes ltac:(lia)ltac:(apply YaS)Types In Ev)as(z&Next&Final&L&G&D&B&W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold Yd4I;intro Inside;apply Away;lia.
Qed.
End Qaae.
Module QgU.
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
Import QU Qbc QaD QaZX Qaae QtH QA1 QaN QQ QJ Qac QN QaY Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yd4Q:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition Y7K:=Dec(strlit "klen")One Yd4Q(Yd0V(Dec(strlit "r")One Yd4L(Yd4G Yd4H YFK))).
Definition Yxo {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Definition YQ4 {F}(s t:state 64 F)(hp next log:word 64):=forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Lemma Yd4R {F} root(start s t:state 64 F)hp log n tab x y ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbH ->w2n log+YJ<=dimword 64 ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y7K s ->evaluate(Y7K,s)=(Some(panSem.Return ret),t) ->exists z fin next,reached root start YFK z/\evaluate(YFK,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\
YQ4 s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YDD _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0X _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd4P root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
exists z,fin,(Yab hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QgU.
Module Qaaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU.
Lemma Yd4S {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->Y2z s t ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp(w_log w) ->withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old&a&d&e&P&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Gr).
unfold Yo in Hp,P;rewrite Hp in P;injection P as<-.
assert(H:Yczs s t w bo).
{ intros b n cell Header[Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)YJ(or_intror(conj eq_refl eq_refl)));lia. }
refine(Yczv s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(YczK s t hp next(YXl w bo arr)(Yczu w a d e)Gr(proj1 Span)D B).
intros x Old Away;apply(W x Old);apply(Away(w_log w)YJ);unfold YXl,Yczo,journal_output_regions;auto 8.
Qed.
End Qaaf.
Module Qaag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3.
Lemma Yd4T {F}(s:state 64 F)bo arr idx w hp:withdrawal_tables s bo arr idx w ->Yo s hp ->forall b n,YXl w bo arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(old&a&d&e&P&_&_&_&_&_&_&_&Low&Key&Past&Gap&Fit&Floor&BGap&Bt&Lr&Lw&Ls&End&_)H.
unfold Yo in H,P;rewrite H in P;injection P as<-;change(w2n YG)with 2701132496 in Floor.
intros b n[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in*;change sourceBase with 2701131776 in*;change YJ with 16777216 in*;lia.
Qed.
Lemma Yd4U w bo arr(key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->forall cell,Ycz key 20 cell ->exists b n,YXl w bo arr b n/\YB b n cell.
Proof.
intros Lo Hi cell(j&J& ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold YXl,Yczo;auto 8|].
unfold YB;rewrite(YnA key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in*;lia.
Qed.
Theorem Yd4V {F}(s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&_&_&_&_&_&_&_&_&Group).
pose proof(Yd4T s bo arr idx w hp State Hp)as Bounds;pose proof(Yd4U w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=Ymt dest a \/target=Ymt dest d \/target=Ymt dest e ->
(forall q,List.In q others ->Yx target<>Yx q) ->
(forall q,List.In q(target::others) ->List.In q(Yczu w a d e)) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdQ t stop(YXl w bo arr)(YdD target new::others) /\Yczs s t w bo).
{ intros target others Which Diff Included.
assert(Group':YdQ s hp(YXl w bo arr)(target::others))by(exact(YczJ _ _ _ _ _ Included Group)).
assert(Addr:Yx target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yau target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(YcTm s t hp(YXl w bo arr)target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b&n&O&C);exists b,n;split;[left;exact O|exact C])ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)as(stop&new&H&A&R&Gr&Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(Yczt _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->YdQ t stop(YXl w bo arr)(Yczu w a' d' e') ->Yczs s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(Yczv s t bo arr idx w hp stop State Hp P A Sz(Yczr s t ret(proj1 M)Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[Ymt Yx]in Eq;lia.
Ltac members:=intros q;cbn[Yczu List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(Ymt(w_bt w)a)[Ymt(w_rd w)d;Ymt(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
exact(Final stop new d e H A Span' G W).
- destruct(Work(Ymt(w_rd w)d)[Ymt(w_bt w)a;Ymt(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
refine(Final stop a new e H A Span' _ W);eapply YczJ;[|exact G];members.
- destruct(Work(Ymt(w_wr w)e)[Ymt(w_bt w)a;Ymt(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
refine(Final stop a d new H A Span' _ W);eapply YczJ;[|exact G];members.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QMh QaO0 QaO3 Qad Qae QaC Qa0 QaZ9 QaS4 QaB Qru Q4Z QU Qam QaZA QaH QaZD QaYc QaYf QaNT QaYP Qk2 Q3e QaYG QG QJ Qaf Qay Qda Qab QaZG Qf0 Qon QaNl QaZL QZ QY Qd7 QNh.
Definition Yd4W {F}(root s:state 64 F)(floor hp:word 64):=globals s=globals root|+(strlit "heap_ptr",ValWord hp) /\
forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition Yd4X {F}(root s:state 64 F)floor:=exists base used cap hp,Ya s(strlit "dep")base/\Ya s(strlit "dep_n")used/\Ya s(strlit "dep_cap")cap/\
deposit_buffer_bounds floor base used cap hp/\Yd4W root s floor hp.
Lemma Yd4Y {F}(s t:state 64 F)bo arr idx floor hp:Yo s floor ->YIY s bo arr idx ->Yd4W s t floor hp ->w2n floor<=w2n hp<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->YIY t bo arr idx.
Proof.
intros Q(old&buf&bs&tab&H&Sk&Low&Gap& (Bo&Bound& (cap&Pc&Fits&Hi) &Cells) &Rows) (G&W)Size D B.
unfold Yo in Q,H;rewrite Q in H,Pc;injection H as<-;injection Pc as<-.
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz&Dom&V);split;[exact Sz|split;[rewrite D;exact Dom|unfold Yj;rewrite W;[exact V|rewrite Yq by(pose proof(w2n_lt floor);lia);lia]]].
- apply(Ycvu t floor hp bs tab _);[|lia].
apply(YcTX s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma Yd4Z {F}(root s t:state 64 F)floor hp next:Yd4W root s floor hp ->globals t=globals s|+(strlit "heap_ptr",ValWord next) ->memory t=memory s ->Yd4W root t floor next.
Proof.
intros(G&W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma Yd4a {F}(root s t:state 64 F)floor hp low len:Yd4W root s floor hp ->globals t=globals s ->w2n floor<=low ->YdH s t low len ->Yd4W root t floor hp.
Proof. intros(G&W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qaah.
Module Qaai.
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
Import QT QU QZ QdH QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yd4b:=match Yi guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YV6:=match Yd4b with Seq _ q=>q|_=>Skip end.
Definition YY1:=match Yd4b with Seq p _=>p|_=>Skip end.
Definition Yd4c:=match YV6 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YwT:=match Yd4c with Seq _ q=>q|_=>Skip end.
Lemma YSR {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_&&_)%bool eqn:Check;[apply andb_true_iff in Check as(X&_);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma Yd4d {F}(s t:state 64 F)hp v:Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(YLG _(Var Local(strlit "nb"))s t None dst 32 E ltac:(lia)Width Run)as(G&W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Qaai.
Module Qaaj.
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
Import Qbe QaB QT Qaai QU QaD QgU QtH QQ QbB QJ Qac Qfc QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yd4e:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard Y7K).
Example journal_set_shape:Yi guestFn_jset=Yd4e.
Proof. reflexivity. Qed.
Lemma Yd4f {F} root(start s t:state 64 F)hp log tab ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")tab ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists z fin next n,reached root start YFK z/\evaluate(YFK,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbH/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s/\be z=be s/\YQ4 s z hp next log/\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YHR v(YSR _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7K b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4M b u(n2w YbH)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbH)in Room.
assert(V:reached root start Y7K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd4R root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&h&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaaj.
Module Qi5.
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
Import QQ Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QT QN QGA Qbc QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qam QaB QaY QaX Qsb QaD QaP QZ Qad QaL QlJ QA1 QtH QaC Qfc QgA Qpm Qaah Qae Qi6 QdI Qbb Qaae.
Import QgU Qaai QbB Qaaj Qda.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition Yd4g:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem YDE {F} root(start s t:state 64 F)hp log tab key val ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached root start(Yi guestFn_htab_set)en/\
evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbH/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\YQ4 s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(Yd4f root start s t hp log tab ret M H Fit Bound J Cap T At Run)as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaD journal_increment(Seq Yd4g(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd4g u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yd4g _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yh).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yi guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
Theorem YYF {F} root(start s t:state 64 F)hp log tab key val ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached root start(Yi guestFn_htab_set)en/\
evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbH/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\Yxo s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(YDE root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)as(en&fin&rv&next&n&Visit&Tail&Frame&Clock&T' &K' &V' &Align&Span&Count&Names&Domain&Byte&Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End Qi5.
Module Qaak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab.
Theorem Yd4h {F}(s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYF(Yi guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y2z s en).
{ intros k Mem;rewrite G;cbn[YwN List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4S s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yd4V en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(Yl t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End Qaak.
Module Qaal.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ QeH QaD QaZM QdQ QaQ QbQ QaW QaP QaZO QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qcq QbA QaZN QWn.
Lemma Yd4i {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->Y29 s.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Slot& (Root&Count) &_).
exists(w_ts w),(w_storage w);auto.
Qed.
End Qaal.
Module Qaam.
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
Import QQ Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QT QN QGA Qbc QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda Qam QaB QaY QaX.
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.
Definition Yd4j(P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
End ReturnPost.
End Qaam.
Module QAD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaal Qaam Qay Qak QY.
Lemma Yd4k {F} bo arr idx w:@Yd4j F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp&a&d&e&H&Al&Hi&Rest).
apply(Yd4S s t bo arr idx w hp hp St H);[unfold Yo;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition Yd4l name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma YB7 {F}(s:state 64 F)name base off tab:FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yan s base off tab ->eval s(Yd4l name off)=Some(ValWord tab).
Proof.
intros G(D&V);cbn[Yd4l eval extra.OPT_MMAP];rewrite G.
change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yj in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition YEg f:=match f with BlockRead=>Yd4l "bs" 72|TransactionRead=>Yd4l "ts" 8|TransactionWrite=>Yd4l "ts" 16 end.
Definition YJh w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition Yd4m f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>Yi guestFn_jset|_=>Yi guestFn_htab_set end.
Definition YEf f key v:=Call(Some(None,None))(Yd4m f)[YEg f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP Yh(Yd4m f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma Yd4n {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YEg f)=Some(ValWord(YJh w f)))by(destruct f;first[eapply YB7;[exact Bs|exact Bslot]|eapply YB7;[exact Ts|exact Rd]|eapply YB7;[exact Ts|exact Wr]]).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YEg f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4k bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YJh w f=w_bt w \/YJh w f=w_rd w \/YJh w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;first[exact(Yd4V en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|exact(Yd4h en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QAD.
Module QRF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaal Qaam Qay Qak QY.
Import alist.
Import QAD Qbm QaZ QgG.
Definition Yzu f args:=Call(Some(None,None))f args:prog 64.
Lemma Yd4o {F}(s t:state 64 F)f e name body arg:code s=Yh ->FLOOKUP Yh f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->evaluate(Yzu f[e],s)=(None,t) ->exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en name arg/\
Yl en=Yl s/\Yl t=Yl fin.
Proof.
intros C Fn V Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&A&L&E&_& ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma Yd4p {F}(s t:state 64 F)f e1 e2 body addr val:code s=Yh ->FLOOKUP Yh f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yzu f[e1;e2],s)=(None,t) ->exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en(strlit "addr")addr/\Ya en(strlit "a")val/\
Yl en=Yl s/\Yl t=Yl fin.
Proof.
intros C Fn V1 V2 Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&A&L&E&_& ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma YAH {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(Yl t)bo arr idx w);rewrite E;exact S. Qed.
Lemma Yd4q {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yi guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaD(YEf TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(YAH u t _ _ _ _(YjL _ _ _ _ End));exact(Yd4n s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma Yd4r {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yzu(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd4p s t(strlit "set_account")e1 e2(Yi guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(YAH fin t _ _ _ _ Exit(Yd4q en fin bo arr idx w addr val rv Me(YAH s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End QRF.
Module QDk.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC.
Import QoX Qbm Qeb QaB Qof QYq QuP.
Local Abbreviation optional_tail:=(YmT(Yi guestFn_get_account_optional)).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account_optional).
Import QnK Qam.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qcy QxH QgG.
Local Abbreviation opttail:=(YmT(Yi guestFn_get_account_optional)).
Theorem Yd4s {F} root(start s t:state 64 F)addr val:reached root start opttail s ->code s=Yh ->Ya s(strlit "addr")addr ->evaluate(opttail,s)=(Some(panSem.Return val),t) ->Yl t=Yl s \/exists mark done_ fin rv,Yl mark=Yl s/\Ya mark(strlit "addr")addr/\evaluate(YdZ 8 "addr",mark)=(None,done_) /\
reached root start block_lookup_tail done_/\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin.
Proof.
intros At C Key Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&v&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yx2 st mid v C Get)as Frame end.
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
assert(Fn:FLOOKUP Yh(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yh)by(change(code mid=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(YcUe root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn)K Tail)as(m&f&v' &Pre&A' &Entry&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaD(YdZ 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QDk.
Module Qkn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k YqG)(functions guestAst)&&keeps_key k YqG after_block_read)YwN=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yh.
Theorem Yd4t input ctxt s0 k en last bo arr idx w nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&Sto&Root&Sep&Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygg en).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yczv en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yar _ _ OK(_,en)C Check _ _ Run).
- exact Dom.
- intros b n x Header[Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(Yxd en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Yde en hp row b n(proj1(proj1 Gr row In))Seg)as(L&R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yx Ymt]in L;lia.
Qed.
End Qkn.
Module QgN.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Lemma Yd4u {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya1 en bs pl rows n bo arr tx log builder ->Yo en hp ->Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->Ya1 last bs pl rows n bo arr tx log builder.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(Yxd en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Yde en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YV(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YV in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia.
Qed.
End QgN.
Module QAI.
Import QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3.
Lemma tx_row_compatible r:List.In r tx_rows ->YOe r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YOe,YkF;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0.
Lemma YHE {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:YaT s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaT t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yxd s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
pose proof(proj2(Yde s hp r b len(proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.
Lemma Yd4v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:YcW s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YcW t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YHE s t bs tx msg fence first _ hp stop). Qed.
End QAI.
Module Qbo.
Import QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3.
Lemma tx_row_compatible r:List.In r tx_rows ->YOe r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YOe,YkF;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA QgN QAI.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:Yo s hp;table_heap_after:Yo t stop;table_heap_aligned:aligned 3 stop;table_heap_span:w2n hp<=w2n stop<=w2n Yz;table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");table_memory_domain:memaddrs t=memaddrs s;table_byte_order:be t=be s;table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a
}.
Lemma YCg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:YcW s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->YcW t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(Yd4v s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma Y5w {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya1 s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->Ya1 t bs pl rows n bo arr tx log builder.
Proof. intros G[H E A Span B T D By W];exact(Yd4u s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By(fun a _=>W a)). Qed.
Lemma Yd4w {F}(s t u:state 64 F)hp stop:Yl u=Yl t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq[Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal(@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal(@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal(@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal(@be _ _)Eq).
constructor;unfold Yo in*;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qbo.
Module Qbh.
Import QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3.
Lemma tx_row_compatible r:List.In r tx_rows ->YOe r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YOe,YkF;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0 Qaq QaI Qfh Ql7.
Lemma Ycw {F}(s:state 64 F)hp tab size stride a:YYI s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->forall b n,YJ8 tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End& (pos&next&live&slots&Layout&_))Low Str.
destruct Layout as((F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcX in*;repeat split;nia.
Qed.
Lemma YkI {F}(s t:state 64 F)hp stop owns rows:Yc1 s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->YZ r b n ->YB b n a ->memory t a=memory s a) ->Yc1 t stop owns rows.
Proof.
intros(Items&Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YlA s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma YVH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;lia.
Qed.
Import Qbo.
Lemma YIn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(YVH s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qbh.
Module Qkt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou.
Definition YD2 r a:=exists b n,YZ r b n/\YB b n a.
Lemma Yd4x {F}(s:state 64 F)r hp a:let tab:=Yx r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=YcX arr in
Ybd s hp r ->Yd0H tab ns ord cap a ->YD2 r a.
Proof.
intros tab arr ns ord cap(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
change(YdI s tab(array_keys arr)ns ord pos(Yau r)(table_stride r)cap)in Layout.
destruct Layout as((Floor&NR&OR) &KF&KN&_).
intros[(off&Off& ->)|[(i&off&B&Off& ->)|(i&B& ->)]].
- exists tab,88;split;[left;auto|unfold YB;destruct Off as[->|[->| ->]];rewrite Yq by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold YB].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(Yri ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold YB;rewrite(YMW ord i cap OR B);lia].
Qed.
Theorem Yd4y {F}(s t:state 64 F)r hp root pos live tag ret:let tab:=Yx r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=YcX arr in
Ybd s hp r ->YCR s tab ns ord root(n2w(Yau r))pos cap live tag ->0<w2n pos ->code s=Yh ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YvQ(YD2 r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(YiE a(memory s a))(memory t)).
apply(Yd0R s t tab ns ord root(n2w(Yau r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(Yd4x s r hp a Ready J).
- pose proof(YaXt s t ret Code Run Miss)as E;rewrite(f_equal(@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import QaJV QcQ QKb.
Theorem YvN {F}(s t:state 64 F)r hp ret:Ybd s hp r ->code s=Yh ->Ya s(strlit "t")(Yx r) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YvQ(YD2 r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&_&_&_&_&_&_&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Index&_)].
- pose proof(YcAi s t _ ret Code T Empty Run)as ->.
pose proof(YaXt s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(Yd4y s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qkt.
Module QCw.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qkt QaI Qbh Ql7 Qfh QaP.
Lemma Yd4z r b n a:Yaw(fun c k=>c=b/\k=n)r ->YB b n a ->~YD2 r a.
Proof. intros Sep[Lo Hi](c&k&Seg&L&H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem Yd50 {F}(s t:state 64 F)hp owns prefix r suffix:let members:=prefix++r::suffix in
Yc1 s hp owns members ->List.NoDup(map Yx members) ->memaddrs t=memaddrs s ->be t=be s ->YvQ(YD2 r)(memory s)(memory t) ->YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r) ->Yc1 t hp owns members/\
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
apply(YlA s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(Yd4z r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(Yd4z r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(proj2(Items r R)b n d l O S).
Qed.
End QCw.
Module QgH.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaF]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qc0.
Theorem Yd51 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczR s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczr s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnI s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(Yczx pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Yczy(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(Yczy old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Yczz t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YiG _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Yczz t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Yczz t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End QgH.
Module Ql5.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Definition delete_family:=Ydx(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yi guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yh ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yar k delete_family Closed(_,s)C Body _ _ E).
Qed.
Theorem Yd52 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s(owner_record o bs tx msg)row r ->Ybd s hp r ->YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yx r))by(congruence).
pose proof(YvN s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(YaXt s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base&Width&Wide&Rep);apply(YlA s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yd50 s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
split;[|split;[exact W|intros a High;apply Writes;intros(b&len&Seg&Lo&Hi);destruct Ready as(Base&Width&Wide&Rep);destruct(Ycw s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End);lia]];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnI s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YiG _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
End Ql5.
Module QkP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Definition Y5U:list N:=[0;64;104;184].
Definition Y7Y:=List.map strlit["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:forallb(Yax7(Ydx Y7Y)Y5U)Y7Y=true/\
forallb(preserves_key(strlit "ev")5)Y7Y=true.
Proof. vm_compute;auto. Qed.
Definition Yd53 op:=match YfU op dispatcher with|Some(_,Some p)=>frame_writes(Ydx Y7Y)Y5U p&&Ypt p|_=>false end.
Local Opaque dispatcher evaluate Yh.
Import Qrn QbZ.
End QkP.
Module Qqi.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs QiO.
Lemma Yd54 {F}(s t:state 64 F)m parent gas bank ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Yaon s gas bank ->evaluate(Yadj,s)=(Some(panSem.Return ret),t) ->forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis).
rewrite checked_message_program;intro E.
destruct(Yaoi Yaoe _ _ _ _ _ M Sc Yaol E)as(v&Lv&Fv&T).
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
pose proof(Yaom x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybl _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(Yaoi Yaof _ _ _ _ _ My Sy Yaok T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(Yadp z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);try solve[unfold Ya;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn[Yaoe Yaof List.map fst List.In]in In;intuition lia.
Qed.
Theorem YWj {F}(s t:state 64 F)fp sp gas bank ret:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Yaon s gas bank ->evaluate(Yi guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,w2n fp<=w2n m/\w2n m+176<=w2n sp/\
forall a,Yxi m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(eval s(Ya9(strlit "ev")112)=Some pv)in Read.
destruct(YRn _ _ _ Read)as([parent] & ->).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yh(strlit "msg_new_scratch")=Some([],(Yi guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaoo alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold Yxi in Out;subst addr;rewrite Yq in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(Yd54 entry z m parent gas bank ret M P(Yaop s u parent m gas bank Args)Fields addr Apart).
exact(Clean addr Out).
Qed.
Import Qk5 Qbl.
End Qqi.
Module QnT.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs QiO QhI Qqi Qbl Qk5.
Definition Yd55:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP Yh(strlit "child_message")=Some(Yd55,(Yi guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YJt {F}(s:state 64 F)vs p ls rt:lookup_code Yh(strlit "child_message")vs=Some(p,(ls,rt)) ->p=Yi guestFn_child_message/\exists gas bank,Yaon(set_locals ls s)gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_&&_)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_&Types);apply bool_decide_spec in Types;unfold Yd55 in Types.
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
destruct(YHi svalue(eq_sym ty5))as(a&b&c&d& ->).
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
End QnT.
Module QkU.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qi6 Qe9.
Lemma Yd56 {F}(s t:state 64 F)fp sp ret:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->evaluate(Yi guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals t=globals s|+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&sh&value&u&v&A&L&Alloc&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyZ(n2w 176)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S&F0&Above&Room& -> &Mem&Globals).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;rewrite Sp in S;injection S as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(m:=Yqi(n2w 176)sp)in*;specialize(Room Ordered);change(w2n m+176<=w2n sp)in Room.
assert(Al:aligned 3 m=true)by(unfold m,Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(vs&p&lc&rt&rv&z&Args&Look&Clear&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite M in Args;injection Args as<-.
destruct(YaGm entry z m _ _ _ _(eq_trans Cu C)Look Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(Restored&Clean).
pose proof(Yt3 _ _ _ _ End)as V;change(FLOOKUP(locals entry) (strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s|+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:globals_check(fun _=>false)Yadj=true/\checked_return 48(strlit "m")Yadj=true.
Proof. vm_compute;auto. Qed.
Theorem YQy {F}(s t:state 64 F)fp sp ret:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->evaluate(Yi guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals t=globals s|+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yh(strlit "msg_new_scratch")=Some([],(Yi guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yd56 alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQG 48 _ _(proj2 child_field_effects)entry z _ m M Fields)as Ret.
assert(Code:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C)).
pose proof(globals_check_sound(fun _=>false)ltac:(intros f H;discriminate H)Yadj(proj1 child_field_effects)entry z _ Code Fields)as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s|+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End QkU.
Module Qth.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qrl.Yn9 Ybo.
Example child_binding_cut:prefix_target child_msg_mark[] (snd YxK)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition Yd57:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma Yd58 {F}:@read_env F Yd57.
Proof.
apply Ya8j;[apply Ya8j;[apply Yhb|]|].
- apply(Ya8i no_reads _[] (Yi guestFn_frame_mem_mark)One);[vm_compute;reflexivity|apply Yhb|reflexivity].
- apply(Ya8i no_reads _[] (Yi guestFn_scratch_mark)One);[vm_compute;reflexivity|apply Yhb|reflexivity].
Qed.
Example child_prefix_is_read_only:YlJ Yd57(before_mark child_msg_mark(snd YxK))=true.
Proof. vm_compute;reflexivity. Qed.
End Qth.
Module QuB.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs QiO.
Import Qqi QaN QJ QjF Qaf Qc6 Qby QoM Qa2 Qss Qac ProtectedGlobal.
Definition Yd59:=match Yadl with Seq _ tail=>tail|_=>Skip end.
Definition Yd5A(p:prog 64):=match p with Seq(Store a _)_=>match Yyo(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target Yd5A[strlit "m";strlit "disable_pre"]Yadj=Some Yd59.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yi guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd5B {F}(s t:state 64 F)m ev dst src:Ya s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Store(message_slot dst)(Ya9(strlit "ev")src),s)=(None,t) ->Yj t m dst=Yj s ev src/\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(YtR _ _ _ _ Run)as(v&R).
destruct(YcNg s _ _ _ R)as(h&tab&G&_&C& ->);rewrite Ev in G;injection G as<-.
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ M)R Run)as(_&Value&Other);rewrite C;auto.
Qed.
Lemma Yd5C {F}(s t:state 64 F)m ev disable ret:Ya s(strlit "m")m ->Ya s(strlit "disable_pre")disable ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall off,off=168 \/off=176 ->Yadm m(ev+n2w off)%w[152;160;168]) ->evaluate(Yd59,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\Yj t m 152=Yj t ev 168/\Yj t m 160=Yj t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&P&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Q&Next).
destruct(YcO _ _ _ _ _ _ Next)as(z&W&End).
destruct(Ybl _ _ _ _ P)as(L&G);destruct(Ybl _ _ _ _ Q)as(L' &G').
destruct(Yd5B s u m ev 152 168 M Ev P)as(A&K1).
destruct(Yd5B u v m ev 160 176 ltac:(unfold Ya;rewrite L;exact M)ltac:(rewrite G;exact Ev)Q)as(B&K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold Ya;rewrite L',L;exact M)ltac:(unfold Ya;rewrite L',L;exact D)W)as(Lz&_&K3).
pose proof(Yt3 _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as<-.
apply YLk in End;subst t;split;[reflexivity|].
change(Yj z m 152=Yj z ev 168/\ Yj z m 160=Yj z ev 176).
unfold Yj in*;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.
Theorem Yd5D {F}(s t:state 64 F)ev fp sp gas bank ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Yaon s gas bank ->evaluate(Yi guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\memaddrs s m/\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\
Yj t m 152=Yj s ev 168/\Yj t m 160=Yj s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(YbI(strlit "ev")_(Ybx(strlit "ev")8)_ child_ev_check s t _ C Whole)as EndEv.
destruct(YWj s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other&_&Bound&Outside).
assert(Parent:forall off,off<280 ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Outside;right;rewrite Yq by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(eval s(Ya9(strlit "ev")112)=Some pv)in Read.
destruct(YRn _ _ _ Read)as([parent] & ->).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yh(strlit "msg_new_scratch")=Some([],(Yi guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaoo alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
change(evaluate(Yadj,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(YgK _ _ _ _ handle_copy_path _ _ _ _ _(reached_root Yadj entry)Fields)as(copy&lastCopy&Path&At&Slots&BodyCopy).
destruct(YjU _ _ _ _ _ Path _ _ BodyCopy)as(end_&End&Data);rewrite Fields in End;injection End as<-.
assert(Mc:Ya copy(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(Yaop s u parent m gas bank Args)as(_&_&_&_&tr&st&dis&_&_&Dis).
assert(Dc:Ya copy(strlit "disable_pre")dis)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal(@globals 64 _)Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal(@memory 64 _)Data).
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite<-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(Yaz5(strlit "ev")Yd59 eq_refl copy lastCopy _(YP _ _ Ce _ _ At)BodyCopy). }
destruct(Yd5C copy lastCopy m ev dis ret Mc Dc Gc ltac:(intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);rewrite !Yq in Eq by(pose proof(w2n_lt sp);lia);lia)BodyCopy)as(Ret&First&Second).
assert(Dom:memaddrs s m).
{ destruct(YcO _ _ _ _ _ _ Fields)as(a&Put&_).
destruct(YtR _ _ _ _ Put)as(x&X).
destruct(YRn _ _ _ X)as([n] & ->).
destruct(YbK _ _ _ _ _ _(Ybe entry _ _(n2w 0)M)X Put)as(Valid&_).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite<-(Parent 168 ltac:(lia));change(Yj z m 152=Yj z ev 168);unfold Yj;rewrite CopyM;exact First.
- rewrite<-(Parent 176 ltac:(lia));change(Yj z m 160=Yj z ev 176);unfold Yj;rewrite CopyM;exact Second.
Qed.
End QuB.
Module QCz.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qrl.Yn9 Ybo.
Example child_binding_cut:prefix_target child_msg_mark[] (snd YxK)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QtM.
End QCz.
Module Qaan.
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
Import QT QN QU QFf Q2f Qcx QgQ QQ QaN QJ Qac QjF Qap Qak QbG QG Qab QaP Qby Qaj QoM.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition access_publication_mark(p:prog 64):=match p with|Seq(Store a _)_=>match Yyo(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:prefix_target access_publication_mark[strlit "msg"](Yi guestFn_frame_new)=Some Yd0t.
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
Import QT QN QU QFf Q2f Qcx QgQ QQ QaN QJ Qac QjF Qap Qak QbG QG Qab QaP Qby Qaj QoM.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QDj Qgp Qk5 Qdr Qaw QaY Qiy QnO QQJ QZ Qap Qio Qau QaL QjU QaG QbB Qa5 QYC QaC QaA9 QbD Qaf Qc7 QdU Qdq QY QbH QbG QcZ.
Local Transparent Yh.
Import QaZc Qcx QDj QC3.
Theorem Yd5E input ctxt s0 k s t msg ret hp fp sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yi guestFn_frame_new)s ->Ya s(strlit "msg")msg ->YaK s hp fp sp ->Ybz hp fp sp ->w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory s)msg i)+32<=scratchStart) ->exists child,ret=ValWord child/\Yd18 s msg t child/\YQa t child 168 264/\YQa t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_&Fp&Sp);pose proof Arenas as(_&_&Floor&Order&Upper&_).
destruct(Yd1P input ctxt s0 k s t msg ret D At Msg Run)as(u&e&Site&R&_&_&Suffix&Publish).
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yh)by exact(YP _ _ C _ _ At).
destruct(YaMe s t fp sp ret Cs Fp Sp Floor Order Upper Run)as(child&R' & (Low&Fit&_) &Gap);rewrite R in R';injection R' as<-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(Yd1N s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas))))Empty Msg Fp Sp Order(or_introl Old)Room(Ybp s msg 120)FitCode(Ybp s msg 40)(Ybp s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate||reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite Yq by lia;lia).
assert(Stable:forall i,i<=160 ->Yaa(memory u)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;rewrite<-(Suffix _(Yd1Q e(msg+n2w i)%w ltac:(lia) (or_introl(MsgAbove i I)))).
rewrite Preserved by(rewrite Yq by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->Yd16 e(msg+n2w i)%w/\Yd16 e(Yaa(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply Yd1Q;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yq by(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_&Handles&Pair);split;[unfold Yd18 in*;destruct Handles as(A&B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem Yd5F input ctxt s0 k s t msg kind ret hp fp sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yi guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaK s hp fp sp ->Ybz hp fp sp ->w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory s)msg i)+32<=scratchStart) ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yd18 s msg t child/\YQa t child 168 264/\YQa t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Yez input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent&Ev).
assert(Prev:Yqo s)by exact(Yez input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(YaXc s t parent kind msg ret Ev Prev Kind Msg Run)as(active&record&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
assert(Tick:=Y0n _ _ _ _ _ _ _ _ Body).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Look&New&Tail& ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in*;lia]]. }
assert(Fn:FLOOKUP Yh(strlit "frame_new")=Some([(strlit "msg",One)],(Yi guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(Yd5E input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)as(e& -> &Handles&A&B).
destruct(YbPf entry u _ Ms New)as(e' & [= <-] &Arena&Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=YYH _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:Y8 v)by exact(YbQp entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:Yqo v)by exact(YaXa _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent/\Ya v(strlit "kind")kind/\Ya v(strlit "msg")msg)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P&K&M).
destruct(Yd1S v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec&Cur&Gap&Keep).
destruct(YbQq v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' &Cur' &Floor);rewrite Cur in Cur';injection Cur' as<-.
destruct Handles as(Addr&Stor).
change(Yaa(memory v)e 168=Yaa(memory s)msg 152)in Addr.
change(Yaa(memory v)e 176=Yaa(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(Yd1T v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' &A').
destruct(Yd1T v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' &B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End Qaan.
Module QEK.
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
Import QT QN QU QFf Q2f Qcx QgQ QQ QaN QJ Qac QjF Qap Qak QbG QG Qab QaP Qby Qaj QoM.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition access_publication_mark(p:prog 64):=match p with|Seq(Store a _)_=>match Yyo(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:prefix_target access_publication_mark[strlit "msg"](Yi guestFn_frame_new)=Some Yd0t.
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
Import QT QN QU QFf Q2f Qcx QgQ QQ QaN QJ Qac QjF Qap Qak QbG QG Qab QaP Qby Qaj QoM.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QDj Qgp Qk5 Qdr Qaw QaY Qiy QnO QQJ QZ Qap Qio Qau QaL QjU QaG QbB Qa5 QYC QaC QaA9 QbD Qaf Qc7 QdU Qdq QY QbH QbG QcZ.
Local Transparent Yh.
Import QaZc Qcx QDj QC3 Qae QiZ Qaan QCL QDQ QaaG Q42 QYh QlD QiW QbY.
End QEK.
Module Qbg.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qbg.
Module QgJ.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import Qk2 Qbb.
Lemma active_key_region bs pl rows n bo arr tx log builder:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(YE bs)64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma Y4O {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:let buf:=YE bs in
Ya1 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Ya1 t bs pl rows n bo arr tx log builder.
Proof.
intros buf(hp&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold Yo;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|exact Bounds]].
apply(Yxd s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len(active_key_region bs pl rows n bo arr tx log builder)Sg).
unfold YV in Away;apply W;lia.
Qed.
End QgJ.
Module QsV.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QnK.
Lemma Yd5G {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya1 t bs pl rows n bo arr tx log builder/\
forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yd0S en fin bs pl rows n bo arr tx log builder true row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (Yxw bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QsV.
Module Qaao.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF QaN4 QqE Q3G Qgh QcQ Qas Qa3 Qc0 QgH.
Lemma Yd5H {F}(s:state 64 F)hp r:Yo s hp ->w2n hp<=w2n Yz ->YaB s hp r ->YcPT s(Yx r).
Proof.
intros H Hi R;destruct R as(Base&Width&Str&Shape).
pose proof(proj2(Yhi _ _ _ _ _ _ Shape Base Str(Yx r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min&Ak&An&Ao&End& [(Lay&Head&Nil)|(pos&next&Ready&Range&Count)]).
- exists hp,hp,(Yau r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(Yau r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma Yd5I {F}(s t:state 64 F)tab key value rv:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YcPT s tab ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V(hp&limit&size&stride&H&Fit&Floor&Hi&W&Shape)E a High.
destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_)|(ks&ns&ord&half&pos&next&R&Range&Count&Min&_)].
- apply(YbcM s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay E);right;lia.
- exact(YcPS s t tab hp ks ns ord pos size stride(2*half)next _ key rv R(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)H ltac:(lia)Hi M T V K W E a High).
Qed.
Lemma Yd5J {F}(s:state 64 F)bs tx msg fence first owns o row tab:YaT s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->YcPT s tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(Ybn _ _ _ _ _ Block In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(Ybn _ _ _ _ _ Tx In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(Ybn _ _ _ _ _ Warm In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item&I& ((_&Field) &_));rewrite Slot in Field;injection Field as ->.
exact(Yd5H s hp item H Limit(proj1(proj1 Group item I))).
Qed.
End Qaao.
Module QI7.
Import QnK QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qb1 Qgr QcK QiS QaA QgH Qbq QsV Qc0 Qaao.
Definition YHy(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len/\YB b len a) \/w2n Yz<=w2n a.
Lemma Yd5K {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:mapped s ->YaT s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->YaT t bs tx msg fence first owns/\
forall a,YHy owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t(record_offset row)name tx(Yx item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Yd51 en fin bs tx msg fence first owns transaction_fields row(Yx item)key(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done&Words).
pose proof(Yd5J en bs tx msg fence first owns transaction_fields row(Yx item)Ge Member Se)as Live.
pose proof(Yd5I en fin(Yx item)key(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaT(Yl t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;destruct Obs as[(b&len&O&C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Yd5L {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:mapped s ->YaT s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->YaT t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(Yd5K s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep&Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
Lemma Yd5M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:mapped s ->YaT s bs tx msg fence first owns ->w2n addr+20<=dimword 64 ->
(forall a,Ycz addr 20 a ->exists b len,owns b len/\YB b len a) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
forall a,YHy owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Yd51 en fin bs tx msg fence first owns block_fields row(Yx item)addr(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done&Words).
pose proof(Yd5J en bs tx msg fence first owns block_fields row(Yx item)Ge Member Se)as Live.
pose proof(Yd5I en fin(Yx item)addr(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaT(Yl t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;destruct Obs as[(b&len&O&C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Yd5N {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:mapped s ->YaT s bs tx msg fence first owns ->w2n addr+20<=dimword 64 ->
(forall a,Ycz addr 20 a ->exists b len,owns b len/\YB b len a) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(Yd5M s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep&Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End QI7.
Module Qaap.
Import Qaq QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3.
Lemma tx_row_compatible r:List.In r tx_rows ->YOe r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YOe,YkF;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0.
Lemma Yd5O {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)hp stop buf size protected len:YaT s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->YV buf size bs 80 ->YV buf size tx 72 ->YV buf size msg 176 ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->YaT t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold YV in Ab,At,Am.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(Yxd s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len0 a I Seg[Low E].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Yde s hp r b len0 Ready Seg)as(Slo&Shi).
specialize(Apart protected len b len0 Owned Seg);unfold YV in Apart.
destruct Ready as(Rlo&_);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Qaap.
Module Qa6.
Import Qbb Qbq QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgJ Qaz.
Import alignment.
Import QaA QI7 Qaap QAI.
Definition Yak(bs tx:word 64):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n tx.
Import Qc0.
Lemma Yd5P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):let buf:=YE bs in YaT s bs tx msg fence first owns ->Yak bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->YaT t bs tx msg fence first owns.
Proof.
intros buf G(Lo&High)Gl Dom Byte W;pose proof G as(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&_).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(Yd5O s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _(N.le_refl _)_ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.
Lemma Yd5Q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):YaT s bs tx msg fence first owns ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YaT t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(YHE s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Lemma Yd5R {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):mapped s ->YaT s bs tx msg fence first owns ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->YaT t bs tx msg fence first owns/\forall a,YHy owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(Yd5K s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qa6.
Module Qe0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf.
Definition YEP allow f:=arithmetic_reader 5 f||allow f.
Definition Yeh allow:=YeN(arithmetic_read_only(arithmetic_reader 5))(YEP allow).
Local Opaque arithmetic_reader arithmetic_read_only YeN Yh guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcF root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma Yux p:Yeh allow p=true ->Yd0 root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yd0 root start Lift p).
{ refine(Yyp root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(Ydq _(YbV 5)q Pass x t r(YP _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbV 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qe0.
Module QOP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qe0.
Local Opaque arithmetic_reader arithmetic_read_only YeN Yh guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis Yd5S:forall p,leaf p=true ->Yd0 root start P p.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcF root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma Yd5T p:YeN leaf(YEP allow)p=true ->Yd0 root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yd0 root start Lift p).
{ refine(Yyp root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;split;[exact(Yd5S q Pass x r t At Px E Flow)|].
destruct(Run q x r t At E)as(D&B);auto.
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbV 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QOP.
Module QBZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YAf {F}(s:state 64 F):=FLOOKUP(locals s)(strlit "prep_snapshot")=FLOOKUP(globals s)(strlit "journal_n").
Lemma Yd5U {F}(s t:state 64 F)ret:code s=Yh ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YJs caller/\Yl caller=Yl s/\YAf caller/\
evaluate(YJs,caller)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbA1)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbA1 Y8J panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Y8J s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E).
assert(M:memory t=memory last)by(eapply YbRk;[exact Run|exact A|exact L|exact Snap|exact E]).
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
destruct(YbNY _ _ _ _ _ _ _ _ _ R E)as(loaded&u&_&R1&B&Mu).
destruct(YbNY _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&_&R2&H&Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[exact H|congruence]]]].
unfold YAf;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma Yd5V {F}(s t:state 64 F)ret:code s=Yh ->evaluate(YJs,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yl en=Yl s/\ reached YJs s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\ reached YJs s Yj6 handler/\
evaluate(Yj6,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YJs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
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
End QBZ.
Module Qaaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QBZ QgG QKN.
Lemma Yd5W {F}(s t:state 64 F)ret:code s=Yh ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YJs caller/\Yl caller=Yl s/\YAf caller/\FLOOKUP(locals caller)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\
evaluate(YJs,caller)=(Some(panSem.Return ret),last) /\ Yl t=Yl last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbA1)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbA1 Y8J panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Y8J s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E&M).
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
destruct(Yd4D _ _ _ _ _ _ _ _ _ R E)as(loaded&u&R1&B&Mu).
destruct(Yd4D _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&R2&H&Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact H|congruence]]]]].
unfold YAf;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma Yd5X {F}(s t:state 64 F)ret:code s=Yh ->evaluate(YJs,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yl en=Yl s/\ reached YJs s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ reached YJs s Yj6 handler/\
evaluate(Yj6,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YJs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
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
End Qaaq.
Module Qaar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qe0 QOP QhU Qak QkZ Qaaq QiY QaG.
Definition Yd5Y(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
Local Opaque Yh guestAst evaluate.
End Qaar.
Module QTB.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaF]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qc0.
Import Qaar Qaao QgH QhU QaL Qrj Qgr Qag ProtectedGlobal.
End QTB.
Module QT6.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QPu QaCN QgZ Q3w Qy5 QRW QaB7 Qaa5.
Theorem Yd5Z {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab free next cap stride ->free<>n2w 0 ->YkP s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yft t nodes free 0(n2w 0).
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbT entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVy entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YYe pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(Yd2Q pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.
End QT6.
Module QTQ.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QPu QaCN QgZ.
Theorem Yd5a {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab free next cap stride ->free<>n2w 0 ->YkP s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord free/\ globals t=globals s/\ Ydh t tab successor next cap stride/\
YdI t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbT entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVy entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YbWY pre fin tab free successor next size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Id&Gl&Hf&Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End QTQ.
Module QTC.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QPu QaCN QgZ Q3w Qy5 QRW QaB7.
Theorem Yd5b {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab free next cap stride ->free<>n2w 0 ->YkP s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YkP t nodes free 24(n2w(size*8)) /\ memory t(Yfq order pos)=Word free/\ Yft t nodes free 16 pos/\
(forall off w,off+8<=88 ->off<>24 ->off<>72 ->Yan s tab off w ->Yan t tab off w) /\
forall a,w2n nodes<=w2n a ->~YVh nodes free a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbbT entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbVy entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YYe pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
destruct(YbWN pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(Tag&Entry&Back).
rewrite word_mul_n2w in Tag.
split;[exact Tag|split;[exact Entry|split;[exact Back|split]]].
- intros off w Limit CountOff FreeOff Slot.
destruct(YacC pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(_&Frame).
destruct(Post off w Limit FreeOff Slot)as(Dom&Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Dom|change(Yj fin tab off=Word w);rewrite Frame by assumption;exact Cell].
- intros a Above Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YbXn pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Above Out E D).
Qed.
End QTC.
Module Qaas.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC QPu QaCN Qs6 Qx4 QgZ Qs1 QSp QaJe QaJd QMZ.
Lemma Yd5c nodes cap(i j:word 64):w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->i<>j ->YbQ nodes i(n2w 0)<>YbQ nodes j(n2w 0).
Proof.
intros Room I J Diff E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
rewrite(Yri nodes i(n2w 0)cap Room I ltac:(reflexivity)),(Yri nodes j(n2w 0)cap Room J ltac:(reflexivity))in E;lia.
Qed.
Theorem Yd5d {F}(s:state 64 F)tab nodes frontier live slots i cap:Yvf s tab nodes frontier live slots ->live i ->0<w2n i<w2n frontier ->Yvj tab nodes cap ->w2n frontier<=cap+1 ->Yvf(set_memory(YWy(memory s)tab nodes i)s)tab nodes frontier(fun j=>live j/\ j<>i)(i::slots).
Proof.
intros([Domain Head] &Unique&All&Links)Live I Sep Limit.
rewrite Forall_forall in All.
assert(Header:(tab+n2w 72)%w<>YbQ nodes i(n2w 0)).
{ apply(Yzd tab nodes cap i(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
assert(H:theWord(memory s(tab+n2w 72)%w)=YrQ slots)by(unfold Yj in Head;rewrite Head;reflexivity).
assert(Fresh:~List.In i slots)by(intro In;exact(proj2(All i In)Live)).
split;[split;[exact Domain|unfold Yj,YWy,YP2;cbn[set_memory memory YrQ hd];unfold combin.UPDATE;destruct(decide _);congruence]|].
split;[now constructor|split].
- constructor;[split;[exact I|tauto]|rewrite Forall_forall;intros j In;destruct(All j In);split;tauto].
- split.
+unfold Yft,YWy,YP2;cbn[set_memory memory];unfold combin.UPDATE;repeat destruct(decide _);congruence.
+apply(YcTY s _ nodes slots Links);intros j J.
destruct(All j J)as(B&Dead);assert(D:j<>i)by(intro E;subst j;contradiction).
assert(Header2:(tab+n2w 72)%w<>YbQ nodes j(n2w 0)).
{ apply(Yzd tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
destruct Sep as(_&Room&_);pose proof(Yd5c nodes cap j i Room ltac:(lia)ltac:(lia)D)as Apart.
cbn[set_memory memory];unfold YWy,YP2;unfold combin.UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qaas.
Module QTp.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC QPu QaCN Qs6 Qx4 QgZ Qs1 QSp QaJe QaJd QMZ Qaas Qa5.
Lemma Yd5e {F}(s:state 64 F)tab nodes frontier live slots a v:Yvf s tab nodes frontier live slots ->(tab+n2w 72)%w<>a ->
(forall j,List.In j slots ->YbQ nodes j(n2w 0)<>a) ->Yvf(set_memory(YP2(memory s)a v)s)tab nodes frontier live slots.
Proof.
intros([D H] &U&Safe&Links)Head Cells;split;[split;[exact D|unfold Yj,YP2,combin.UPDATE in*;cbn[set_memory memory];destruct(decide _);congruence]|].
split;[exact U|split;[exact Safe|apply(YcTY s _ nodes slots Links)]].
intros j J;specialize(Cells j J);cbn[set_memory memory];unfold YP2,combin.UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yd5f nodes cap(i j:word 64)off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->off=8 \/off=16 ->YbQ nodes i(n2w 0)<>YbQ nodes j(n2w off).
Proof.
intros Safe I J[->| ->]E;apply(f_equal w2n)in E;rewrite(Yri nodes i(n2w 0)cap Safe I ltac:(reflexivity))in E.
- rewrite(Yri nodes j(n2w 8)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+8)in E;lia.
- rewrite(Yri nodes j(n2w 16)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+16)in E;lia.
Qed.
Theorem Yd5g {F}(s:state 64 F)tab nodes frontier live slots parent grand sibling leaf cap:Yvf s tab nodes frontier live slots ->Yvj tab nodes cap ->w2n frontier<=cap+1 ->live parent ->live sibling ->live leaf ->leaf<>parent ->0<w2n parent<w2n frontier ->0<w2n leaf<w2n frontier ->w2n sibling<=cap ->w2n grand<=cap ->Yvf(set_memory(YWy(YcAx(memory s)tab nodes parent grand sibling)tab nodes leaf)s)tab nodes frontier(fun i=>(live i/\i<>parent) /\i<>leaf)(leaf::parent::slots).
Proof.
intros Pool Sep Next P S L Diff PB LB SB GB.
pose proof Pool as(_&_&Valid&_);rewrite Forall_forall in Valid.
set(m1:=YP2(memory s)(YbQ nodes sibling(n2w 0))grand).
set(s1:=set_memory m1 s).
assert(A:Yvf s1 tab nodes frontier live slots).
{ apply(Yd5e s tab nodes frontier live slots _ grand Pool).
- apply(Yzd tab nodes cap sibling(n2w 0)72 Sep SB ltac:(reflexivity)ltac:(reflexivity)).
- intros j In;destruct(Valid j In)as(B&Dead).
apply(Yd5c nodes cap j sibling(proj1(proj2 Sep))ltac:(lia)SB);intro Eq;subst j;contradiction. }
set(a:=YcAu m1 tab nodes parent grand).
set(s2:=set_memory(YP2 m1 a sibling)s1).
assert(B:Yvf s2 tab nodes frontier live slots).
{ apply(Yd5e s1 tab nodes frontier live slots a sibling A).
- unfold a,YcAu;destruct(bool_decide(grand=n2w 0));[intro E;apply Yds in E;[lia|reflexivity|reflexivity]|].
destruct(bool_decide _);[exact(Yzd tab nodes cap grand(n2w 8)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))|exact(Yzd tab nodes cap grand(n2w 16)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))].
- intros j In;pose proof(proj1(Valid j In))as Bound;unfold a,YcAu;destruct(bool_decide(grand=n2w 0)).
+intro E;exact(Yzd tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)(eq_sym E)).
+destruct(bool_decide _);[exact(Yd5f nodes cap j grand 8(proj1(proj2 Sep))ltac:(lia)GB(or_introl eq_refl))|exact(Yd5f nodes cap j grand 16(proj1(proj2 Sep))ltac:(lia)GB(or_intror eq_refl))]. }
pose proof(Yd5d s2 tab nodes frontier live slots parent cap B P PB Sep Next)as Released.
exact(Yd5d _ tab nodes frontier _(parent::slots)leaf cap Released(conj L Diff)LB Sep Next).
Qed.
End QTp.
Module QUi.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 Qmc Qnb Qlu QjY Qlm QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC QPu QaCN Qs6 Qx4 QgZ Qs1 QSp QaJe QaJd QMZ Qaas Qa5 QTp Qjl QjQ QQA QQc QK3.
Lemma Yd5h {F}(s t:state 64 F)tab nodes frontier live slots:memory t=memory s ->memaddrs t=memaddrs s ->Yvf s tab nodes frontier live slots ->Yvf t tab nodes frontier live slots.
Proof.
intros Mem Dom([D V] &U&All&Links);split;[split;[rewrite Dom;exact D|unfold Yj in*;rewrite Mem;exact V]|].
split;[exact U|split;[exact All|apply(YcTY s t nodes slots Links);intros;now rewrite Mem]].
Qed.
End QUi.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qx4 Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZd QaZh QaZi QaZj QaZf QaZk QaZg QaZl QaZm QaZn QTp Qs1 QUi QXt.
Lemma Yd5i m tab leaf cap:let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfW m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
Yl5 tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Yfq order last)))<=cap ->Yaa(YT5 m tab leaf)tab 72=Yaa m tab 72.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(Yfq order last)))in*.
pose proof(Yzd tab nodes cap moved(n2w 16)72(Yd08 _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T&N&O).
assert(B:(tab+n2w 72)%w<>Yfq order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YMW _ _ _ O P),Yq in E;pose proof(w2n_lt order);lia. }
unfold YT5;fold nodes last;change(theWord(m(YbQ nodes leaf(n2w 16))))with pos.
unfold Yaa at 1;rewrite YxQ by frame_offsets;unfold YcB8;fold order moved;unfold YcB6;destruct(bool_decide(pos=last));[reflexivity|rewrite YxQ by exact A;rewrite YxQ by exact B;reflexivity].
Qed.
Theorem Yd5j {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YfW m nodes leaf 0 in let sib:=YcB4 m nodes leaf p in
YCR s tab nodes order root bytes current cap live tag ->journal_parent_links m nodes root bits live tag ->Yd1e m nodes order current live tag bits ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->forall frontier slots,Yvf s tab nodes frontier live slots ->w2n frontier<=cap+1 ->
(forall i,live i ->0<w2n i<w2n frontier) ->Yvf(set_memory(YHO m tab leaf)s)tab nodes frontier(YUQ live p leaf)(leaf::p::slots).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
pose proof Tree as(Order&RootLive&Idx&Leaves).
assert(N:Yaa m tab 40=nodes)by(unfold m,Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa m tab 48=order)by(unfold m,Yaa,Yj in*;rewrite Ord;reflexivity).
assert(K:Yaa m tab 24=current)by(unfold m,Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa m tab 56=root)by(unfold m,Yaa,Yj in*;rewrite Root;reflexivity).
destruct(Yd1m s nodes root bits live tag leaf Order Links L Nonroot)as(P&IP&Sib&Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=YfW m nodes p 0).
set(ready:=YT5 m tab leaf).
destruct(Leaves leaf L Leaf)as(PB&_);change(w2n(YfW m nodes leaf 16)<=cap)in PB.
destruct(Entries _(Yd04 current Pos))as(moved&Cell&ML&MT&MP).
assert(M:w2n(theWord(m(Yfq order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:Yaa ready tab 56=root)by(rewrite<-H;apply(Yd0B _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->YfW ready nodes i 0=YfW m nodes i 0).
{ intros i I;rewrite<-N;apply(Yd1g _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->Yd1c off ->YfW ready nodes i off=YfW m nodes i off).
{ intros i off V Internal Lane;rewrite<-N;apply(Yd1h _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YcB4 ready nodes leaf p=sib).
{ unfold sib,YcB4;change(theWord(ready(YbQ nodes p(n2w 8))))with(YfW ready nodes p 8);change(theWord(ready(YbQ nodes p(n2w 16))))with(YfW ready nodes p 16);rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g/\tag g<>bits/\(YfW m nodes g 8=p \/YfW m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YHO m tab leaf=YWy(YcAx ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with|- _= ?rhs=>change(YcBB ready tab(Yaa m tab 40)leaf=rhs)end;rewrite N;unfold YcBB;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YcB1;fold(YfW ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));fold p;fold(YfW ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with|- _= ?rhs=>change(YWy(YcAx ready tab nodes p g(YcB4 ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
intros frontier slots Pool Max Bound.
assert(Prepared:Yvf(set_memory ready s)tab nodes frontier live slots).
{ destruct Pool as([Domain Val] &Unique&All&PoolLinks);split.
- split;[exact Domain|change(ready(tab+n2w 72)%w=Word(YrQ slots))].
rewrite(loaded_word ready(tab+n2w 72)%w);f_equal;change(Yaa ready tab 72=YrQ slots).
unfold ready;rewrite(Yd5i m tab leaf cap);[unfold Yaa,Yj in*;unfold m;rewrite Val;reflexivity| | |];rewrite ?N,?O,?K;assumption.
- split;[exact Unique|split;[exact All|apply(YcTY s(set_memory ready s)nodes slots PoolLinks)]].
intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In))as Range.
change(ready(YbQ nodes i(n2w 0))=m(YbQ nodes i(n2w 0))).
rewrite(loaded_word ready _),(loaded_word m _);f_equal;apply Pr;lia. }
rewrite Final.
assert(Ne:leaf<>p)by(intro Eq;apply IP;rewrite<-Eq;exact Leaf).
pose proof(Yd5g(set_memory ready s)tab nodes frontier live slots p g sib leaf cap Prepared(Yd08 _ _ _ _ R)Max P(proj1 Sib)L Ne(Bound _ P)(Bound _ L)(Idx _(proj1 Sib))GB)as Out.
destruct Out as(Header&U&Good&Q);split;[exact Header|split;[exact U|split;[|exact Q]]].
eapply Forall_impl;[|exact Good];intros i[B Dead];split;[exact B|unfold YUQ;tauto].
Qed.
End Qaat.
Module Qaau.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QgZ.
Import QaBJ Qa37 Qa35 QJk Qa0B Qou Q26 Qac QaO QaBR QaBK QaBF QaBP QaB8 QaBA QjY QaBo Q8R Qlu QZQ QZV QwP QZv QOB QaBr Qjl QaBs Q58 QaZd.
Section Paths.
Context(old new:word 64->N->word 64)(tag:word 64->word 64)(bits:word 64)(survives:word 64->Prop).
Hypothesis edge:forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in survives(new i off) /\child_path old tag bits(old i off)(new i off).
Lemma Yd5k a b c:child_path old tag bits a b ->child_path old tag bits b c ->child_path old tag bits a c.
Proof. intros Left Right;induction Left;[exact Right|eapply below_child;eauto]. Qed.
Lemma Yd5l a b:child_path new tag bits a b ->survives a ->survives b/\child_path old tag bits a b.
Proof.
intro Path;induction Path as[i|i side c leaf Internal Next Tail IH];intro At;[split;[exact At|constructor]|].
destruct(edge i side At Internal)as(C&Via);cbn zeta in C,Via;rewrite Next in C,Via;destruct(IH C)as(End&More).
split;[exact End|eapply below_child;[exact Internal|reflexivity|eapply Yd5k;[exact Via|exact More]]].
Qed.
End Paths.
Theorem Yd5m {F}(s t:state 64 F)nodes bits(live survives:word 64->Prop)tag stored:
(forall i,survives i ->live i) ->
(forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in
survives(Ykl t nodes i off) /\below s nodes tag bits(Ykl s nodes i off)(Ykl t nodes i off)) ->
(forall i q,survives i ->tag i=bits ->w2n q<w2n bits ->YcU t(stored i)q=YcU s(stored i)q) ->
(forall i,live i ->w2n(tag i)<=w2n bits) ->YKo s nodes live tag stored bits ->YPd s nodes live tag stored bits ->YKo t nodes survives tag stored bits/\YPd t nodes survives tag stored bits.
Proof.
intros Sub Edge Keys Bound Partition Prefix.
set(expand:=Yd5l(Ykl s nodes)(Ykl t nodes)tag bits survives Edge).
split.
- intros i side leaf At Int Leaf Path;destruct(Edge i side At Int)as(C&Via);destruct(expand _ _ Path C)as(L&Tail).
assert(Q:w2n(tag i)<w2n bits)by(pose proof(Bound i(Sub i At));assert(w2n(tag i)<>w2n bits)by(intro E;apply Int;rewrite<-(n2w_w2n(tag i)),<-(n2w_w2n bits),E;reflexivity);lia).
rewrite(Keys leaf _ L Leaf Q);apply(Partition i side leaf(Sub i At)Int Leaf).
exact(Yd5k _ _ _ _ _ _ Via Tail).
- intros i x y At X Y A B q Q;destruct(expand _ _ A At)as(L&P);destruct(expand _ _ B At)as(R&T).
assert(Small:w2n q<w2n bits)by(pose proof(Bound i(Sub i At));lia).
rewrite(Keys x _ L X Small),(Keys y _ R Y Small);exact(Prefix i x y(Sub i At)X Y P T q Q).
Qed.
End Qaau.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qx4 Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZd QaZh QaZi QaZj QaZf QaZk QaZg QaZl QaZm QaZn QTp Qs1 QUi QK3 Qaau QKb Q58 QaBs Qlu QaZo QXt.
Theorem Yd5n {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf stored:let bits:=(bytes*n2w 8)%w in let m:=memory s in let after:=set_memory(YHO m tab leaf)s in
let p:=YfW m nodes leaf 0 in let new:=YUQ live p leaf in
Yx7 s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
(forall i q,new i ->tag i=bits ->w2n q<w2n bits ->YcU after(stored i)q=YcU s(stored i)q) ->YKo s nodes live tag stored bits ->YPd s nodes live tag stored bits ->YKo after nodes new tag stored bits/\YPd after nodes new tag stored bits.
Proof.
intros bits m after p new Linked Pos L Tag Ne Keys.
pose proof Linked as(T&Links&Entries);pose proof T as(_&_&_&_&_&_&_& (Ord&_) &_).
pose proof(Yd25 s tab nodes order root bytes current cap live tag leaf Linked Pos L Tag Ne)as((_&_&_&_&_&_&_& (Ord' &_) &_) &_).
pose proof(Yd1x s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag Ne)as(_&_&_&Children).
set(sib:=YcB4 m nodes leaf p);fold m bits after p new sib in Children,Ord'.
destruct(Yd1m s nodes root bits live tag leaf Ord Links L Ne)as(P&Internal&Surv&_);fold m p sib in P,Internal,Surv.
apply(Yd5m s after nodes bits live new tag stored);[intros i H;exact(proj1 H)| |exact Keys|intros i H;exact(proj1(proj2(Ord i H)))].
intros i side I Br;set(off:=if side then 16 else 8).
assert(Off:Yd1c off)by(destruct side;[right|left];reflexivity).
assert(N:Ykl after nodes i off=Y9t p sib(Ykl s nodes i off))by(exact(Children i off I Br Off)).
split.
- destruct(proj2(proj2(Ord' i I))Br)as(l&h&LL&HH&VL&VH&_).
destruct side;unfold off;[rewrite(link_value _ _ _ _ _(proj1 HH));exact VH|rewrite(link_value _ _ _ _ _(proj1 LL));exact VL].
- rewrite N;unfold Y9t;destruct(bool_decide(Ykl s nodes i off=p))eqn:E;[|apply below_self].
apply bool_decide_spec in E;rewrite E;unfold sib,YcB4.
destruct(bool_decide _);[apply(below_child _ _ _ p true _ _ Internal eq_refl)|apply(below_child _ _ _ p false _ _ Internal eq_refl)];apply below_self.
Qed.
End Qaav.
Module Qaaw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou Qb3 Qnt Qlu Qlm QjY QaBs.
Import alignment.
Lemma Yd5o tab keys ns ord cap stride a:Yl5 tab ns ord cap ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n ns ->YB keys((cap+1)*stride)a ->~Yd0H tab ns ord cap a.
Proof.
intros(Floor&NR&OR)KF KN(L&H) [(off&Off&Eq)|[(i&off&B&Off&Eq)|(i&B&Eq)]];apply(f_equal w2n)in Eq.
- destruct Off as[->|[->| ->]];rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia.
- assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(Yri ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of in Eq;lia.
- rewrite(YMW ord i cap OR B)in Eq;lia.
Qed.
Theorem Yd5p {F}(s:state 64 F)tab ks ns ord root size pos stride lanes cap live tag leaf i q:let capbits:=n2w(size*8):word 64 in let addr:=Qlm.slot_address ks i stride in
YCR s tab ns ord root(n2w size)pos cap live tag ->YdI s tab ks ns ord pos size stride cap ->aligned 3 ks ->stride=8*lanes ->0<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->w2n i<=cap ->w2n q<w2n capbits ->YcU(set_memory(YHO(memory s)tab leaf)s)addr q=YcU s addr q.
Proof.
intros bits addr T Layout Ak Step Pos L Tag I Q.
destruct Layout as(R&KF&KN&Pc&Small&_).
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Yblm ks i size stride lanes cap Ak Step Small I Fit)as(_&Cells).
assert(A:addr=(ks+i*n2w stride)%w).
{ unfold addr,Qlm.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Q;rewrite w2n_n2w in Q;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
assert(Same:forall a,Ycz addr size a ->YHO(memory s)tab leaf a=memory s a).
{ intros a K;apply(Yd0L s tab ns ord root(n2w size)pos cap live tag leaf(YiE a(memory s a))T L Tag Pos);[|reflexivity].
intros x Eq Z;change(x=a)in Eq;subst x;eapply(Yd5o tab ks ns ord cap stride a R KF KN);[apply Cells;now rewrite<-A|exact Z]. }
unfold YcU,Yhv,mem_load_byte;cbn[memory be memaddrs set_memory];rewrite Same;[reflexivity|exists(w2n q/8);auto].
Qed.
End Qaaw.
Module QIE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou Qb3 Qnt Qlu Qlm QjY QaBs.
Import alignment.
Import Q58 Qaat Qaav Qaaw QXt Qs1 QaZp QaZk QaZd QaZg QKb QSH QdO QcQ Ql7.
Definition Yrl {F}(s:state 64 F)r pos next live tag slots root:=let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
YdI s tab ks ns ord pos size stride cap/\Ydh s tab(YrQ slots)next cap stride/\
Yvf s tab ns next live slots/\YtN pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\
Yx7 s tab ns ord root(n2w size)pos cap live tag/\
YKo s ns live tag(fun i=>Qlm.slot_address ks i stride)(n2w(size*8)) /\
YPd s ns live tag(fun i=>Qlm.slot_address ks i stride)(n2w(size*8)).
Theorem Yd5q {F}(s:state 64 F)r pos next live tag slots root leaf:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in
let after:=set_memory(YHO(memory s)tab leaf)s in let p:=YfW(memory s)ns leaf 0 in
aligned 3(array_keys a) ->1<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->leaf<>root ->Yrl s r pos next live tag slots root ->Yrl after r(pos-n2w 1)%w next(YUQ live p leaf)tag(leaf::p::slots)(Yaa(memory after)tab 56).
Proof.
intros a ns tab size after p Ak Count L Tag Ne(Layout&Head&Pool&Bal&Nx&Bound&Linked&Part&Pref).
set(ks:=array_keys a);set(ord:=array_order a);set(cap:=YcX a);set(stride:=table_stride r).
change(YdI s tab ks ns ord pos size stride cap)in Layout.
pose proof Layout as(R&KF&KN&C&Width&Len&Str&Keys&Nodes&OldCount&Ord).
pose proof Linked as(Index&Parents&Entries).
assert(Pos:0<w2n pos)by lia.
pose proof(Yd25 s tab ns ord root(n2w size)pos cap live tag leaf Linked Pos L Tag Ne)as Tree.
pose proof(Yd5j s tab ns ord root(n2w size)pos cap live tag leaf Index Parents Entries Pos L Tag Ne next slots Pool ltac:(change(w2n next<=cap+1);change(0<w2n next<=cap)in Nx;lia)Bound)as Free.
fold p after in Free,Tree.
assert(Pred:w2n(pos-n2w 1)%w=w2n pos-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);reflexivity).
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off v ->Yan after tab off v).
{ intros off v O A B D[Dom Word];split;[exact Dom|unfold Yj;change(YHO(memory s)tab leaf(tab+n2w off)%w=panSem.Word v);rewrite(Yd20 s tab ns ord root(n2w size)pos cap live tag leaf off Index L Tag Pos O A B D);exact Word]. }
assert(Cnt:Yan after tab 24(pos-n2w 1)%w)by(exact(proj1(proj2(proj2(proj2(proj1 Tree)))))).
split.
- change(YdI after tab ks ns ord(pos-n2w 1)%w size stride cap).
unfold YdI;repeat first[assumption|solve[lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
- split.
+intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact(proj1 Free)|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply Head;auto 8]].
+split;[exact Free|split].
*unfold YtN in Bal|-*;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;rewrite Pred.
assert(E':(w2n pos-1=?0)=false)by(apply N.eqb_neq;lia);rewrite E';change(w2n next=2*(w2n pos-1)+N.of_nat(S(S(length slots))));rewrite !Nat2N.inj_succ;lia.
*split;[exact Nx|split;[intros i V;exact(Bound i(proj1 V))|split;[exact Tree|]]].
set(stored:=fun i=>Qlm.slot_address ks i stride)in*.
change(YKo s ns live tag stored(n2w(size*8)))in Part.
change(YPd s ns live tag stored(n2w(size*8)))in Pref.
change(YKo after ns(YUQ live p leaf)tag stored(n2w(size*8)) /\YPd after ns(YUQ live p leaf)tag stored(n2w(size*8))).
replace(n2w(size*8):word 64)with((n2w size*n2w 8)%w:word 64)in Part,Pref|-*by(apply word_mul_n2w).
apply(Yd5n s tab ns ord root(n2w size)pos cap live tag leaf stored Linked Pos L Tag Ne);[|exact Part|exact Pref].
intros i q V _ Short;apply(Yd5p s tab ks ns ord root size pos stride(table_lanes r)cap live tag leaf i q Index Layout Ak eq_refl Pos L Tag).
-- pose proof(Bound i(proj1 V));change(0<w2n next<=cap)in Nx;lia.
-- rewrite<-word_mul_n2w;exact Short.
Qed.
End QIE.
Module QWT.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ.
Theorem Yd5r {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord(n2w 0)size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next(fun _=>False)(i::rest) ->YtN(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\YdI t tab ks ns ord(n2w 1)size stride cap/\
Ydh t tab(YrQ rest)next cap stride/\Yvf t tab ns next(fun j=>j=i)rest/\YtN(n2w 1)next rest/\
YkP t ns i 24(n2w(size*8)) /\memory t(Yfq ord(n2w 0))=Word i/\Yft t ns i 16(n2w 0) /\Yft t ns i 0(n2w 0).
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head(Free&ND&All&Link&Tail)Balance Max M T V Run.
inversion All as[|? ? [Ix _]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Keys&Ns&Count&Ord).
pose proof(Yd08 _ _ _ _ R)as Sep;pose proof R as(Floor&NR&OR).
assert(Access:memaddrs s(YbQ ns i(n2w 0))).
{ rewrite(proj2 M);apply Y7A.
- rewrite(Yri ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));lia.
- rewrite(Yri ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n Yz)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(YbQ ns i(n2w 0))mod 8=0).
rewrite(Yri ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n i*32+0)with(w2n ns+(w2n i*4)*8)by lia;rewrite N.Div0.mod_add;exact Align. }
assert(L:YkP s ns i 0(YrQ rest))by(exact(conj Link Access)).
assert(B:w2n i<=cap)by lia;assert(Zero:w2n(n2w 0:word 64)<cap)by(change(0<cap);lia).
destruct(Yd5a s t tab i(YrQ rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Id&G&H&Lay).
destruct(Yd5b s t tab i(YrQ rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Tag&Cell&Back&_&Keep).
pose proof(Yd5Z s t tab i(YrQ rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as Parent.
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|split]]]].
- split;[apply H;left;reflexivity|split;[exact Unique|split]].
+rewrite Forall_forall in Others|-*;intros j J;split;[exact(proj1(Others j J))|intro E;subst j;contradiction].
+apply(YcTY s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB.
apply Keep.
*rewrite(Yri ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl);lia.
*intros(off&Off&Eq);assert(Small:off<32)by(destruct Off as[<-|[<-|[<-|[<-|[]]]]];lia);apply(YbXi ns ord cap j i 0 off NR ltac:(lia)B ltac:(reflexivity)Small)in Eq;destruct Eq as[Eq _];subst j;contradiction.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(Yri ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl),(YMW ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
*intro Eq;exact(Yzd tab ns cap j(n2w 0)24 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
*intro Eq;exact(Yzd tab ns cap j(n2w 0)72 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- split;[|exact(conj Tag(conj Cell(conj Back Parent)))];unfold YtN in Balance|-*.
change(w2n next=1+N.of_nat(S(length rest)))in Balance;change(w2n next=2+N.of_nat(length rest));rewrite Nat2N.inj_succ in Balance;lia.
Qed.
End QWT.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qx4 Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZd QaZh QaZi QaZj QaZf QaZk QaZg QaZl QaZm QaZn QTp Qs1 QUi QK3 Qaau QKb Q58 QaBs Qlu QaZo QXt.
Lemma Yd5s {F}(s:state 64 F)ns root bits live tag:Yq8 s ns bits live tag ->journal_parent_links(memory s)ns root bits live tag ->tag root=bits ->forall i,live i ->i=root.
Proof.
intros Ord Links Terminal;destruct Links as[Nz Root Children Dist Parent].
intros i;remember(w2n(tag i))as rank eqn:Size;revert i Size;induction rank as[n IH]using(well_founded_induction N.lt_wf_0).
intros i E Alive;destruct(classical_dec(i=root))as[Eq|Different];[exact Eq|].
destruct(Parent i Alive Different)as(P&Int&Edge);set(p:=YfW(memory s)ns i 0)in P,Int,Edge.
destruct(proj2(proj2(Ord p P))Int)as(l&h&LL&HH&VL&VH&SL&SH).
rewrite(Y2a _ _ _ _ _ LL),(Y2a _ _ _ _ _ HH)in Edge.
assert(Lt:w2n(tag p)<n)by(destruct Edge as[<-|<-];lia).
pose proof(IH _ Lt p eq_refl P)as Eq;rewrite Eq,Terminal in Int;contradiction.
Qed.
Lemma Yd5t {F}(s:state 64 F)tab ns ord root bytes pos cap live tag:Yx7 s tab ns ord root bytes pos cap live tag ->1<w2n pos ->tag root<>(bytes*n2w 8)%w.
Proof.
intros((Ranges&Count&Len&Pos&Nodes&Order&Root& (Tree&_) &_) &Parents&Entries)Many Terminal.
pose proof(Yd5s s ns root _ live tag Tree Parents Terminal)as Unique.
destruct(Entries(n2w 0)ltac:(change(0<w2n pos);lia))as(a&_&La&_&A).
destruct(Entries(n2w 1)ltac:(change(1<w2n pos);lia))as(b&_&Lb&_&B).
rewrite(Unique a La)in A;rewrite(Unique b Lb),A in B;discriminate.
Qed.
End Qaax.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ.
Definition Yd5u {F}(s:state 64 F)r:=let arr:=table_arrays_at r in let tab:=Yx r in let ns:=array_nodes arr in let size:=Yau r in let stride:=table_stride r in let cap:=YcX arr in
exists root next slots,YdI s tab(array_keys arr)ns(array_order arr)(n2w 1)size stride cap/\
Ydh s tab(YrQ slots)next cap stride/\ Yvf s tab ns next(fun i=>i=root)slots/\
YtN(n2w 1)next slots/\0<w2n root<w2n next/\w2n next<=cap/\Yan s tab 56 root/\
Yq8 s ns(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) /\Yft s ns root 16(n2w 0).
Lemma Yd5v {F}(s t:state 64 F)r hp:Ybd s hp r ->Yd5u s r ->code s=Yh ->Ya s(strlit "t")(Yx r) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&_) (root&next&slots&Layout&Head&Pool&Bal&R&Lim&Root&Tree&Back)C T Run.
exact(proj1(YcTn s t hp(Yx r)(table_arrays_at r)(Yau r)(table_stride r)root next slots Min Ak An Ao End Layout Head Pool Bal R Lim Root Tree Back C T Run)).
Qed.
Import QaQ QaL QhU Qaar Qbh Qap Qak Qas.
End Qaay.
Module Qaaz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qx4 Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZd QaZh QaZi QaZj QaZf QaZk QaZg QaZl QaZm QaZn QTp Qs1 QUi QK3 Qaau QKb Q58 QaBs Qlu QaZo QXt.
Lemma Yd5w {F}(s:state 64 F)tab nodes next(live:word 64->Prop)slots:Yvf s tab nodes next live slots ->YtN(n2w 1)next slots ->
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
unfold YtN in Bal;change(w2n next=2+N.of_nat(length slots))in Bal;lia.
Qed.
End Qaaz.
Module QCD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou Qb3 Qnt Qlu Qlm QjY QaBs.
Import alignment.
Import Q58 Qaat Qaav Qaaw QXt Qs1 QaZp QaZk QaZd QaZg QKb QSH QdO QcQ Ql7 QUi QIE Qaax.
Lemma YJC {F}(s t:state 64 F)r pos next live tag slots root:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yrl s r pos next live tag slots root ->Yrl t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree&Part&Pref).
pose proof(Yd5h s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|split;[exact Tree|exact(conj Part Pref)]]]]]]].
Qed.
Theorem Yd5x {F}(s t:state 64 F)r pos next live tag slots root:let tab:=Yx r in let ns:=array_nodes(table_arrays_at r)in let size:=Yau r in
aligned 3(array_keys(table_arrays_at r)) ->1<w2n pos ->Yrl s r pos next live tag slots root ->code s=Yh ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists leaf,live leaf/\tag leaf=(n2w size*n2w 8)%w/\leaf<>root/\
let p:=YfW(memory s)ns leaf 0 in
Yrl t r(pos-n2w 1)%w next(YUQ live p leaf)tag(leaf::p::slots)(Yaa(memory t)tab 56).
Proof.
intros tab ns size Ak Many Rep C T Run;pose proof Rep as(_&_&_&_&_&_&Linked&_).
pose proof Linked as(Index&_).
destruct(Yd0Q s t tab ns _ root(n2w size)pos _ live tag Index C T Run)as(leaf&L&Tag&_&M).
assert(D:leaf<>root)by(intro E;apply(Yd5t _ _ _ _ _ _ _ _ _ _ Linked Many);now rewrite<-E).
exists leaf;split;[exact L|split;[exact Tag|split;[exact D|]]].
pose proof(Yd5q s r pos next live tag slots root leaf Ak Many L Tag D Rep)as Post.
set(after:=set_memory(YHO(memory s)tab leaf)s).
rewrite M;apply(YJC after t);[exact M|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact Post].
Qed.
Lemma Yd5y {F}(s:state 64 F)r hp pos next live tag slots root:let a:=table_arrays_at r in 1<=array_half a ->aligned 3(array_keys a) ->aligned 3(array_nodes a) ->aligned 3(array_order a) ->w2n(array_order a)+(YcX a+1)*8<=w2n hp ->0<w2n pos ->Yrl s r pos next live tag slots root ->YYI s hp(Yx r)(Yau r)(table_stride r)a.
Proof.
intros a Min Ak An Ao End Pos(Layout&Head&Pool&Bal&Nx&Bound& (Index&_) &Part&Pref).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists pos,next,live,slots;split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|right;split;[exact Pos|exists root,tag;exact(conj Index(conj Part Pref))]]]]]]].
Qed.
End QCD.
Module Qo0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou Qb3 Qnt Qlu Qlm QjY QaBs.
Import alignment.
Import Q58 Qaat Qaav Qaaw QXt Qs1 QaZp QaZk QaZd QaZg QKb QSH QdO QcQ Ql7 QUi QIE Qaax QaJV Qaay Qaaz QCD QTa.
Lemma Yd5z {F}(s:state 64 F)r next live tag slots root:Yrl s r(n2w 1)next live tag slots root ->Yd5u s r.
Proof.
intros(Layout&Head&Pool&Bal&Nx&Bound& (Index&Links&Entries) &Part&Pref).
pose proof Index as(Ranges&P&Len&Count&Ns&O&Root& (Ord&Live&_) &Last).
pose proof(Yd5w s _ _ _ _ _ Pool Bal Bound)as Single.
destruct(Entries(n2w 0)ltac:(reflexivity))as(i&Cell&I&Bits&Back).
pose proof(Single i root I Live)as Eq;subst i.
exists root,next,slots;split;[exact Layout|split;[exact Head|split]].
- destruct Pool as(H&U&Valid&L);split;[exact H|split;[exact U|split;[|exact L]]].
eapply Forall_impl;[|exact Valid];intros i[B D];split;[exact B|intros ->;contradiction].
- split;[exact Bal|split;[exact(Bound root Live)|split;[exact(proj2 Nx)|split;[exact Root|split]]]].
+intros i ->;destruct(Ord root Live)as(Tag&_);rewrite Bits in Tag;split;[exact Tag|split;[lia|tauto]].
+unfold Yft;rewrite(loaded_word _ _);f_equal;exact Back.
Qed.
Definition YCU {F}(s:state 64 F)r:=Yd7 s(Yx r) \/exists pos next live tag slots root,0<w2n pos/\Yrl s r pos next live tag slots root.
Theorem Yd60 {F}(s t:state 64 F)hp r ret:Ybd s hp r ->YCU s r ->code s=Yh ->Ya s(strlit "t")(Yx r) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r) /\YCU t r.
Proof.
intros Ready Shape C T Run;destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(YaXt s t ret C Run Miss)as Eq.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)Eq).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct Ready as(Base&Width&Wide&Rep);split.
- apply(YlA s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte);intros;now rewrite Mem.
- destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Rep')].
+left;unfold Yd7,Yj in*;now rewrite Mem.
+right;exists pos,next,live,tag,slots,root;split;[exact P|exact(YJC s t _ _ _ _ _ _ _ Mem Dom Byte Rep')]. }
subst ret;destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Rep)].
{ pose proof(YcAi s t _ _ C T Empty Run);discriminate. }
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite<-(n2w_w2n pos),One;reflexivity);subst pos.
pose proof(Yd5z s r next live tag slots root Rep)as Single;split;[exact(Yd5v s t r hp Ready Single C T Run)|left].
destruct Single as(i&frontier&free&Layout&Head&Pool&Bal&I&Limit&Root&Order&Back).
destruct Layout as(Ranges&_&_&_&_&Len&_&_&Nodes&Count&_).
exact(proj2(proj1(proj2(YcTi s t _ _ i _(YcX(table_arrays_at r))frontier free Pool Bal I ltac:(lia) (Yd08 _ _ _ _ Ranges)C T Len Nodes Root Count Order Back Run)))).
- destruct Ready as(_&_&_&Min&Ak&An&Ao&End&_).
destruct(Yd5x s t r pos next live tag slots root Ak ltac:(lia)Rep C T Run)as(i&L&Tag&D&Post).
assert(Pred:0<w2n(pos-n2w 1)%w)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);change(0<w2n pos-1);lia).
split;[eapply Yd5y;[exact Min|exact Ak|exact An|exact Ao|exact End|exact Pred|exact Post]|right;do 6 eexists;exact(conj Pred Post)].
Qed.
End Qo0.
Module Qab0.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 QgH QaA Qa9 QcQ Qo0 Qaay QIE QCD Qaa6 Q58 QaBs QaQ QTB QaCI QaCJ Qs6 QeW Qa3 Qg8 Qfh QaJq QaCH QXt QaZk QaZg QTp QKb Qdy QjQ Qjl QSs.
Lemma Yd61 {F}(s:state 64 F)r idx next slots:let a:=table_arrays_at r in let tab:=Yx r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
0<w2n idx<w2n next ->w2n next<=cap ->YdI s tab keys nodes order(n2w 1)size stride cap ->Ydh s tab(YrQ slots)next cap stride ->Yvf s tab nodes next(fun i=>i=idx)slots ->YtN(n2w 1)next slots ->Yan s tab 56 idx ->Yq8 s nodes(n2w(size*8))(fun i=>i=idx)(fun _=>n2w(size*8)) ->memory s(Yfq order(n2w 0))=Word idx ->Yft s nodes idx 16(n2w 0) ->Yft s nodes idx 0(n2w 0) ->Yrl s r(n2w 1)next(fun i=>i=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap B Max Layout Head Pool Bal Root Tree Entry Back Parent.
split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[change(0<w2n next<=cap);lia|split;[intros i ->;exact B|]]]]]].
split;[|split;[apply YbbN|apply YbbO]].
change(Yx7 s tab nodes order idx(n2w size)(n2w 1)cap(fun j=>j=idx)(fun _=>n2w(size*8))).
destruct Layout as(R&_&_&P&_&Len&_&_&Ns&Count&Ord).
split.
- split;[exact R|split;[exact P|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
+split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;change(w2n idx<=cap);lia|]]].
intros i ->_;split;[unfold Ykl,Yft in*;rewrite Back;apply N.le_0_l|contradiction].
+intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite<-(n2w_w2n j),E;exists idx;auto.
- rewrite word_mul_n2w;split.
+constructor;[intros i ->Eq;rewrite Eq in B;change(0<0<w2n next)in B;lia|unfold YfW,Yft in*;rewrite Parent;reflexivity|intros i off Alive Int;contradiction|intros i Alive Int;contradiction|intros i ->D;contradiction].
+intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite<-(n2w_w2n j),E.
exists idx;split;[exact Entry|split;[reflexivity|split;[reflexivity|unfold YfW,Yft in*;rewrite Back;reflexivity]]].
Qed.
End Qab0.
Module QWU.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 QgH QaA Qa9 QcQ Qo0 Qaay QIE QCD Qaa6 Q58 QaBs QaQ QTB QaCI QaCJ Qs6 QeW Qa3 Qg8 Qfh QaJq QaCH QXt QaZk QaZg QTp QKb Qdy QjQ Qjl QSs Qab0 QQL Qk0.
Theorem Yd62 {F}(s t:state 64 F)r idx next slots ret:let a:=table_arrays_at r in let tab:=Yx r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
0<w2n idx<w2n next ->w2n next<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->YdI s tab keys nodes order(n2w 1)size stride cap ->Ydh s tab(YrQ slots)next cap stride ->Yvf s tab nodes next(fun j=>j=idx)slots ->YtN(n2w 1)next slots ->YkP s nodes idx 24(n2w(size*8)) ->memory s(Yfq order(n2w 0))=Word idx ->Yft s nodes idx 16(n2w 0) ->Yft s nodes idx 0(n2w 0) ->evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yrl t r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap Inside Max T I Layout Head Pool Bal Tag Entry Back Parent Run.
assert(Ix:w2n idx<=cap)by lia;set(pos:=n2w 0:word 64);assert(P:w2n pos<=cap)by apply N.le_0_l.
pose proof(Yd2S s t tab nodes order cap idx ret(proj1 Layout)Ix T I Parent Run)as Parent'.
destruct Layout as(R&KL&KR&PC&Width&L&S&K&N&C&O).
destruct(YbWR s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)as(ns&ord&capacity&_&_&_&_&_&NewN&NewO&Root&Order&Tree).
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbK _ _ _(Var Local(strlit "nl"))_ _(Ybe _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yj;rewrite Other;[exact Old|]].
intro Eq;apply Yds in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yan u tab 40 ns)in NewN;change(Yan u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as<-;injection EO as<-.
split;[exact(proj2(Ybl _ _ _ _ Put))|].
apply(YJC u(empty_locals u)r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx eq_refl eq_refl eq_refl).
apply(Yd61 u r idx next slots Inside Max).
- change(YdI u tab keys nodes order(n2w 1)size stride cap);unfold YdI;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- destruct Pool as(H&Unique&All&Links);split;[eapply Keep;[reflexivity|discriminate|exact H]|split;[exact Unique|split;[exact All|]]].
apply(YcTY s u nodes slots Links);intros j J;rewrite Forall_forall in All;pose proof(proj1(All j J))as JB;apply Other;intro Eq;exact(Yzd tab nodes cap j(n2w 0)56(Yd08 _ _ _ _ R)ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- exact Bal.
- exact Root.
- exact Tree.
- exact Order.
- unfold Yft;rewrite Other;[exact Back|intro Eq;exact(Yzd tab nodes cap idx(n2w 16)56(Yd08 _ _ _ _ R)Ix eq_refl eq_refl(eq_sym Eq))].
- exact Parent'.
Qed.
End QWU.
Module QXl.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi.
Theorem Yd63 {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord(n2w 0)size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next(fun _=>False)(i::rest) ->YtN(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yrl t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PoolEn:Yvf entry tab ns next(fun _=>False)(i::rest))by(exact(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd5r entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yvf pre tab ns next(fun j=>j=i)rest)by(exact(Yd5h z pre _ _ _ _ _ eq_refl eq_refl New)).
destruct(Yd62 pre u r i next rest ret Inside Max(Yat s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Lay H PoolPre B Tag Cell Back Parent Tail)as(Glob&Linked).
split;[change(globals u=globals s);rewrite Glob;exact G|eapply(YJC u);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QXl.
Module QXx.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW.
Theorem Yd64 {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord(n2w 0)size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next(fun _=>False)(i::rest) ->YtN(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yrl t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Yms=Some(ValWord(n2w 1)))by(cbn[Yms eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Yms YrL panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrL,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydh st0 tab i next cap stride)by(unfold Ydh,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdI st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdI z tab ks ns ord(n2w 0)size stride cap);unfold YdI,Yan,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yvf st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd5h s st0 _ _ _ _ _ Mem Dom Pool)).
destruct(Yd63 st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YQ _ entry _ _ Call M)T0 V0 R)as(Globals&Linked).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|apply(YJC fin);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QXx.
Module QXu.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 QKb QgH QaA Qa9 QcQ Qo0 Qaay QIE QCD Qaa6 Q58 QaBs QaQ QTB QaCI QaCJ Qs6 QeW Qa3 Qg8 Qfh.
Theorem Yd65 {F}(s t:state 64 F)r hp value ret:let tab:=Yx r in let a:=table_arrays_at r in let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
YYS s hp tab size stride a ->Yd7 s tab ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yrl t r(n2w 1)(n2w 2)(fun i=>i=n2w 1)(fun _=>n2w(size*8))[](n2w 1).
Proof.
intros tab a size stride cap(Min&_&_&_&_&Shape)Empty M T V Run.
assert(Cap:2<=cap)by(unfold cap,YcX;lia).
assert(LayHead:YdI s tab(array_keys a)(array_nodes a)(array_order a)(n2w 0)size stride cap/\Ydh s tab(n2w 0)(n2w 1)cap stride).
{ destruct Shape as[(L&H&_)|(pos&next& (_&root&live&tag& (Index&_) &Bound) &_)];[exact(conj L H)|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd7 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
destruct LayHead as(Layout&Head).
destruct(YbWi s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as(G&Ready).
pose proof(Yd2U s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as Parent.
split;[exact G|];pose proof Ready as(L&H&_).
split;[exact L|split;[exact H|split;[eapply YcTf;exact H|split;[reflexivity|split;[change(0<2<=cap);lia|split;[intros i ->;change(0<1<2);lia|]]]]]].
split;[exact(Yd2V t tab(array_keys a)(array_nodes a)(array_order a)size stride cap ltac:(lia)Ready Parent)|split;[apply YbbN|apply YbbO]].
Qed.
End QXu.
Module Qab1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMw QaZ QgQ Q42 QaaR QaaS QaaT QYh Qby QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QY Qae Qak QcS QpU QCL Qmf QeP QcJ Qap Qat QaE Qa0 QaJv QaJt Qr5 QaAl QQ6.
Definition Yd66(m:YyE)child ti ni:=w2n(Yaa m(Yaa m child ti)24)-w2n(Yaa m child ni).
Lemma Yd67 {F} tab bytes saved m:
@Yd3C F tab bytes m ->exists fuel n,rollback_pass_bound fuel(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n/\
N.of_nat n<=YbWO/\ N.of_nat n<=w2n(Yaa m tab 24)-w2n saved.
Proof.
intros Layout;destruct Layout as[Empty|(st&nodes&order&root&count&cap&live&tag& <- &Linked)].
- destruct(N.leb_spec(w2n(Yaa m tab 24))(w2n saved))as[Idle|Active].
+exists O,O;split;[cbn[rollback_pass_bound];assert((w2n(Yaa m tab 24)<=?w2n saved)=true)as A by(apply N.leb_le;exact Idle);rewrite A;reflexivity|cbn;lia].
+destruct(Yd3F(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved Empty)as(n&R&B).
exists 1%nat,n;split;[exact R|rewrite reflected_heap_node_limit;lia].
- assert(L:@Yd3C F tab bytes(memory st))by(right;exists st,nodes,order,root,count,cap,live,tag;auto).
destruct(Yd3E tab bytes saved(memory st)L)as(n&R&B).
eexists;exists n;split;[exact R|split;[|exact B]].
pose proof Linked as((Range&Pos&_& [_ Count] &_) &_);unfold Yaa,Yj in*;rewrite Count in B;change(N.of_nat n<=w2n count-w2n saved)in B.
pose proof(YbWP _ _ _ _ Range).
lia.
Qed.
End Qab1.
Module Qab2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU QaMw QG QJ QQ QaJv QaJt Qby QaJa Qr5.
Open Scope N_scope.
Import Qat QaE QaMx Qo0 QCD QIE QaaS Qab1 QcQ Qas Qa3 QaAl QcT QQ6 QY Qjl.
Lemma Yd68 {F}(s:state 64 F)r:YCU s r ->@Yd3C F(Yx r)(n2w(Yau r))(memory s).
Proof.
intros[Empty|(pos&next&live&tag&slots&root&P&_&_&_&_&_&_&Linked&_)].
- left;unfold Yaa,Yd7,Yj in*;rewrite Empty;reflexivity.
- right;exists s,(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),root,pos,(YcX(table_arrays_at r)),live,tag;auto.
Qed.
End Qab2.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou Qb3 Qnt Qlu Qlm QjY QaBs.
Import alignment.
Import Q58 Qaat Qaav Qaaw QXt Qs1 QaZp QaZk QaZd QaZg QKb QSH QdO QcQ QUi QIE Qaax QaJV Qaay Qaaz QCD QTa Qo0 Ql7 Qab2 QPK Qr5 Qou.
Definition YaP {F}(s:state 64 F)hp r:=Ybd s hp r/\YCU s r.
Lemma YhF {F}(s t:state 64 F)hp r:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YaP s hp r ->YaP t hp r.
Proof.
intros M D B((Base&Width&Wide&Rep) &L);split.
- split;[exact Base|split;[exact Width|split;[exact Wide|]]];apply(YlA s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl D B);intros;now rewrite M.
- destruct L as[Empty|(pos&next&live&tag&slots&root&Pos&Linked)];[left;unfold Yd7,Yj in*;now rewrite M|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(YJC s t _ _ _ _ _ _ _ M D B Linked)].
Qed.
Lemma Yib {F}(s t:state 64 F)hp r:Yl t=Yl s ->YaP s hp r ->YaP t hp r.
Proof. intro E;apply(YhF s t hp r(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). Qed.
Theorem Yd69 {F}(s t:state 64 F)hp r:mapped s ->Ya s(strlit "t")(Yx r) ->YaP s hp r ->evaluate(truncate_body,s)=(None,t) ->locals t=locals s/\YaP t hp r.
Proof.
intros M T Live Run;destruct(YaXx s t(proj1 M)Run)as(Loc&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
split;[exact Loc|];destruct(Yib s en hp r At Live)as(Ready&Links).
assert(Code:code en=Yh)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
destruct(Yd60 en last hp r ret Ready Links Code(Tab _ T)Del)as(Rep&Shape).
apply(Yib last t hp r End);split;[destruct Ready as(Base&Width&Wide&_);exact(conj Base(conj Width(conj Wide Rep)))|exact Shape].
Qed.
Theorem Yd6A {F}(s t:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "n")saved ->YaP s hp r ->truncate_reached s t ->mapped t/\Ya t(strlit "t")(Yx r) /\Ya t(strlit "n")saved/\YaP t hp r.
Proof.
intros M T N Live Reach;induction Reach as[|st u Path IH On Body];[auto|].
destruct IH as(Map&Tab&Cut&Row).
assert(Dec:YaP(dec_clock st)hp r)by(apply(Yib st _ hp r);[unfold Yl,dec_clock;destruct st;reflexivity|exact Row]).
destruct(Yd69(dec_clock st)u hp r Map Tab Dec Body)as(Loc&Kept).
split;[exact(YQ _ _ _ _ Body Map)|split;[unfold Ya;rewrite Loc;exact Tab|split;[unfold Ya;rewrite Loc;exact Cut|exact Kept]]].
Qed.
End Qcp.
Module QD0.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0.
Theorem Yd6B {F}(s t:state 64 F)hp r value ret:Ybd s hp r ->Yd7 s(Yx r) ->mapped s ->Ya s(strlit "t")(Yx r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YaP t hp r.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold Yd7 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
assert(Post:globals t=globals s/\exists frontier idx rest,Yrl t r(n2w 1)frontier(fun j=>j=idx)(fun _=>n2w(Yau r*8))rest idx).
{ destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YtN in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:YYS s hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(Yd65 s t r hp value ret Fresh Empty M T V Run)as(G&L);split;[exact G|do 3 eexists;exact L].
- assert(Pool':Yvf s(Yx r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(Yd64 s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(G&L);split;[exact G|do 3 eexists;exact L]. }
destruct Post as(G&frontier&idx&rest&L);split;[exact G|split].
- split;[exact Base|split;[exact Width|split;[exact Wide|eapply Yd5y;[exact Min|exact Ak|exact An|exact Ao|exact End| |exact L];reflexivity]]].
- right;do 6 eexists;split;[|exact L];reflexivity.
Qed.
End QD0.
Module QYN.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QaaE Qaa4.
Lemma Yd6C {F}(s:state 64 F)r pos next live tag root:let a:=table_arrays_at r in Yrl s r pos next live tag[]root ->Y3v s(Yx r)(array_keys a)(array_nodes a)(array_order a)(Yau r)(table_stride r)(YcX a)pos next.
Proof.
intros a(Lay&Head&Pool&Balance&Nx&Bound&Journal&Part&Prefix).
split;[exact(conj Lay Head)|exists root,live,tag;split;[exact(conj(conj(proj1 Journal)(conj Part Prefix))Journal)|exact Bound]].
Qed.
Lemma Yd6D {F}(s:state 64 F)r pos next:let a:=table_arrays_at r in
Y3v s(Yx r)(array_keys a)(array_nodes a)(array_order a)(Yau r)(table_stride r)(YcX a)pos next ->YtN pos next[] ->0<w2n next<=YcX a ->exists live tag root,Yrl s r pos next live tag[]root.
Proof.
intros a((Lay&Head) &root&live&tag& ((Index&Part&Prefix) &Journal) &Bounds)Balance Nx.
exists live,tag,root;split;[exact Lay|split;[exact Head|split;[apply(YcTf s _ _ _ _ _ live Head)|]]].
exact(conj Balance(conj Nx(conj Bounds(conj Journal(conj Part Prefix))))).
Qed.
End QYN.
Module Qp2.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QYN QaaE QaaI QaaJ Ql6 Qme.
Definition relocated_row r keys nodes order:=Build_table_instance(Yx r)(Yau r)(table_lanes r)
(Build_table_arrays keys nodes order(YcX(table_arrays_at r))).
Theorem Yd6E {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yx r in let cap:=YcX a in let size:=Yau r in
Ybd s hp r ->0<w2n pos ->Yrl s r pos frontier live tag[]root ->w2n frontier=cap ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YoU tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd6C s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YtN in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcX,a;lia).
destruct(Yd2u s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd6D t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split;[exact(conj Base(conj Width(conj Wide(Yd5y t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':YtN cnt next[])by(unfold YtN;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=YcX(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd6D t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd5y t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
End Qp2.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QaB7 Qy5 Q3w QJC Qk0 Qx4 QgZ QTC.
Theorem Yd6F {F} (s t:state 64 F)tab next successor frontier size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab next frontier cap stride ->next<>n2w 0 ->YkP s nodes next 0 successor ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(Yfq order j)=memory s(Yfq order j)).
Proof.
intros M T V H NZ Link B P Lay Run;destruct(Yd5b s t tab next successor frontier size stride keys nodes order pos cap value ret M T V H NZ Link B P Lay Run)as(_&_&_&_&Keep).
pose proof(proj1 Lay)as R;pose proof R as(Lo&NR&OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(YbQ nodes i(n2w off)))by(rewrite(Yri nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YbXF tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k&In&Eq);apply D;exact(proj1(YbXi nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Yfq order j)=w2n order+w2n j*8)by exact(YMW _ _ _ OR J).
assert(A:w2n nodes<=w2n(Yfq order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+intros(k&In&Eq);apply(proj1(YbXF tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YMW _ pos _ OR ltac:(lia))in Eq;lia.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ QTC Qab3 QTQ Qaa0 QXt QaZu QaZk QaJq.
Theorem Yd6G {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag value ret:let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdI s tab keys nodes order pos size stride cap ->Yx7 s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab next frontier cap stride ->YkP s nodes next 0 successor ->
((successor=n2w 0/\ ni=frontier) \/ (successor=ni/\ exists tail,YkP s nodes ni 0 tail)) ->w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yx7 t tab nodes order(YpX p ni root)(n2w size)count cap(Ykb live ni next)(Ylo tag ni next d bits).
Proof.
intros count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head Link Mode B BI Dist IZ Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yd5a entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd5b entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd6F entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEd pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkP pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold Yft;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(Yx7 fin tab nodes order(YpX p ni root)(n2w size)count cap(Ykb live ni next)(Ylo tag ni next d bits)).
apply(Yd2E pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret(YYe pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(Yd27 s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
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
- change(w2n(Ykl z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold YfW;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold YfW,Yft in*;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt.
Definition YRz(frontier:word 64)(rest:list(word 64)):=match rest with[]=>frontier|j::_=>j end.
Definition YRP(frontier:word 64)(rest:list(word 64)):=match rest with[]=>(frontier+n2w 1)%w|_=>frontier end.
Lemma Yd6H {F}(s:state 64 F)r j:let a:=table_arrays_at r in let tab:=Yx r in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcX a in
mapped s ->sourceBase<=w2n tab ->aligned 3 ns ->Yl5 tab ns ord cap ->w2n j<=cap ->memaddrs s(YbQ ns j(n2w 0)).
Proof.
intros a tab ns ord cap M Low Align R B;pose proof(Yd08 _ _ _ _ R)as Sep;destruct R as(Floor&NR&OR).
rewrite(proj2 M);apply Y7A.
- rewrite(Yri ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);lia.
- rewrite(Yri ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n Yz)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(YbQ ns j(n2w 0))mod 8=0).
rewrite(Yri ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n j*32+0)with(w2n ns+(w2n j*4)*8)by lia;rewrite N.Div0.mod_add;exact Align.
Qed.
Theorem Yd6I {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yx7 t tab ns ord(YpX p ni root)(n2w size)(pos+n2w 1)%w cap(Ykb live ni i)(Ylo tag ni i d bits) /\
YtN(pos+n2w 1)%w(YRP frontier rest)(tl rest) /\w2n(YRP frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&_)Sub Path Cut M T D V N P Run.
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:Yl5 tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkP s ns i 0(YrQ rest))by(split;[exact Link|exact(Yd6H s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YtN in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrQ rest=n2w 0/\ni=frontier) \/ (YrQ rest=ni/\exists tail,YkP s ns ni 0 tail)) /\
w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YRz;split.
+right;split;[reflexivity|exists(YrQ rest);split;[exact JLink|exact(Yd6H s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
split;[exact(Yd6G s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrQ rest)frontier ni n p d live tag value ret Lay Linked Head L Mode ltac:(lia)IB Dist IZ Room Nz NotLive Dead Sub Path Cut M T D V N P Run)|].
assert(Inc:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
unfold YtN;rewrite Inc;assert(E:(w2n pos+1=?0)=false)by(apply N.eqb_neq;lia);rewrite E;destruct rest as[|j rest].
- change(w2n frontier=2*w2n pos+1)in Bal;unfold YRP;rewrite Yq by lia;unfold cap,YcX in*;cbn[tl length];lia.
- change(w2n frontier=2*w2n pos+N.of_nat(S(S(length rest))))in Bal;rewrite !Nat2N.inj_succ in Bal;change(w2n frontier=2*(w2n pos+1)+N.of_nat(length rest) /\w2n frontier<=cap);lia.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ Qab5 QaZz QaZy.
Theorem Yd6J {F}(s t:state 64 F)r pos next i rest live bit ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord pos size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next live(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\YdI t tab ks ns ord pos size stride cap/\
Ydh t tab(YrQ rest)next cap stride/\Yvf t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkP s ns i 0(YrQ rest))by(split;[exact Link|exact(Yd6H s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
destruct(Yd2D s t tab ns ord i(YrQ rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id&Mark&Fields&Old&Orders).
destruct(Yd2C s t tab ns i(YrQ rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_&_&Mem).
pose proof(Yd08 _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yj t tab off=if decide((tab+n2w off)%w=(tab+n2w 72)%w)then Word(YrQ rest)else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Mem,YTM;[reflexivity|].
intros(k&In&Eq);exact(Yzd tab ns cap i(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>72 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply Yds in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydh t tab(YrQ rest)next cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- split;[rewrite Dom;exact(proj1 Free)|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB&JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YcTY s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ Qab5 QaZz QaZy QaAo.
Lemma Yd6K {F}(s t:state 64 F)r pos next live bit ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
YdI s tab ks ns ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\YdI t tab ks ns ord pos size stride cap/\
Ydh t tab(n2w 0)(next+n2w 1)%w cap stride/\Yvf t tab ns(next+n2w 1)%w live[].
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
assert(U:YEd s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_&N&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbWZ s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id&Mem).
pose proof(Yd08 _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yj t tab off=if decide((tab+n2w off)%w=(tab+n2w 64)%w)then Word(next+n2w 1)%w else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Mem,YTM;[reflexivity|].
intros(k&In&Eq);exact(Yzd tab ns cap next(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>64 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply Yds in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydh t tab(n2w 0)(next+n2w 1)%w cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- apply Slot;[lia|discriminate|apply Head;auto].
- split;[rewrite Dom;exact(proj1(Head 64 next ltac:(auto)))|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[constructor|split;constructor]].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ Qab5 QaDw Q27 Q1a.
Theorem Yd6L {F}(s t:state 64 F)r count next live slots ni nl n p ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
YdI s tab ks ns ord count size stride cap ->Ydh s tab(YrQ slots)next cap stride ->Yvf s tab ns next live slots ->w2n next<=cap+1 ->live ni ->live nl ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->YdI t tab ks ns ord count size stride cap/\Ydh t tab(YrQ slots)next cap stride/\Yvf t tab ns next live slots.
Proof.
intros a tab ks ns ord size stride cap Layout Head(Free&ND&All&Links)Max Li Ll Ln Bi Bl Bn Bp T I L N P Run.
pose proof Layout as(R&KF&KN&Pos&W&Len&Str&Key&Ns&Count&Ord);pose proof R as(HR&NR&OR).
assert(Read:eval s(YeB 40)=Some(ValWord ns))by(exact(Ydj s tab 40 ns T(proj1 Ns)(proj2 Ns))).
pose proof(Yd08 _ _ _ _ R)as Sep.
assert(Slot:forall off w,off+8<=88 ->off<>56 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
assert(Dist:(tab+n2w off)%w<>(tab+n2w 56)%w)by(intro E;apply Yds in E;[lia|change(off<18446744073709551616);lia|reflexivity]).
assert(Away:QCg.YvI(tab+n2w off)%w ns((cap+1)*32))by(left;rewrite Yq by(pose proof(w2n_lt ns);lia);lia).
unfold Yj;rewrite(Ybji s t tab ns ord cap ni nl n p ret(tab+n2w off)%w R Dist Away Bi Bl Bn Bp T Read I L N P Run);exact V. }
assert(H:Ydh t tab(YrQ slots)next cap stride).
{ intros off v Case;apply Slot;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|exact(Head off v Case)]. }
split;[unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]].
split;[apply H;left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(YcTY s t ns slots Links);intros j J;rewrite Forall_forall in All;destruct(All j J)as(JB&Dead);assert(BJ:w2n j<=cap)by lia.
destruct(YbXp s t tab ns ni nl n p ret T Read I L N P Run(YbQ ns j(n2w 0)))as[Same|(v&Val&In)];[exact Same|exfalso].
assert(Hdr:(tab+n2w 56)%w<>YbQ ns j(n2w 0))by(exact(Yzd tab ns cap j(n2w 0)56 Sep BJ eq_refl eq_refl)).
unfold YP8 in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbQ _ ?i(n2w ?k)=_=>destruct(YbXi ns ord cap i j k 0 NR ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];first[discriminate EO|subst j;contradiction]end.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt Qab5 Qab6 Qab7.
Lemma Yd6M {F}(s:state 64 F)tab ns next live more slots:Yvf s tab ns next live slots ->(forall j,more j ->live j) ->Yvf s tab ns next more slots.
Proof. intros(H&U&All&Links)Sub;split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros j(B&Dead);split;[exact B|auto]. Qed.
Theorem Yd6N {F}(s t:state 64 F)r count frontier live nl rest d ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in let ni:=YRz frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord count size stride cap ->Ydh s tab(YrQ rest)frontier cap stride ->Yvf s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\YdI t tab ks ns ord count size stride cap/\
Ydh t tab(YrQ(tl rest))(YRP frontier rest)cap stride/\
Yvf t tab ns(YRP frontier rest)(Ykb live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni Low Al Layout Head Pool Max M T D Run;destruct rest as[|j tail].
- exact(Yd6K s t r count frontier(Ykb live ni nl)d ret Layout Head Max M T D Run).
- destruct(Yd6J s t r count frontier j tail(fun i=>live i \/i=nl)d ret Low Al Layout Head Pool Max M T D Run)as(Id&Lay&H&New).
split;[exact Id|split;[exact Lay|split;[exact H|]]];apply(Yd6M t tab ns frontier _ _ tail New).
unfold ni,YRz,Ykb;tauto.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt Qab5 Qab6 Qab7 QUi Qab8 Qab9.
Theorem Yd6O {F}(s t:state 64 F)r count frontier live nl rest n p d ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in let ni:=YRz frontier rest in let next:=YRP frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord count size stride cap ->Ydh s tab(YrQ rest)frontier cap stride ->Yvf s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->YdI t tab ks ns ord count size stride cap/\Ydh t tab(YrQ(tl rest))next cap stride/\
Yvf t tab ns next(Ykb live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6N entry z r count frontier live nl rest d id Low Al Layout Head(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yvf pre tab ns next(Ykb live ni nl)(tl rest))by(exact(Yd5h z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Z:Ykb live ni nl ni)by(right;left;reflexivity).
assert(Y:Ykb live ni nl nl)by(right;right;reflexivity).
assert(X:Ykb live ni nl n)by(left;exact Ln).
destruct(Yd6L pre fin r count next(Ykb live ni nl)(tl rest)ni nl n p ret Lay H PoolPre Max' Z Y X BI BL BN BP Tp Ip Lp Np Pp Tail)as(Lt&Ht&End).
split;[exact Lt|split;[exact Ht|exact(Yd5h fin(YcQ s fin(strlit "ni"))tab ns next(Ykb live ni nl)(tl rest)eq_refl eq_refl End)]].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ Qab5 Qab3.
Theorem Yd6P {F}(s t:state 64 F)r pos next i rest live value ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord pos size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next live(i::rest) ->w2n next<=cap ->w2n pos<cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\YdI t tab ks ns ord(pos+n2w 1)%w size stride cap/\
Ydh t tab(YrQ rest)next cap stride/\Yvf t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max Pos M T V Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkP s ns i 0(YrQ rest))by(split;[exact Link|exact(Yd6H s r i M Low Al(proj1 Layout)B)]).
destruct(Yd5a s t tab i(YrQ rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Id&G&H&Lay).
destruct(Yd6F s t tab i(YrQ rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Old&_).
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|]]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB&JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YcTY s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QUi QabA QabB Qab5.
Theorem Yd6Q {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->YdI t tab(array_keys a)ns ord(pos+n2w 1)%w size(table_stride r)cap/\
Ydh t tab(YrQ(tl rest))(YRP frontier rest)cap(table_stride r) /\
Yvf t tab ns(YRP frontier rest)(Ykb live ni i)(tl rest) /\
Yx7 t tab ns ord(YpX p ni root)(n2w size)(pos+n2w 1)%w cap(Ykb live ni i)(Ylo tag ni i d bits) /\
YtN(pos+n2w 1)%w(YRP frontier rest)(tl rest) /\w2n(YRP frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd6I s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YRz;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd6P entry z r pos frontier i rest live value id Low Al Lay Head(Yd5h s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yvf pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd5h z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YQ _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YRP frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YRP frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
destruct(Yd6O pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail)as(Lt&Ht&Pt).
split;[exact Lt|split;[exact Ht|split;[exact(Yd5h fin(YcQ s fin(strlit "nl"))tab ns(YRP frontier rest)(Ykb live ni i)(tl rest)eq_refl eq_refl Pt)|exact(conj Journal(conj Balance NewMax))]]].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QUi QabA QabB Qab5 QabC.
Lemma Yd6R {F}(s:state 64 F)r pos frontier live tag i rest root:let ni:=YRz frontier rest in let next:=YRP frontier rest in
Yrl s r pos frontier live tag(i::rest)root ->0<w2n next/\forall j,Ykb live ni i j ->0<w2n j<w2n next.
Proof.
intros ni next(Layout&Head&Pool&Bal&Nx&Bound&_).
destruct Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Tail];subst.
pose proof Layout as((_&_&Lim) &_);change(w2n Yz)with 2952790016 in Lim.
set(cap:=YcX(table_arrays_at r))in*.
assert(Fit:w2n frontier+1<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct rest as[|k tail].
- unfold next,YRP;rewrite Yq by exact Fit;unfold ni,YRz.
split;[lia|intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia]].
- inversion Tail as[|? ? [K _]Rem];subst;unfold next,YRP,ni,YRz;split;[lia|intros j[J|[->| ->]];auto].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QaB7 Qy5.
Import alignment.
Import QaC6 Q3w Q4Y Qlm QjY Qlu QPu.
Theorem Yd6S {F} (s t:state 64 F)tab next frontier size stride keys nodes order pos cap value key ret:Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab next frontier cap stride ->next<>n2w 0 ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall bit,w2n bit<size*8 ->YcU t(slot_address keys next stride)bit=YcU s key bit/\
forall old,old<>next ->w2n old<=cap ->YcU t(slot_address keys old stride)bit=YcU s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head NZ Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 next(or_introl eq_refl))as(Fd&Fv).
destruct(YbVy entry z tab next id eq_refl Fd Fv NZ Node)as(-> &Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yat;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 72)%w ->Yhv pre a=Yhv s a).
{ intros a Safe;change(Yhv z a=Yhv entry a);unfold Yhv,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom&_&End&_);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(Ybb0 pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp(YaS _ _ _)Kp SR Sep Vp(YYe _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Width Tail bit B)as(New&Prior).
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(YcU fin(slot_address keys next stride)bit=YcU s key bit);rewrite New;unfold YcU;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes)by nia.
change(YcU fin(slot_address keys old stride)bit=YcU s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold YcU;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply Ybaz;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 72)%w)in Eq;rewrite(Yq tab 72 ltac:(pose proof(w2n_lt keys);lia))in Eq;lia.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QPu QaCN QgZ Q3w Qy5 QRW QaB7 QaDl.
Theorem Yd6T {F} (s t:state 64 F)tab free next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab free next cap stride ->free<>n2w 0 ->w2n free<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n free*stride \/w2n keys+w2n free*stride+size<=w2n a) ->~YVh nodes free a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbVy entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YYe pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
intros a Away Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YbjM pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Away Out E D).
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 Qdi QaCR Qy3 Qx0 Q7N QaCU QfF QaCa QaCZ QabE Qab3 QabF QTC.
Theorem Yd6U {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->Ydh s tab nl frontier cap stride ->nl<>n2w 0 ->YkP s nodes nl 0 successor ->YI3 s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YS2 t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YzB by(pose proof(w2n_lt nodes);nia);unfold YzT,YbYz in Above;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj1(YbZ3 tab nodes order cap key size Ranges Above SR j J))as Where.
rewrite Eq,Yq in Where by(pose proof(w2n_lt keys);lia);destruct Ranges as(Floor&_);lia. }
pose proof(Yd6S s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run)as Copy.
destruct(Yd6F s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YI3 t nodes root bits cap live tag).
{ apply(Y0q s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ykl;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcU t(stored i)q=YcU s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbbR s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:YcU t key d=YcU s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZ3 tab nodes order cap key size Ranges Above SR j J)as(Loc& (Hdr&Node) &Ord).
unfold YcU;fold j;f_equal;apply(YbY5 _ _ _ _ _ Run).
apply(Yd6T s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
rewrite N.mul_add_distr_r,N.mul_1_l in Room;destruct Loc as[Ge|Le];[right|left];clear -Ge Room Prod Width||clear -Le Low;lia.
- intros(off&In&Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybav s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 QjY QaZy QaZz.
Definition Yd6V tab nodes cap cell:=YbY3 tab nodes cap cell/\cell<>(tab+n2w 72)%w.
Lemma Yd6W tab nodes order cap a:Yl5 tab nodes order cap ->w2n tab+88<=w2n a ->w2n a<w2n nodes ->Yd6V tab nodes cap(byte_align a).
Proof.
intros R Lo Hi;split;[exact(YbY4 _ _ _ _ _ R Lo Hi)|intro E;apply(f_equal w2n)in E].
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
rewrite Lane,(Yq tab 72 ltac:(pose proof(w2n_lt a);lia))in E;lia.
Qed.
Lemma Yd6X tab nodes order cap key size j:Yl5 tab nodes order cap ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->j<size ->Yd6V tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YbZ3 tab nodes order cap key size R S Fit j J)as(Loc&Away&_).
split;[exact Away|intro E;rewrite E,Yq in Loc by(destruct R as(Floor&_);pose proof(w2n_lt nodes);lia);destruct R as(Floor&_);lia].
Qed.
Lemma Yd6Y {F}(s t:state 64 F)tab nodes i successor cap bit ret:w2n i<=cap ->code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Yan s tab 72 i ->i<>n2w 0 ->YkP s nodes i 0 successor ->Yan s tab 40 nodes ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall a,Yd6V tab nodes cap(byte_align a) ->Yhv t a=Yhv s a.
Proof.
intros B Code T Bit Head NZ Link Ns Run a((_&Nodes) &No72).
destruct(Yd2C s t tab nodes i successor bit ret Code T Bit Head NZ Link Ns Run)as(_&_&Mem).
apply(YbY5 _ _ _ _ _ Run);rewrite Mem,YTM.
- destruct(decide _);congruence.
- intros(off&In&Eq);apply(Nodes i off B ltac:(cbn[List.In]in In;lia));exact Eq.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 QabH QaZy QaZz.
Theorem Yd6Z {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
YzI s tab ni size stride keys nodes order count cap ->YI8 s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YS2 s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->Yan s tab 72 ni ->YkP s nodes ni 0 successor ->code s=Yh ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->YuT t tab nodes order(YpX p ni root)size count cap(Ykb live ni nl)(Ylo tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbQ nodes ni(n2w off))).
{ intros off Test;destruct(Yd2C entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_&Dom&_);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yd2D entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:YzI pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbbW pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold Yft;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yft;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(Yd6Y entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcU pre(stored i)q=YcU s(stored i)q).
{ intros i q B Q;change(YcU pre)with(YcU z);unfold YcU;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YzB;pose proof(w2n_lt nodes);nia).
apply(Yd6W _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YzB by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ykl;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbbR s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybav pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YuT fin tab nodes order(YpX p ni root)size count cap(Ykb live ni nl)(Ylo tag ni nl d bits)stored).
apply(Ybc0 pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(YcU z key d=Some side);unfold YcU;rewrite Bytes;[exact Query|apply(Yd6X tab nodes order cap key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(YcU pre(stored nl)q=YcU pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 QaCc QabI.
Theorem Yd6a {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
YzI s tab ni size stride keys nodes order count cap ->YI8 s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YS2 s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->
(YEd s tab ni(n2w cap) \/(Yan s tab 72 ni/\exists successor,YkP s nodes ni 0 successor)) ->code s=Yh ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->YuT t tab nodes order(YpX p ni root)size count cap(Ykb live ni nl)(Ylo tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head&succ&Next)].
- exact(Ybc2 s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(Yd6Z s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n QaCc QaCM Qlm Qlu Q3d QKb QabG QabJ QTQ Qab3 QTC.
Theorem Yd6b {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab next frontier cap stride ->YkP s nodes next 0 successor ->
((successor=n2w 0/\ni=frontier) \/(successor=ni/\exists tail,YkP s nodes ni 0 tail)) ->w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->YuT t tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored.
Proof.
intros count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yd5a entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd5b entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd6F entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEd pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkP pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold Yft;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YI8 pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yd6U entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YuT fin tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored).
exact(Yd6a pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(YYe pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
End QabK.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QaCM Qab5 QabC QabD QabK QfF QaCd Qlu Qlm QaBs QaCh Qaa1 QYN.
Theorem Yd6c {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlm.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag[]root ->w2n frontier+2<=cap ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->YCv s ns bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YzT tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yrl t r(pos+n2w 1)%w((ni+n2w 1)%w)(Ykb live ni frontier)(Ylo tag ni frontier d bits)[](YpX p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yz)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YtN in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(YbcA s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd2G s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybc3 s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcTf t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YtN;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End QabL.
Module QabM.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QaCM Qab5 QabC QabD QabK QfF QaCd Qlu Qlm QaBs.
Theorem Yd6d {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let ni:=YRz frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlm.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->YCv s ns bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YzT tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yrl t r(pos+n2w 1)%w(YRP frontier rest)(Ykb live ni i)(Ylo tag ni i d bits)(tl rest)(YpX p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(Yd6Q s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT&HT&PoolT&LinkedT&BalanceT&MaxT).
destruct(Yd6R s r pos frontier live tag i rest root Row)as(NxT&BoundT).
destruct Row as(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&Part&Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:Yl5 tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkP s ns i 0(YrQ rest))by(split;[exact Link|exact(Yd6H s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YtN in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrQ rest=n2w 0/\ni=frontier) \/ (YrQ rest=ni/\exists tail,YkP s ns ni 0 tail)) /\
w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YRz;split.
+right;split;[reflexivity|exists(YrQ rest);split;[exact JLink|exact(Yd6H s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(Yd6b s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrQ rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&PT&ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
End QabM.
Module QXm.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QaCM Qab5 QabC QabD QabK QfF QaCd Qlu Qlm QaBs QabL QabM.
Definition Yd6e(frontier:word 64)(slots:list(word 64)):=hd frontier slots.
Definition Yd6f(frontier:word 64)(slots:list(word 64)):=match slots with[]=>(frontier+n2w 1)%w|_::rest=>YRz frontier rest end.
Definition Yd6g(frontier:word 64)(slots:list(word 64)):=match slots with[]=>((frontier+n2w 1)+n2w 1)%w|_::rest=>YRP frontier rest end.
Definition Yd6h(frontier:word 64)(slots:list(word 64))cap:=slots=[] ->w2n frontier+2<=cap.
Theorem Yd6i {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let i:=Yd6e frontier slots in let ni:=Yd6f frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlm.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag slots root ->Yd6h frontier slots cap ->live n ->insertion_parent live tag(Yli s ns)root d p n ->w2n d<w2n(tag n) ->YCv s ns bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YzT tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yrl t r(pos+n2w 1)%w(Yd6g frontier slots)(Ykb live ni i)(Ylo tag ni i d bits)(tl(tl slots))(YpX p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(Yd6c s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd6d s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QXm.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP Qac QAQ QOB QZv Q4I QaCd QaCM QKb QaBs Qlm Q3d.
Import alignment.
Import Parameters.
Import QXm QIE QabM Qab5 QCD Qas Qa3.
Theorem Yd6j {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcX a in let i:=Yd6e frontier slots in let ni:=Yd6f frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrl s r pos frontier live tag slots root ->Yd6h frontier slots cap ->YzT tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->exists p,Yrl t r(pos+n2w 1)%w(Yd6g frontier slots)(Ykb live ni i)(Ylo tag ni i d bits)(tl(tl slots))(YpX p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YKo s ns live tag stored(n2w(size*8)))in Parts;change(YPd s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaN s t YjH ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 ns T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCv s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yrl u r pos frontier live tag slots root).
{ apply(YJC s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YCv u ns bits live tag stored n leaf d side)by(change(YCv(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yli u ns)root d p n)by(change(insertion_parent live tag(Yli(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:YcU u key d=Some side)by(change(YcU(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->YcU u key q=YcU u(stored leaf)q)by(change(forall q,w2n q<w2n d ->YcU(Yl u)key q=YcU(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(Yd6i u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YJC fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End QabN.
Module QabO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QhW QaAy QaJU QcX Qok QaJd QMZ QaJb Qjl QaJe QaJf QaJg QaJi QaAw QaJh QaH Qef Qos QaAt QaO QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk Qk0 Qae QaZR QQL QjQ QgZ QZ QaZS QaZT QaP QYh QaJo QaJr QaZV QaZU QaZW Qbh QaI Qfh Qa3 Qas Qaq Qiv QCg Qx4 Qdi QY Qou Qb3 Qnt Qlu Qlm QjY QaBs.
Import alignment.
Import Q58 Qaat Qaav Qaaw QXt Qs1 QaZp QaZk QaZd QaZg QKb QSH QdO Ql7 QUi QIE Qaax QMB Qkt QaC8 QaC3 QaZt QaC2 Qdy Qa2z QTp QaA QcQ.
Theorem Yd6k {F}(s t:state 64 F)r pos next live tag slots root idx value ret:let size:=Yau r in let tab:=Yx r in let a:=table_arrays_at r in let nodes:=array_nodes a in let cap:=YcX a in
Yrl s r pos next live tag slots root ->live idx ->tag idx=n2w(size*8) ->Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(YQl,s)=(Some(panSem.Return ret),t) ->Yrl t r pos next live tag slots root/\YvQ(YD2 r)(memory s)(memory t).
Proof.
intros size tab a nodes cap(Layout&Head&Pool&Bal&Nx&Bound&Linked&Part&Pref)Li Leaf T I V Run.
set(ks:=array_keys a);set(ord:=array_order a);set(stride:=table_stride r).
change(YdI s tab ks nodes ord pos size stride cap)in Layout.
pose proof Layout as(Ranges&Low&Room&P&W&Len&Str&Keys&Ns&Count&Order).
assert(B:w2n idx<=cap)by(pose proof(Bound idx Li);change(0<w2n next<=cap)in Nx;lia).
pose proof(Ydj _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ybas _ _ _ _ _ _ Read I V Run)as(Dom&Mem).
assert(Sep:=Yd08 _ _ _ _ Ranges).
assert(Keep:forall off v,off<88 ->Yan s tab off v ->Yan t tab off v).
{ intros off v Fit(D&Cell);split;[now rewrite Dom|unfold Yj;rewrite Mem;[exact Cell|exact(Yzd tab nodes cap idx(n2w 8)off Sep B ltac:(reflexivity)Fit)]]. }
pose proof(Ybb2 s t tab ks nodes ord root size stride pos cap live tag idx value ret(conj(proj1 Linked)(conj Part Pref))Low Room W Li Leaf T I V Run)as(_&Part' &Pref').
pose proof(Yd26 s t tab nodes ord root(n2w size)pos cap live tag idx value ret Linked Li ltac:(rewrite word_mul_n2w;exact Leaf)T I V Run)as Tree.
split.
- split.
+change(YdI t tab ks nodes ord pos size stride cap);unfold YdI;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split;[apply Keep;[lia|assumption]|]|split;[assumption|]].
+split.
*intros off v Cases;apply Keep;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head _ _ Cases)].
*split.
-- destruct Pool as(H&U&A&Links);split;[apply Keep;[lia|exact H]|split;[exact U|split;[exact A|apply(YcTY s t nodes slots Links)]]].
intros j J;rewrite Forall_forall in A;pose proof(proj1(A j J))as Valid;apply Mem;apply(Yd5f nodes cap j idx 8(proj1(proj2 Sep)));[change(0<w2n next<=cap)in Nx;lia|exact B|left;reflexivity].
-- exact(conj Bal(conj Nx(conj Bound(conj Tree(conj Part' Pref'))))).
- intros addr Out;apply Mem;intros ->;apply Out;exists nodes,((cap+1)*32);split;[right;right;left;auto|].
unfold YB;rewrite(Yri nodes idx(n2w 8)cap(proj1(proj2 Sep))B ltac:(reflexivity));change(w2n(n2w 8:word 64))with 8;lia.
Qed.
End QabO.
Module QX4.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCe Q3d QabN QXm Qdy Qab5 QIE QabO QCD Qas Qa3.
Definition Yd6l {F}(s:state 64 F)r pos frontier live tag slots root:=Yrl s r pos frontier live tag slots root \/let i:=Yd6e frontier slots in let ni:=Yd6f frontier slots in exists p d,Yrl s r(pos+n2w 1)%w(Yd6g frontier slots)(Ykb live ni i)(Ylo tag ni i d(n2w(Yau r)*n2w 8)%w)(tl(tl slots))(YpX p ni root).
Theorem Yd6m {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrl s r pos frontier live tag slots root ->Yd6h frontier slots cap ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->Yd6l t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrl pre r pos frontier live tag slots root)by(exact(YJC s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd6k pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YJC fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrl pre r pos frontier live tag slots root)by(exact(YJC s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yd6j pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YJC fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
End QX4.
Module QX7.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QX4 QXm Qdy QIE Qab5 QCD Qas Qa3.
Lemma Yd6n {F}(s t:state 64 F)r pos frontier live tag slots root:Yl t=Yl s ->Yd6l s r pos frontier live tag slots root ->Yd6l t r pos frontier live tag slots root.
Proof.
intros Fr[Old|(p&d&New)].
- left;exact(YJC s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YJC s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
Qed.
Theorem Yd6o {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcX a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrl s r pos frontier live tag slots root ->Yd6h frontier slots cap ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YkF size ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd6l t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd6n last);[reflexivity|].
apply(Yd6m st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJC s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QX7.
Module QabP.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QabF QCg Qaq.
Theorem Yd6p {F}(s t:state 64 F)tab i next size stride ks ns ord pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab i next cap stride ->i<>n2w 0 ->w2n i<=cap ->w2n pos<cap ->YdI s tab ks ns ord pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Nz Ix P Layout Call base bytes cell(HT&KS&NS&OS) (Lo&Hi).
unfold YV in HT,KS,NS,OS;pose proof Layout as((HR&NR&OR) &KL&KR&Pos&Width&_).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
apply(Yd6T s t tab i next size stride ks ns ord pos cap value ret M T V Head Nz Ix P Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(Ybjg tab ns ord cap i cell(proj1 Layout)Ix);unfold YvI;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW ord pos cap OR ltac:(lia))in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QabP.
Module QabQ.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ Qab5 QaZz QaZy Qaq QaAo QCg.
Lemma Yd6q {F}(s t:state 64 F)r pos next bit ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
YdI s tab ks ns ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
assert(U:YEd s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_&N&End);change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbWZ s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id&Mem).
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi);unfold YV in HT,NS.
rewrite Mem,YTM.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H&_);pose proof(w2n_lt ns);lia);destruct R as(H&_);lia|reflexivity].
- apply(Ybjg tab ns ord cap next cell R B);unfold YvI;lia.
Qed.
Theorem Yd6r {F}(s t:state 64 F)r pos next i rest live bit ret:let a:=table_arrays_at r in let tab:=Yx r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau r in let stride:=table_stride r in let cap:=YcX a in
sourceBase<=w2n tab ->aligned 3 ns ->YdI s tab ks ns ord pos size stride cap ->Ydh s tab i next cap stride ->Yvf s tab ns next live(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,YnJ base bytes tab ks ns ord cap stride ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkP s ns i 0(YrQ rest))by(split;[exact Link|exact(Yd6H s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
destruct(Yd2D s t tab ns ord i(YrQ rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id&Mark&Fields&Old&Orders).
destruct(Yd2C s t tab ns i(YrQ rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_&_&Mem).
intros base bytes cell(HT&KS&NS&OS) (Lo&Hi);unfold YV in HT,NS.
rewrite Mem,YTM.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H&_);pose proof(w2n_lt ns);lia);destruct R as(H&_);lia|reflexivity].
- apply(Ybjg tab ns ord cap i cell R B);unfold YvI;lia.
Qed.
End QabQ.
