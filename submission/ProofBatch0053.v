From Candidate Require Import ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0022 ProofBatch0026 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0010 ProofBatch0020 ProofBatch0044 ProofBatch0045 ProofBatch0051 ProofBatch0041 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0017 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module QhG.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ Qay QaXe QaXw.
Theorem Ycuh input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists out hdr,reached QG.entry_call start Yoo out/\reached Yoo out(Yh guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals out) /\Ycz out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycsk input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&out&hdr&ws&Root&W&Visit&Next&Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(Ycug start en ws M Root W))]].
Qed.
End QhG.

Module Qho.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I Qav Qg3 QgR QgU Qea Qbr Qch Qfg QaXV Qcz Qai Qyu Qkh Qph QjW.
Theorem Ycui:Ycs2 Ycr6 Yoo Yy6.
Proof. unfold Ycr6;repeat first[apply Ycs5|apply Ycs3;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition Ycuj(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f[panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem Ycuk {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yoo s ->lower<=clock s ->Y8 s.
Proof. intros M B Prior Saved At Cut;eapply(YkR Ycuj start s Yoo lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qho.

Module QhJ.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah Qdo QnF Qgh.
Theorem Ycul input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists t hdr,reached QG.entry_call start Yy6 t/\reached Yy6 t(Yh guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals t) /\Ycz t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycuh input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Site&Next& (floor&Ptr&Low&High) &Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuk start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycui _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdO _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&_);destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
exists t,hdr;split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpB _(YsE _)_(YbJD _) (before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
apply(Yp6 s t hdr hdr Table(N.le_refl _)).
- rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 Qfg.block_pointer_after_init) (before_mark(Ykz "execute_block")Yoo,s)(proj1 Ms)eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr0 s last hp fp sp Ms P O Run);lia.
Qed.
End QhJ.

Module QaXx.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Qa7j Qdd Qa3B Qfu.

Import Qfl Qaw Qae QgT Qad QaCn Qbf QaEo Qlf QaO QaDh QaDj QaS Qdo QeS QnF Qgh QlA.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition YN8 k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition Ycum:=Yqa Ybca(strlit "lst_new").
Lemma Ycun {F} low:@Yso(YaJ low)F Ycum.
Proof. exact(@YCx _(YsE low)F Ybca(strlit "lst_new") (Ybcb low)). Qed.
Lemma Ycuo {F}k(s t:state 64 F)args pc ls sh ret low frame:
mapped s ->QJ.entry_call s(YN8 k)args pc ls sh ->YaJ low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaJ low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs&Args&L&Tick);rewrite(proj1 M)in L.
split.
- apply(Ycun low(YN8 k)ltac:(destruct k;vm_compute;reflexivity)vs pc ls sh L(dec_clock s)t ret M Floor Run).
- destruct Floor as(hp&Heap&Lo&Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+rewrite(Ybn2 _ _ _ _(dec_clock s)t ret L(proj1 M)Run);exact Held.
+destruct(Ybj1 ListHeader s args pc ls sh(proj1 M)Call)as(-> &cap&Cap).
exact(Ybid(set_locals ls(dec_clock s))t hp cap ret frame(proj1 M)Heap Hi Cap Run Below Held).
+destruct(Ybj1 HashTableHeader s args pc ls sh(proj1 M)Call)as(-> &key&cap&Key&Cap).
exact(Ybir(set_locals ls(dec_clock s))t hp key cap ret frame(proj1 M)Heap Hi Key Cap Run Below Held).
Qed.
End QaXx.

Module Qgt.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY QcS Qg7 QbK Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Qa7j Qdd Qa3B Qfu.

Import Qfl Qaw Qae QgT Qad QaCn Qbf.
Import QaXx QcE QaO QaS ProtectedGlobal Qa3.
Definition Ycup(low:N) (m:Yyy):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low;holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition YKr {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaJ(w2n bo+88)(globals s) /\Ycz s hdr.
Lemma Ycuq {F}k(s t:state 64 F)args pc ls sh ret:
code s=Yi ->QJ.entry_call s(YN8 k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C(vs&_&L&_)Run key K;rewrite C in L.
refine(Ybx key 4(YN8 k)_ vs pc ls sh L(set_locals ls(dec_clock s))t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma Ycur {F} k(s t:state 64 F)args pc ls sh ret hdr bo:
mapped s ->YKr s hdr bo ->QJ.entry_call s(YN8 k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YKr t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Call Run.
destruct(Ycuo k s t args pc ls sh ret(w2n bo+88) (Ycup(w2n bo+88)(memory s))M Call Floor ltac:(auto)ltac:(intros a A;reflexivity)Run)as(Ft&Mem).
pose proof(Ycuq k s t args pc ls sh ret(proj1 M)Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(Yp6 s t hdr hdr Tab(N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma Ycus {F}(s t:state 64 F)hdr bo off value:
mapped s ->YKr s hdr bo ->off<88 ->evaluate(Store(Yfn(strlit "bo")off)value,s)=(None,t) ->YKr t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Off Run;destruct Floor as(hp&H&End&Cap).
pose proof(proj2(Ybj _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold YaJ;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(Yp6 s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(YrW s t(Yfn(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(Ydx _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qgt.

Module Qhk.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt QbV Qg3.
Definition Ywl:=Yauk "bal_init" Yr4.
Definition Ycut(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YKr s hdr bo ->reached p s sysbody sys ->
exists t,reached p s Ywl t/\reached Ywl t sysbody sys/\YKr t hdr bo.
Lemma Ycuu:Ycut Ywl.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma Ycuv off value q:off<88 ->Ycut q ->Ycut(Seq(Store(Yfn(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system) (Store(Yfn(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo(YQ _ _ _ _ E M)(Ycus _ _ _ _ _ _ M Layout Small E)Tail)as(t&At&Rest)end.
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma Ycuw k key sh args q:YUQ(YN8 k)=true ->Ycut q ->
Ycut(DecCall key sh(YN8 k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Yfb _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Ycur k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YQ _ _ _ _ E M)as Map;lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t&At&Rest)end end.
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem Ycux:Ycut Yr4.
Proof. repeat first[apply Ycuu|apply Ycuv;[vm_compute;reflexivity|]|apply(Ycuw BlockAllocate);[reflexivity|]|apply(Ycuw BlockList);[reflexivity|]]. Qed.
End Qhk.

Module QaXy.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD.
Theorem Ycuy input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists en hdr,reached QG.entry_call start YiK en/\reached YiK en(Yh guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals en) /\Ycz en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycul input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next&T).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yn5 Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(YaT _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfb _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaXy.

Module QaXz.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE QbV QaXF QQt QaRR Qav Qcb.
Theorem Ycuz {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->w2n hdr<=w2n hp ->Ycz s hdr ->
evaluate(Ytp,s)=(None,a) ->evaluate(YpW,a)=(None,t) ->
let next:=Yab hp(n2w 88)in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next/\YaL t next fp sp/\YbI next fp sp/\Ycz t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YQ _ _ _ _ Alloc M)as Ma.
destruct(Ysj s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(Ycb8 s a(strlit "bo")88(proj1 M)Alloc)as Mem.
destruct(YbC _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y4L a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body)as(Globals&Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold YaL;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(Yp6 s(set_locals(locals a)mid)hdr hdr T(N.le_refl _)).
+change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+rewrite(proj2(YQ _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QaXz.

Module QhW.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaXy QaXz QbV QaXF Qho QLU Qcz Qai Qyu Qkh Qph QjW.
Theorem Ycv0 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists t hdr bo hp fp sp,reached QG.entry_call start Yr4 t/\reached Yr4 t(Yh guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaL t hp fp sp/\YbI hp fp sp/\Ycz t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycuy input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Ytp,_)=(None,_),B:evaluate(YpW,_)=(None,_) |- _=>destruct(Ycuz _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End QhW.

Module QaY0.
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
Import Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QrM QbQ QY QaH.

Import QaB Qak Qah QAK QfV Qub QcF QaQ Qd2 QcC Qaq.
Record field_allocation:= { field_spec:record_table;field_start:word 64;field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F)base(lo hi:word 64)plan:Prop:=
match plan with
|[]=>w2n lo<=w2n hi
|f::more=>w2n lo<=w2n(field_start f) /\YAq s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi/\allocated_fields s base(field_limit f)hi more end.
End QaY0.

Module QaY1.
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
Import QaB Qbd QT Qaw QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ycv1:prog 64:=Seq(Ybne "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma Ycv2 {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Ycv1,s)=(Some(panSem.Return ret),t) ->
let stop:=Yab hp(n2w 64)in Yo t stop/\w2n hp+64<=w2n stop<=w2n Yz/\
aligned 3 stop/\memory t=memory s/\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold Ycv1 in Run;destruct(YaD(Ybne "bal_key_buf" _)_ s t ret eq_refl Run)as(u&A&Tail).
destruct(YaD(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))_ u t ret eq_refl Tail)as(z&Assign&End).
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as<-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Ybne in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock s=?0)eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]fin]eqn:Body;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdT en fin(n2w 64)v C eq_refl Body)as(h&Hp&Room&Bound& -> &Mem&Gl).
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(HP:Yo fin(Yab hp(n2w 64)))by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim)Bound)|split;[unfold Yab;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaY1.

Module QaY2.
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

Import QeT QcC.


Import QaY0 QaQ Qd2 QaW QbQ QkH Qav Qlb QlA.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Definition Ycv3 name size half:prog 64:=
Call(Some(Some(Global,name),None))(strlit "htab_new")(YGv size half).
Lemma Ycv4 {F}(s t:state 64 F)name hp size stride half:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
name<>strlit "heap_ptr" ->YbnJ size stride half=true ->
evaluate(Ycv3 name size half,s)=(None,t) ->
FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,YxE t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold Ycv3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YGv extra.OPT_MMAP eval]in Run.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn[length map combine option.OPTION_BIND]in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st)in Run end.
destruct(evaluate(builder_new_body,en))as[[r|]fin]eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-.
destruct(Y1S en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body)as(-> &stop&Ptr&A&Bounds&Tab).
split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+unfold Yo;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+split;[exact A|split;[exact Bounds|]].
eapply Ybme;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(YbjH en fin hp _ a M H Lim B Body).
Qed.
End QaY2.

Module QeR.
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

Import QeT QcC.


Import QaY0 QaQ Qd2 QaW QbQ QkH Qav Qlb QlA.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbd QaB QaZ Qhq QaY1 QaY2 Qah QfV.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with[]=>Ycv1|r::rs=>
Seq(Ycv3(builder_name r)(builder_size r)32)(builder_steps rs)end.
Definition YvL:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].


Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with[]=>true|r::rs=>
negb(bool_decide(builder_name r=strlit "heap_ptr")) &&YbnJ(builder_size r)(builder_stride r)32&&
forallb(entry_ok(builder_name r)YRG)(functions guestAst) &&
keeps_key(builder_name r)YRG(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows YvL=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=
match rows with[]=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop/\Yzt s stop lo(builder_size r)(builder_stride r)YzV/\
initialized_builder_tables s stop buf rs end.
Theorem Ycv5 {F} rows(s t:state 64 F)hp ret:
check_builder_rows rows=true ->mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->
exists buf stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yz/\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows/\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(Ycv2 s t hp ret(proj1 M)H Lim Run)as(P&End&A&Mem&Buf).
exists hp,(Yab hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn[check_builder_rows]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok]Closed]Keeps] &More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr")by(intro Bad;apply(proj2(bool_decide_spec _))in Bad;congruence).
destruct(YaD(Ycv3(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run)as(u&E&Tail).
destruct(Ycv4 s u _ hp _(builder_stride row)32 M H Low Lim Al Ne Ok E)as(G& (hi&Ptr&A&Room&Created) &Old).
destruct(IH u hi More(YQ _ _ _ _ E M)Ptr ltac:(lia)ltac:(lia)A Tail)as(buf&stop&Stop&Align&Heap&BufAl&End&Buf&Layout&Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+exists hi;split;[rewrite(Yap _ _ Closed(builder_steps rs,u) (proj1(YQ _ _ _ _ E M))Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(Ybme u t hi hi hp _ _ _ Created(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail))Frame).
+intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem Ycv6 {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
evaluate(Yh guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->
exists buf stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yz/\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf YvL/\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(Ycv5 YvL s t hp ret builder_rows_checked). Qed.
End QeR.

Module Qb5.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD QaY Q7I QfV Qbd Qgt Qhk QeR Qho Qb0 QgU Qav QaXV Qge Qcz Qai Qyu Qkh Qph QjW.
Definition YaV:=Yauk "process_unchecked_system_transaction" Ywl.
Definition YO0:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:Ywl=Seq YO0(Seq panLang.Skip YaV).
Proof. reflexivity. Qed.
Lemma Ycv7 {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ywl s ->lower<=clock s ->Y8 s.
Proof. intros M B Prior Saved At Cut;eapply(YkR(Ykz "bal_init")start s Ywl lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma Ycv8 {F}(s t:state 64 F)hdr bo:
mapped s ->Y8 s ->YKr s hdr bo ->evaluate(YO0,s)=(None,t) ->YKr t hdr bo.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Tab)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ycv6 en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YRG _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(Yp6 s(set_locals(locals s)mid)hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb5.

Module QhO.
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
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaXy QaXz QbV Qho QLU Qcz Qai Qyu Qkh Qph QjW QQt Qdt Qa5o QB7 QZ Qae QaXF QaH.
Import alignment.
Lemma Ycv9 {F} (s t:state 64 F)bo:
code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->
evaluate(YpW,s)=(None,t) ->
Yj t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
destruct(Y4L s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)as(G&_).
unfold lookup_code in Look;rewrite C,YWj in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(Yaug 88 st mid bo ret ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl A Room Body)as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.


Theorem YcvA input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists t hdr bo hp fp sp,reached QG.entry_call start Yr4 t/\reached Yr4 t(Yh guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaL t hp fp sp/\YbI hp fp sp/\Ycz t hdr/\Yan t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycuy input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Ytp,_)=(None,_),B:evaluate(YpW,_)=(None,_) |- _=>destruct(Ycuz _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(Ytp,s)=(None,?allocated),Clear:evaluate(YpW,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);
exact(Ycv9 allocated t bo(proj1(YQ _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7f;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End QhO.

Module QaY3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qn4 QiB Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import asm.
Import QaRF QeK QgB Qae QzF QaS Qad Qao Qaf.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YmO opt).
Example account_heap_checked:YbVi(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi YbVi.
End QaY3.

Module Q2Q.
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
Import QeK Qaq Qgb Qio Qlb QkH Qc1 QdS Qaf Qav QHj QcE.
Lemma YcvB {F}(s t:state 64 F)base bs tab:
YED s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->YED t base bs tab.
Proof.
intros(Bs&Slot&B&Gap&TEnd&Shape)Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Ready&Count&Twice&Min&Ak&An&Ao&End)].
+left;apply(YNo s t base base tab _ _ _ Empty(N.le_refl _)Dom).
intros off O;unfold Yj;rewrite Same;[reflexivity|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia].
+right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Yky;lia)Dom Byte).
intros seg len a Member(Low&High).
pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
destruct Member as[(-> &_)|[(-> &_)|[(-> &_)|(-> &_)]]];lia.
Qed.
End Q2Q.

Module Q1w.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE QHj Qlb.
Lemma YcvC {F}(s:state 64 F)hp next bs tab:YED s hp bs tab ->w2n hp<=w2n next ->YED s next bs tab.
Proof.
intros(B&Slot&Low&Gap&Fit& [Empty|Live])H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(Ybme s s hp next tab 20 24 YzV Empty H eq_refl);auto.
- right;destruct Live as(ks&ns&ord&half&pos&n&Ready&Lim&Count&Min&Ak&An&Ao&Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Q1w.

Module QaY4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qae Qad QQ QU Qbf QBb QsS Qfo Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qxo QzF Qc5 QbL QaB QaS Qah Qqd QHj Q2Q Q1w Qfg Qdo.
Theorem YcvD {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,Yo z hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YED z limit bs tab ->
exists stop,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\YED t limit bs tab.
Proof.
intros Map Run;rewrite YvS in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqn Ygf panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqd _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpB _(YsE(w2n hp))_(YbVj(w2n hp))Ygf eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(YED u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(YcvB b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(YcaS b u hp M Hp Hi Call);lia].
exact(Yap _ _(proj1 Qfg.block_pointer_after_init) (Ygf,b)(proj1 M)eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End QaY4.

Module QaY5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qae Qad QQ QU Qbf QBb QsS Qfo Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qxo QzF Qc5 QbL QaB QaS Qah Qqd QHj Q2Q Q1w Qfg Qdo Qvp.
Theorem YcvE {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,Yo z hp ->w2n hp<=w2n Yz ->
exists stop,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z/\be t=be z/\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite YvS in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqn Ygf panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqd _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpB _(YsE(w2n hp))_(YbVj(w2n hp))Ygf eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yap _ _(proj1 message_transaction_pointer) (Ygf,b)(proj1 M)eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(YcaS b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End QaY5.

Module QBs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qn4 QiB Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import asm.
Import QaRF QeK QgB Qae QzF QaS Qad Qao Qaf.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YmO opt).
Import QaY3 QaY4 QHj.
Local Opaque guestAst Yi YbVi.
Import QaY5.
Lemma YcvF {F} root(start ex ef:state 64 F)target ev:
reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\
evaluate(YdX 8 "addr",mark)=(None,after) /\reached root start opttail after/\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
Ya lookup(strlit "addr")target/\Yl ef=Yl codefin/\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YED result limit bs tab ->
exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YED lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
Ysn result owner tab stop ->Ysn lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YJS _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaD(YdX 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YJS _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(YjD _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(YbVj low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YcvD get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YcvE get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(YcaX get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QBs.

Module QaY6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qn4 QiB Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaS QaY3 QeK Qae Qad Qi2 Qud QG Qdn QaY QbD Qdi QbE Qbo QaD.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QHj.

Import QBs.
Theorem YcvG {F}(start wrapper:state 64 F):
code start=Yi ->reached QG.entry_call start Yhe wrapper ->
exists sys mid ex ef target ev mark after,
reached QG.entry_call start system_body sys/\follows_route(seq_second::binding_tail::YF9)system_body sys Yhe wrapper/\evaluate(Qn4.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(YdX 8 "addr",mark)=(None,after) /\
reached system_body sys(YmO(Yh guestFn_get_account_optional))after/\
exists result value,evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\
exists lookup codefin cv,reached system_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
(exists ready,reached system_body sys Yla ready/\follows_route YF9 Yla ready Yhe wrapper/\Yl ready=Yl codefin) /\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YED result limit bs tab ->
exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YED lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ysn result owner tab stop ->Ysn lookup owner tab stop.
Proof.
intros C Site;destruct(YeF _ _ _ _ _ _ system_prefix_to_out C Site)as(sys&At&Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YF9)
(Seq Qn4.fresh_tx_call Y4d)sys Yhe wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root system_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yla)
mid Yla z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye9 target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached system_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(YcvF _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);
pose proof(Yn _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;
pose proof(YA5 _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(YMo _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(Yc1 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(Yn _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaY6.

Module Qdw.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD.
Definition Yj2:=match YaV with Seq p _=>p|_=>panLang.Skip end.
Definition YoU:=match YaV with Seq _ p=>p|_=>panLang.Skip end.
Definition YkN:=match Yj2 with panLang.Call _ _ args=>args|_=>[]end.
Example beacon_call_shape:YaV=Seq Yj2 YoU/\Yj2=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")YkN.
Proof. split;reflexivity. Qed.
Lemma YcvH {F}(s t:state 64 F):code s=Yi ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&H)|(p&u&E&Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(YaT _ _(proj1 header_excludes_system)q st _ _(Yfb _ _ _ _ C E)eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition YcvI {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid/\globals t=globals mid/\reached YoU t sysbody sys.
Theorem YcvJ {F}(b sys:state 64 F):mapped b ->reached YaV b sysbody sys ->
exists en,reached YaV b sysbody en/\globals en=globals b/\memory en=memory b/\memaddrs en=memaddrs b/\(en=sys \/YcvI en sys).
Proof.
intros M R;destruct beacon_call_shape as(S&A);rewrite S in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(YcvH(set_locals ls(dec_clock t))sys(proj1 M)Body)]]].
- match goal with H:evaluate(Yj2,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached YaV b Yj2 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Run)]].
+split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qdw.

Module Qev.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I Qdw Qb5 Qag QcD Qch.
Definition Yjl:=Yauk "process_unchecked_system_transaction" YoU.
Definition YC4:=match YoU with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition YcvK:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:
YoU=Dec(strlit "lasth")One YcvK(Seq YC4 Yjl) /\
excludes_site YHr YUQ YC4=true/\Ylx no_reads YC4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcvL {F}(s sys:state 64 F):mapped s ->reached YoU s sysbody sys ->
exists at_history,reached YoU s Yjl at_history/\reached Yjl at_history sysbody sys/\
memory at_history=memory s/\globals at_history=globals s/\memaddrs at_history=memaddrs s/\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S&No&Read);rewrite S in R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(q&t&E2&Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YC4(set_var(strlit "lasth")val s)_ _(proj1 M)No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(YC4,_)=(None,_) |- _=>pose proof(Yf5 _(@Yg5 F)_ Read(set_var(strlit "lasth")val s)_ _(proj1 M)H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom&_&Byte&_)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qev.

Module Qdq.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac.
Definition Y2l {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\Yl t=Yl mid/\clock t=clock mid/\reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t/\reached tail t sysbody sys.
Theorem YcvM {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yl en=Yl b/\(en=sys \/Y2l args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(YcvH(set_locals ls(dec_clock t))sys(proj1 M)Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Run)]].
+split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition Ygr:=match Yjl with Seq p _=>p|_=>panLang.Skip end.
Definition YhJ:=match Yjl with Seq _ q=>q|_=>panLang.Skip end.
Definition YcvN:=match Ygr with panLang.Call _ _ args=>args|_=>[]end.
End Qdq.

Module QaY7.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5.
Theorem YcvO input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b hdr bo,reached QG.entry_call start YaV b/\reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\YKr b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycv0 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKr s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(Ycux _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Ycv7 start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YO0 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YO0,_)=(None,_) |- _=>pose proof(Ycv8 _ _ hdr bo Mb A Kept H)as Layout end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfb _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End QaY7.

Module QaY8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbl Qp8 QJ Qaf QT QN Qaa QaCo Qq2 QaCp Qax QG Qau QQ Qam Qbo Qac QaL Qgq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfs Qey QqF.
Local Abbreviation site:=YN7.
Example block_before_fork_check:forallb(YaG YHz YPk)(functions guestAst)=true/\
init_spine YHz YPk 13 Yo7=true/\
snd(split_sequence 13 Yo7)=Seq Y48 YCJ/\YHz site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcvP {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start site s ->
exists u v ret last,reached QG.entry_call start YAe u/\evaluate(YAe,u)=(Some(panSem.Return ret),v) /\
globals last=globals v/\reached YCJ last site s/\code last=Yi.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcx _ _ 13 Yo7 main site s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRQ 13 Yo7 main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y48 YCJ)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y48 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y48,x)=(None,_) |- _=>destruct(Yc1 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YAe,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qah Qcs Qfs QqF Qq2 QT QN QG QQ QJ Qax Qft Ql3 Qla QcY QcG Qdx QbN Qao QaM Qlm ProtectedGlobal Qae QaS.
Example block_target_heap_checks:
forallb(YaG YHz QcG.writer_family)(functions guestAst)=true/\
excludes_site YlQ YDY YCJ=true/\YjS[]YCJ=true/\YhI YCJ=true/\
forallb(fun k=>keeps_key k YDY YCJ)YtX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcvQ {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->
List.In key YtX ->YcRA key s.
Proof.
intros M B At Member;destruct(YcvP start s(proj1 M)At)as(en&mid&ret&last&Reach&Run&Globals&Post&C).
destruct(YcRB start en mid key ret Member M B Reach Run)as(ptr&Ptr&Low&Floor).
destruct block_target_heap_checks as(Table&NoInit&Marks&Pure&All).
destruct output_floor_checks as(_&Closed&_).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Stable) &_) &_) &_) &_).
exists ptr;split.
- rewrite(proj2(Yak _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(Ym9 YCJ last(w2n ptr+24)C _ YHz Table Marks Pure _ _ _ Post(proj2(proj2(proj2 block_before_fork_check)))).
+intros p u args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+change(YaJ(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QaY8.

Module QwX.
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
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK.

Import QDd Qc8 Qey Qa9 Qan Qab Qdi QaS Qdm QaVe QdJ QaY8 QqF Qq2 QpH.
Definition YcvR key:=forallb(Qah.entry_ok key YDY)(functions guestAst).
Example target_functions_all:forallb YcvR YtX=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvS key:=keeps_key key YDY YAZ.
Example target_fields_all:forallb YcvS YtX=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvT key:=keeps_key key YDY Yem.
Example target_attempt_all:forallb YcvT YtX=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvU key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb YcvU YtX=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvV key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb YcvV YtX=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcvW a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qah.entry_ok functions keeps_key YDY YAZ Yem YtX.
Lemma YcvX key:List.In key YtX ->
forallb(Qah.entry_ok key YDY)(functions guestAst)=true/\
keeps_key key YDY YAZ=true/\keeps_key key YDY Yem=true/\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall YcvR YtX))target_functions_all key Member)|split;[exact((proj1(forallb_forall YcvS YtX))target_fields_all key Member)|split;[exact((proj1(forallb_forall YcvT YtX))target_attempt_all key Member)|split;[exact(YcvW key(strlit "bs") ((proj1(forallb_forall YcvU YtX))target_not_bs_all key Member))|exact(YcvW key(strlit "heap_ptr") ((proj1(forallb_forall YcvV YtX))target_not_heap_all key Member))]]]].
Qed.
Lemma YcvY(gs:fmap varname(v 64))key(hp bs:word 64):
key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End QwX.

Module Qxt.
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
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK.

Import QDd Qc8 Qey Qa9 Qan Qab Qdi QaS Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX.
Definition YcvZ {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Theorem Ycva {F}(start s t:state 64 F)ret key:
mapped start ->base_addr start=n2w sourceBase ->List.In key YtX ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YcvZ t key.
Proof.
intros M Base Member Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YcvQ start u key M Base Visit Member)as(ptr&W&Low&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(YcvX key Member)as(Stable&Kept&_&NB&NH).
exists bs,ptr;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YAZ,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yap _ _ Stable(YAZ,mid)(proj1(YQ _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(YcvY _ _ _ _ NB NH);exact W.
Qed.
End Qxt.

Module QaY9.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam QdE QcB Qdu Qbv QcU Qdx QcY Qaf QfO Qan QU Qh8 QeL Qdi Qdn QeB Qc1 Qey QDd.
Lemma Ycvb {F} a b(s u:state 64 F):List.forallb(YaG YHz YGt)(functions guestAst)=true ->code s=Yi ->
YHz(Seq a b)=false ->excludes_site YHz YGt a=true ->
reached(Seq a b)s YN7 u ->exists t,evaluate(a,s)=(None,t) /\reached b t YN7 u.
Proof.
intros Early C Off Clean Path;assert(Mark:YHz YN7=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem Ycvc {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YN7 u ->
exists buf,FLOOKUP(globals u)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(YaG YHz YGt)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YfX(Seq Yml(Seq YmS(Seq mpt_ssz_start(Seq YCF YEz)))))entry YN7 u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ycvb YfX _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(YxV entry a M0 Base Mem)as Aa.
destruct(Ycvb Yml _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Ycvb YmS _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(Ycvb mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(Ycvb YCF _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy0 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(YvZ _ YIj ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yml a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmS b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbC _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcSy(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YjA(Yks(w2n buf+64))u).
{ refine(Ym9 YEz e(w2n buf+64)Ce _ YHz(proj2 block_record_floor_checks)Marks Writes Floor YN7 u T5 eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yak _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QaY9.

Module QQl.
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
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK.

Import QDd Qc8 Qey Qa9 Qan Qab Qdi QaS Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.
Definition Ycvd {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem Ycve {F}(start s t:state 64 F)ret key bytes allow:
mapped start ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
(forall u,reached QG.entry_call start YN7 u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\YaJ(w2n ptr+bytes)(globals u)) ->
forallb(Qah.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow YAZ=true ->
key<>strlit "bs" ->key<>strlit "heap_ptr" ->Ycvd t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr&W&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YAZ,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yap _ _ Closed(YAZ,mid)(proj1(YQ _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(YcvY _ _ _ _ NB NH);exact W.
Qed.
Theorem Ycvf {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Ycvd t YaH 64.
Proof.
intros M B At Run;apply(Ycve start s t ret YaH 64 YsP M At Run(fun u R=>Ycvc start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QQl.

Module Qca.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qaz.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTB _ _ _(path_mapped _ _ _ _ M E) (YbKz input ctxt s0 k D _ E)Run).
Qed.
Theorem Ymz input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qca.

Module QaYA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qve QeK Qi2 QLu.

Import QaRG QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK Qw5.

Import QgS QzF QaS QaHH Qow QaK Qah QaRF QaG QaRZ QSU QaP QbE.
Local Abbreviation row s owner tab stop:=(Ysn s owner tab stop \/YcaN s owner tab stop).
Import QjD QlA.
Definition Ycvg:=Eval vm_compute in grow_preparation 10[strlit "htab_new"].
Definition Ycvh f:=existsb(fun g=>bool_decide(f=g))Ycvg.
Example warm_constructor_checks:forallb(Qah.entry_ok(strlit "ts")Ycvh)(functions guestAst)=true/\
keeps_key(strlit "ts")Ycvh(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaRc QaK.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yhe last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:Yyi(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(Ybj _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);
apply(More u last);[|exact Tail];split;[exact(YQ _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(YcaY s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)YLS(DecCall bind sh(strlit "htab_new")args tail)Yhe ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yl4 _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y14(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YcaY(set_locals ls(dec_clock s))z msg owner tab stop);try assumption.
*exact(Yap _ _(proj1 warm_constructor_checks) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks)_ _ Run).
*intros a Low;eapply(YbjH(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbm YcbN.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGv 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGv 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yhe)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last(_&_&_&Row) (q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End Warm.
End QaYA.

Module QrW.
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
Import QeL QaT Qc1 QcB QdS.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")Ydj)(functions guestAst)=true/\keeps_key(strlit "bs")Ydj Yem=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycvi {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
exists buf base,Yo sys base/\w2n buf+64<=w2n base/\
forall p en,reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Reach)as Cs.
destruct(YcSv start st M B Reach)as(buf&Buf&Floor).
assert(At:reached Yem st Qc1.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yo9 fresh_tx_site Yem st sys Qc1.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yak _ _ Table _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End QrW.

Module QaYB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve QeK Qi2 QLu.

Import QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK QaS QlA QaRb Qoz QaZ QaRc QrW Qa9 QaRG Qw5 QHj Q2Q.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
End QaYB.

Module QaYC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qve QeK Qi2 QLu.

Import QaRG QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK Qw5.

Import QgS QzF QaS QaHH Qow Qah QaRF QaG QaRZ QSU QaP QbE QjD QlA QaRc QaK QaYB QrW QHj Q2Q.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\YED s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yhe last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yyi(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(Ybj _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);
apply(More u last);[|exact Tail];split;[exact(YQ _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(YcvB s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)YLS(DecCall bind sh(strlit "htab_new")args tail)Yhe ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yl4 _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y14(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YcvB(set_locals ls(dec_clock s))z limit bs tab R);[|exact D|exact Byte|].
*exact(Yap _ _(proj1 QrW.block_pointer_after_init) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M)eq_refl _ _ Run).
*intros a Above Low;eapply(YbjH(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbm YcbN.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGv 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGv 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yhe)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End BlockWarm.
End QaYC.

Module QaYD.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qdn Qcw QHj Q1w Qaz Qca QLu QeK QaYA QiB Qi2.
Theorem Ycvj input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists first buf,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\Ycz first buf/\
(first=sys \/YcvI first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(YcvO input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b&hdr&bo&Visit&Next&Bo&Low& (hp&Ptr&End&Hi) &Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvJ b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&G&Mem&Dom&Which).
assert(T:Ycz first hp)by(apply(Yp6 b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first)by exact(Yn _ _ _ _ _ _ Visit At).
destruct(Ymz input ctxt s0 k first _ first D R(reached_root _ _))as(owner&B&K).
destruct T as(bs&tab&Bs&Slot&Lo&Gap&Fit&_&Tight&Empty);rewrite Bs in B;injection B as<-.
exists first,(YE bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.


Import QaYC.
End QaYD.

Module Q2G.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qdn Qcw QHj Q1w Qaz Qca QLu QeK QaYA QiB Qi2 QaYD QkZ.
Definition Ycvk(buf b:word 64)(len:N):=b=buf/\len=64.
Definition Ycvl {F}(s:state 64 F)(owner buf:word 64):=
88<=w2n buf/\exists bs tab,Yx4 s owner bs tab(Ycvk buf).
End Q2G.

Module QaYE.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qev Qdq Qac Q2G QkZ QaNj QrW Qca Qaz.
Definition Ycvm {F}(s:state 64 F):=exists hp buf,Yo s hp/\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\Ycvl s hp buf.
End QaYE.

Module QaYF.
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
Import QeK Qaq Qgb Qan QHj Q3h.
Theorem Ycvn {F}(s t:state 64 F)buf bs block hp ret:
mapped s ->YED s buf bs block ->Yo s hp ->w2n hp<=w2n Yz ->w2n buf+24<=w2n hp ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M(Bs&Slot&Low&Gap&Fit& [Empty|Live])H Hi Len Run.
- destruct(YcPa s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_&_&Keep);split;intros;apply Keep;lia.
- destruct(YoQ s t bs block ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Addr&T&K&V&Call).
change(YHe(Yl s)buf block 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n YG)by(vm_compute;discriminate).
split;intros;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
+refine(Yble en fin block ks ns ord pos 20 24(2*half)next hp key(n2w 1)rv buf(w2n hp-w2n buf)Me He ltac:(lia)Hi ltac:(lia)T K V _ ltac:(lia)ltac:(lia)ltac:(lia)_ Call a _).
*right;split;[unfold Yky;lia|split;[exact Ready|repeat split;intros;lia]].
*unfold YnB,YU;repeat split;lia.
*unfold YB;lia.
+eapply(YcPN en fin block hp ks ns ord pos 20 24(2*half)next _ key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)He ltac:(lia)Hi Me T V K(or_introl(or_introl eq_refl))Call);assumption.
Qed.
End QaYF.

Module QMB.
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
Import QeK Qaq Qgb Qan QHj Q3h Q4K QkZ Q73 QaYF.
Lemma Ycvo {F}(s:state 64 F)cap hp bs tab owns:
Yx4 s cap bs tab owns ->w2n cap<=w2n hp ->Yx4 s hp bs tab owns.
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows)More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k&n&o&h&L&H&E&Min&Ak&An&Ao&End&Sep)|(k&n&o&h&pos&next&Sep&R&Range&Count&Min&Ak&An&Ao&End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem Ycvp {F}(s t:state 64 F)cap bs tab hp ret owns:
mapped s ->Yx4 s cap bs tab owns ->w2n cap<=w2n hp ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,YB b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs&Slot&Low&Gap&Fit&Apart&Rows).
destruct(YoQ s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&rv&actual&Entry&Exit&_&T&K&V&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
change((Yzt(Yl s)cap tab 20 24 owns \/YGN(Yl s)cap tab 20 24(YvH owns tab 24)))in Rows;rewrite<-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks&ns&ord&half&L&Hd&E&Half&_&_&_&_&Sep)|(ks&ns&ord&half&pos&next&Sep&R&Range&Count&Half&_)].
- refine(Yble en fin tab ks ns ord(n2w 0)20 24(2*half)(n2w 1)hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(Yble en fin tab ks ns ord pos 20 24(2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
right;split;[unfold Yky;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QMB.

Module QaYG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QcB Qek QkH Qav QbJ Qa9 Qah QaM Qai Qcz Qax Qiq QfM QbH.
Example fresh_call_visible:
forallb(YaG fresh_tx_site YlV)(functions guestAst)=true/\
keeps_key(strlit "bs")Ydj Qc1.fresh_tx_call=true/\
forallb(Qah.entry_ok(strlit "bs")Ydj)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaYG.

Module QaYH.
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

Import Qek Qgb Qdz.
Theorem Ycvq {F}(s t:state 64 F)owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yz ->
YAq s owner src frontier(Build_record_table 8 20 24 32) ->
Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit(Slot&Sh&First)Key Mark.
destruct(Yk9 s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(Yzt(Yl s)frontier src(record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))YzV)in First;rewrite<-Entry in First.
destruct First as(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YbWh en fin src(n2w 1) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))ks ns ord
(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&_).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->
forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yble en fin src ks ns ord(n2w 0) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))cap(n2w 1)hp key
(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold YnB,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YB;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem Ycvr {F}(s t:state 64 F)owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yz ->
Yan s owner 8 src ->YHe s frontier src 20 24 ->w2n src+88<=w2n frontier ->
Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(Yk9 s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YHe(Yl s)frontier src 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->
forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yble en fin src ks ns ord pos 20 24 cap next hp key
(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[unfold Yky;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold YnB,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YB;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End QaYH.

Module Qxj.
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

Import QgB QaH QoK QcN QJ QaN QXl Quz Qeb QaB Qn4 QaW Qac.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma Ycvs {F} root(start s t:state 64 F)owner tab target ret:
reached root start optional_tail s ->code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 16 tab ->
Yd6 s tab ->Ya s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
exists m z f v,Ya m(strlit "addr")target/\Yl m=Yl s/\evaluate(YdX 8 "addr",m)=(None,z) /\reached root start(YmO pre)z/\evaluate(YmO pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C G Field Empty K Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
change(extra.OPT_MMAP(eval s)[YcPW(strlit "ts")16;Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;rewrite(YcPX s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yyj st mid val C Get)as Frame;
pose proof(YbmB st mid tab target val C eq_refl eq_refl Empty Get)as ->end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya after(strlit "addr")target)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(YcUZ root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaD(YdX 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qxj.

Module QiL.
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
Import Qno Qam Qcw QaN.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem Yph {F} root(start s t:state 64 F)addr val:
reached root start block_lookup_tail s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached root start after_block_read before/\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yyj st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaD record_call _ _ _ _ eq_refl Tail)as(before&Mark&End).
assert(SeqVisit:reached root start(Seq record_call after_block_read)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Yc1 after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End QiL.

Module QaYI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QT QbK Qdo QaS Qgh Qib.
Definition Ycvt:=Ybk6++[strlit "htab_set"].
Definition Ycvu:=fold_left Yqa Ycvt YL4.
Example mark_heap_checks:
arena_check Ycvu(YdX 8 "addr")=true/\
arena_check Ycvu(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycvv {F} low p:arena_check Ycvu p=true ->
@Y6T(YaJ low)F p.
Proof.
intros Check;refine(YpB _(YsE low)_ _ _ Check).
exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)Ycvt
YL4(YbJC low)).
Qed.
End QaYI.

Module QaYJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD.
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

Import Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz Qu0.
Lemma Ycvw {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YNr start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qu0.YcaL mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
End QaYJ.

Module Q0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag Qbg QJ QgB Qaf QQ Qaw Qaa QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None
|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None
|_=>None end.
Theorem YNO {F} (Env:@read_env F allow)mark p target:
find_read_prefix mark p=Some target ->forall(s t:state 64 F)val,code s=Yi ->
evaluate(p,s)=(Some(panSem.Return val),t) ->
Yy t=Yy s \/exists en last,reached p s target en/\evaluate(target,en)=(Some(panSem.Return val),last) /\
Yy en=Yy s/\Yy t=Yy last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;
try(lazymatch type of Found with Some _=Some _=>injection Found as<-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]]end);
try(lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+injection Run as -> <-;left;exact(Ydk _ Env p1 Check _ _ _ C One).
+pose proof(Ydk _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val(eq_trans(evaluate_code_invariant _ _ _ _ One)C)Run)as[Same|(en&last&At&Tail&Before&After)].
*left;exact(eq_trans Same Data).
*right;exists en,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(YJS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&rv&z&u&Args&Lookup&_&Call&Post&Tail&Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in*end.
assert(B:Yy bound=Yy s)by exact Data.
assert(E:Yy t=Yy u)by exact(f_equal(@Yy F)Exit).
assert(Cb:code bound=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en&last&At&Ev&Before&After)].
+left;now rewrite E,Same,B.
+right;exists en,last;split;[exact(Yn _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition Ycvx(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition Ycvy:=match find_read_prefix(arithmetic_reader 8)Ycvx(Yh guestFn_get_code)with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix(arithmetic_reader 8)Ycvx(Yh guestFn_get_code)=Some Ycvy/\Ycvx Ycvy=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q0d.

Module QMt.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Definition YId:=match Ycvy with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:
Ycvy=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(YdX 40 "k")YId) /\
arithmetic_read_only(arithmetic_reader 8)YId=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycvz {F}(s t:state 64 F)hp owner tab stop buf ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ysn s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
Yo t hp/\(Ysn t owner tab stop \/YcaN t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- split;[unfold Yo;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(YcaP _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcaP _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcaR entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Ysn u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qu0.YcaL u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Om:YcaN mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
split;[unfold Yo;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(YcaQ _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Write)as(_&_&Bm&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QMt.

Module QjY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB Qan QcB Qek QkH Qav QbJ Qa9 Qah QaM Qai Qcz Qax Qiq QfM QbH QHj QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD.
Import words.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz Qu0 Qek QaYH QaYJ QzI Qve Qah QaYG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->Ycz s limit ->Ycz t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yp6 s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem YtI {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists base,Yo s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y8 s).
{ refine(YkR fresh_tx_site start s Qc1.fresh_tx_call lower(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base&fp&sp&Ptr&Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qc1.fresh_tx_call M B eq_refl Site)as(other&H&Low&Fit&Al).
change(Yo s base)in Hp;unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof Run as Whole.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YcEX en z base v Ms Hp(conj Low Fit)Exec)as(Ts&_)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(Yap _ _(proj2(proj2 fresh_call_visible)) (Qc1.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible))_ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDK en z v a Ms Exec base fp sp Ptr Ord End)as(h&_&_&_&Keep);exact Keep end.
Qed.
Lemma Ycw0 {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YNr start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yap(strlit "bs")setter_member(proj1(YcQz _(or_intror eq_refl))) (YdX 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycvq mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End QjY.

Module Q4U.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB QrW QMt QLu Qby QaRX Q9F QaYA QHj Q1w.

Import QjY QcE Qan Q2Q QkZ QaNj.
Lemma Ycw1 {F}(s t u:state 64 F)hp:
block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G&D&B&M)(G' &D' &B' &M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma Ycw2 {F}(s t:state 64 F)owner cap bs tab owns:
block_prefix_frame s t owner ->w2n cap<=w2n owner ->Yx4 s cap bs tab owns ->Yx4 t cap bs tab owns.
Proof.
intros(G&D&B&M)Bound Rows;pose proof Rows as(_&_&Floor&_).
apply(YcTS s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ycw3 {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdX 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
Yo sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtI start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycvw start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(Ycw0 start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(Ycw1 sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(Ycw1 sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yap(strlit "bs")setter_member(proj1(YcQz _(or_intror eq_refl))) (YdX 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycvr second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot|change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Q4U.

Module Qq4.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo.


Lemma Ycw4 {F}(s t:state 64 F)hp bs tab owns:
Yx4 s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yx4 t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YNo s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTQ s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qq4.

Module QPl.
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
Import QT QN QZ QaG QaK Qa0 QaB Qq4 QU QaYE QkZ Qae.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ycw5(off:N):exp 64:=Op Add[Var Global(strlit "bs");panLang.Const(n2w off)].
Definition Ycw6(p:prog 64):=forall F(s t:state 64 F)bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->
w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->
globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma Ycw7 off e:off<72 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->
Ycw6(panLang.Store(Ycw5 off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ycw5 off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycw5 eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybj _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma Ycw8 g p q:Ycw6 p ->Ycw6 q ->Ycw6(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Ycw9 p q:Ycw6 p ->Ycw6 q ->Ycw6(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya4 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Definition YcwA:=match Yh guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma YcwB:Ycw6 YcwA.
Proof.
apply Ycw8;[apply Ycw9|apply Ycw8].
- apply(Ycw7 56);[reflexivity|intros;eexists;reflexivity].
- apply(Ycw7 64);[reflexivity|intros;eexists;eassumption].
- apply(Ycw7 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YcwC {F}(s t:state 64 F)bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->
w2n bs+72<=w2n a ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaD YcwA(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(YcwB _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
Import Qad.
End QPl.

Module QaYK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qn4 QiB Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaS QaY3 QeK Qae Qad Qi2 Qud QG Qdn QaY QbD Qdi QbE Qbo QaD.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QHj.

Import QBs QaNR.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YcwD:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition YRt:=match YcwD with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YcwE:=[seq_second;binding_tail].
Theorem YcwF {F}(start sys wrapper:state 64 F):
code start=Yi ->reached QG.entry_call start checked_body sys ->follows_route YcRG checked_body sys YY5 wrapper ->
exists mid ex ef target ev mark after,
reached QG.entry_call start checked_body sys/\follows_route(seq_second::binding_tail::YcwE)checked_body sys YY5 wrapper/\evaluate(Qn4.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(YdX 8 "addr",mark)=(None,after) /\
reached checked_body sys(YmO(Yh guestFn_get_account_optional))after/\
exists result value,evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\
exists lookup codefin cv,reached checked_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
(exists ready,reached checked_body sys YRt ready/\follows_route YcwE YRt ready YY5 wrapper/\Yl ready=Yl codefin) /\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YED result limit bs tab ->
exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YED lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ysn result owner tab stop ->Ysn lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YcwE)
(Seq Qn4.fresh_tx_call YcwD)sys YY5 wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YRt)
mid YRt z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye9 target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached checked_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(YcvF _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);
pose proof(Yn _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;
pose proof(YA5 _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(YMo _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(Yc1 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(Yn _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYK.

Module QP4.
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
Import QeK Qaq Qgb Qio Qlb QkH Qc1 QdS Qaf Qav QHj QcE QaNi.
Definition YPL {F}(s:state 64 F)(owner tab stop ct ce:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yan s owner 8 tab/\
w2n owner+72<=w2n tab/\w2n tab+88<=w2n ct/\w2n ct+88<=w2n ce/\w2n ce<=w2n stop/\
YGN s stop tab 20 24(YcTO ct ce).
Lemma YcwG {F}(s t:state 64 F)owner tab stop ct ce:
YPL s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->
YPL t owner tab stop ct ce.
Proof.
intros(Ts&Slot&O&T&C&H&ks&ns&ord&half&pos&next&Ex&Ready&Count&Twice&Min&Ak&An&Ao&End)G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)| | |left];rewrite Yq by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(Yblm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Yky;lia)Dom Byte).
intros seg len a Member(Lo&Hi).
pose proof Ready as((Lay&_) &_);pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)stop Lay End seg len Member)as Fits.
pose proof Lay as((NF&NE&_) &KF&KE&_).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QP4.

Module QF0.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Theorem YcwH input ctxt s0 k st key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->List.In key YtX ->YcvZ st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycva start _ _ _ key M(Yae _ _ _ D)Member E Run).
Qed.
Theorem Y7h input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRP start sys ptr C Root Ptr)as(key&Member&Target).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcwH input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YP _ _ C _ _ Visit)as Cs;destruct(YcvX key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yak _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
End QF0.

Module QxE.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE QaNe Qaz Qby.
Theorem YHN input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\Ycz st buf.


Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcT2 _ _ _(path_mapped _ _ _ _ M E) (YbKz input ctxt s0 k D _ E)Run)as(owner&lo&buf&G&Buf&Low&tab&stop&First& (Slot&Foot&Empty) &High&_).
destruct(YcSz start _ _ _ M(Yae _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(YcTB _ _ _(path_mapped _ _ _ _ M E) (YbKz input ctxt s0 k D _ E)Run)as(bs&Bg&K);rewrite G in Bg;injection Bg as<-;rewrite Buf in K;injection K as Eq.
assert(T:Yzt last buf tab 20 24 YzV)by(apply(YNo _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite<-Eq;split;[lia|exact T]].
Qed.
Import Qfz QaT Qbk QeL QbE.
End QxE.

Module QaYL.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qaz.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTB _ _ _(path_mapped _ _ _ _ M E) (YbKz input ctxt s0 k D _ E)Run).
Qed.
Import QF0 QxE QrW QcE.
Theorem YcwI input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
Ya sys(strlit "target")key ->Yo sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YHN input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Y7h input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(Ycvi start sys M(Yae _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYL.

Module QaYM.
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
Import QeK Qaq Qek Qno Qgb Ql2 Q73 Qeb.
Theorem YcwJ {F}(s t:state 64 F)owner tab hp key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 8 tab ->
88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
YHe s hp tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(YdX 8 "addr",s)=(None,t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\Yan t owner 8 tab/\YHe t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(Yk9 s t _ _ owner tab key(proj1 M)Bs Slot Key Run)as(en&fin&v&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YHe(Yl s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YvD en tab ks ns ord 20 24 cap pos next ->YoP tab hp ks ns ord cap 24 key 20).
{ apply(YcTG en hp tab key Older ltac:(lia)). }
destruct(Yblc en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold Yky;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yap(strlit "ts")setter_member(proj1(YcQz _(or_introl eq_refl))) (YdX 8 "addr",s)(proj1 M)eq_refl _ _ Run);exact Bs.
- split;[|change(YHe(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell;change(memory(Yl t)(owner+n2w 8)%w=memory(Yl s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yble en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v owner 72 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold Yky;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YnB,YU;repeat split;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaYM.

Module QaYN.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj.
Definition YcwK(prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=
prior b n \/YcTR owner hp b n.
Lemma YcwL {F}(s:state 64 F)owner hp bs tab prior:
Yx4 s owner bs tab prior ->
Yx4 s owner bs tab(YcwK prior owner hp).
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n[P|(_&_&Above&_)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
+left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Lay as((_&NE&_) &_&KE&_);unfold YnB;repeat split;right;lia.
+right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Ready as((Lay&_) &_);pose proof Lay as((_&NE&_) &_&KE&_);unfold YnB;repeat split;right;lia.
Qed.
End QaYN.

Module Q85.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc.
Lemma YcwM {F}(s t:state 64 F)row name owner tab stop key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->YAq s owner tab stop row ->
Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
YdH s t(w2n tab) (w2n stop-w2n tab).
Proof.
intros M G(Slot&Fit&Empty)Key Run.
destruct(Yk9 s t _ _ owner tab key(proj1 M)G Slot Key Run)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(Yzt(Yl s)stop tab(record_key_size row)(record_stride row)YzV)in Empty;rewrite<-Entry in Empty.
destruct Empty as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
intros a Where;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
refine(YbcK en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half)_ rv Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma YcwN {F}(s t:state 64 F)hp bs bt owns buf:
Yx4 s hp bs bt owns ->owns buf 64 ->Yy t=Yy s ->
memaddrs t=memaddrs s ->be t=be s ->Yx4 t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(YcTJ s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem YcwO {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ysn s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
Yx4 s limit bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
Yx4 t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exact(YcwN s t limit bs bt owns buf Layout OwnBuf Data Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YcwN s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(YcaP _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcTK entry z limit bs bt owns buf(ValWord key)Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia)Make)as Lz;
pose proof(YcaR entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Ysn u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qu0.YcaL u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(Yx4 u limit bs bt owns)in Lz.
assert(Fr:=YcwM u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:Yx4 mid limit bs bt owns)by(apply(YcTJ u mid limit bs bt owns tab(w2n stop-w2n tab)Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:YcaN mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
apply(YcwN mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem YcwP {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ysn s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
Yx4 s hp bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
Yx4 t hp bs bt owns.
Proof. exact(YcwO s t hp owner tab stop buf ret bs bt owns hp). Qed.
End Q85.

Module QaYO.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4.
Theorem YcwQ {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ysn s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
YPL s owner addr limit tab stop ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
YPL t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply(YcwG s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:YPL en owner addr limit tab stop)by(apply(YcwG s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(YcaP _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcaR entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Around);
assert(Lz:YPL z owner addr limit tab stop)by(apply(YcwG entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Ysn u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qu0.YcaL u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YPL u owner addr limit tab stop)in Lz.
assert(Fr:=YcwM u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YPL mid owner addr limit tab stop).
{ apply(YcwG u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:YcaN mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
apply(YcwG mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QaYO.

Module QaYP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QQv QQj Qbw QJ Qaf QQ QN QT QG.
Definition YcwR f:=bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "key_to_nibbles").
Definition YcwS f:=account_writer f&&negb(YcwR f).
Import QbX Qao Qab Qbu Qi1 Qbv QU Qam Qbw Qag.
End QaYP.

Module Qf7.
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
Import Qfk QaY QiB Qcw QzI Qdn QaW QgI QcD Qbg QeK QQv QbX QdP Qbw Qao Qaf Qag Qbu Qah QjD.
Definition YcwT f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition YcwU f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:YeR Ylh(call_frame_check YcwT YcwU 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcwV:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yqs f:=existsb(fun g=>bool_decide(f=g))YcwV.
Example witness_ts_check:forallb(Qah.entry_ok(strlit "ts")Yqs)(functions guestAst)=true/\keeps_key(strlit "ts")Yqs after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YcwW {F}(s:state 64 F)(a:word 64):=
(forall p f args,YcwT f=true ->YN p f args ->
YcE after_block_read s(Ymt a(memory s a))p f args) /\
(forall p st f args b ls rt,reached after_block_read s p st ->YN p f args ->YcwU f=true ->
QJ.entry_call st f args b ls rt ->YeW b(set_locals ls(dec_clock st))a).
Lemma YjQ {F}(s t:state 64 F)a rv:code s=Yi ->YcwW s a ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:YdW after_block_read s(Ymt a(memory s a))after_block_read).
{ apply(Yyl after_block_read s(Ymt a(memory s a)) (YwX a(memory s a))Ylh(call_frame_check YcwT YcwU 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(YwX a(memory s a)u z);[|exact In].
exact(Ydk _(@Yg5 F)q Pure u z o(YP _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbpN YcwT YcwU 16 after_block_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
Theorem YcwX {F}(s t:state 64 F)owner tab stop rv:
mapped s ->Ysn s owner tab stop ->
(forall a,(a=(owner+n2w 40)%w \/exists off,off<=80/\a=(tab+n2w off)%w) ->YcwW s a) ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->Ysn t owner tab stop.
Proof.
intros M(Ts& (D&Handle) &Fit&Empty)Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(Yap(strlit "ts")Yqs(proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check)_ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t(owner+n2w 40)%w=panSem.Word tab);rewrite(YjQ s t _ rv(proj1 M)(Sites _(or_introl eq_refl))Run);exact Handle]|split;[exact Fit|]].
apply(YNo s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Bound;exact(YjQ s t _ rv(proj1 M)(Sites _(or_intror(ex_intro _ off(conj Bound eq_refl))))Run).
Qed.
End Qf7.

Module QCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Definition YcwY name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QCL.

Module Qvn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbu QbX QaO Qax QjD Qqu Qaf QdT Qjw QfF QwF.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qih Qck Qgj Qc6 Qao QU QvJ QlE Qdp QgV Qxo Qad Qae QQ Qab QZ.
Local Abbreviation deploy:= (Yh guestFn_account_deployable).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YcwZ args:=Y9P Ysi args||Y9P block_reads args.
Definition Ycwa(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>YIz f&&negb(YcwZ args)
|_=>false end.
Definition Ycwb:=Eval vm_compute in grow_preparation 14[strlit "account_deployable"].
Definition Ycwc f:=existsb(fun g=>bool_decide(f=g))Ycwb.
Example deploy_set_sites_checked:
forallb(YaG Ycwa Ycwc)(functions guestAst)=true/\
excludes_site Ycwa Ycwc deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qvn.

Module QC3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import Qiq QxK QCL QA4 Qcz Qai QbH Qbv QcG Qav.



Example decoder_call_writers:forallb(YaG YG5 YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(YaG YG5 Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(YaG YG5 QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QC3.

Module QaYQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QaO QrC Qa1C Qay QKJ Qa7g Qhq Qdd QaU Qkw Qwe QqE QaMi Qbw Qav QAq QU5 QaMj QaMk Qbq Qyp Qo9.
Theorem Ycwd {F}(s t:state 64 F)f args b ls sh r hp fp sp:
List.In f YcO6 ->mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
exists next,YaL t next fp sp/\YbI next fp sp/\w2n hp<=w2n next/\ YOT s t(w2n hp).
Proof.
intros In M Ptr Ord(vs&Args&L&Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(YcO5 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QrC.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaHW vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbI in Ord;lia]].
- destruct(YXr vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbI in Ord;lia]].
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qam.Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YbBF en t hp fp sp v M Ptr Ord Run)as(count&_&_&Inc&P&O&Low&Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma Ycwe {F}(s t:state 64 F)hp fp sp r:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(YcNz,s)=(r,t) ->YaW r ->
exists next,YaL t next fp sp/\YbI next fp sp/\w2n hp<=w2n next/\ YOT s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YcNz,Yafm in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
exact(Ycwd s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord
(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcO8;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcO5 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End QaYQ.

Module QaYR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMl QaMo QFJ QjD Qbx Qfa.
Import asm.
Import panLang.

Import Qab QaMr QaMq QaMp QaMo QZ QaMs.
Theorem Ycwf {F}(start s u:state 64 F)p xs b ls rt q out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
Ya(set_locals ls(dec_clock s))YI3 out ->
reached b(set_locals ls(dec_clock s))q u ->YcOW q=true ->
exists x len,code x=Yi/\reached YcOh x q u/\Ya x YI3 out/\w2n out+56<=scratchStart/\
eval x YcOY=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcOe en u q C Visit Mark)as(st&z&Region&Guard&Tail).
pose proof(YP _ en C _ _ Region)as Cs;destruct(YcOf st z Cs Guard)as(-> &len&Len&Fit).
destruct scan_prefix_shape as(Shape&Clear&Reset&End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YcNw st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YcOA start s st p xs decoder_body ls rt YcNw M Base At Here Enter ClearAt eq_refl)as(out' &Out&Ext).
assert(EntryOut:Ya st YI3 out)by(unfold Ya;rewrite(YcO2 en st YcNw C ClearAt eq_refl);exact Output).
unfold Ya in EntryOut,Out;rewrite EntryOut in Out;injection Out as<-.
destruct(YcOj _ _ _ _ _ Cs Clear Tail Mark)as(mid&Z&After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YcOj _ _ _ _ _ Cm Reset After Mark)as(x&Init&Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached YcOh x q u).
{ destruct(Ya2 _ _ _ _ Last)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(YcOh,_)=_|- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaT _ _ no_nested_lane YcOi y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YI3 \/k=strlit "f1" ->FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k YcOg=true/\framed k YcNw=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybk k YcOg(proj1 Bind)mid x None Init Logic.I);exact(Ybk k YcNw(proj2 Bind)st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(YcOk st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma Ycwg {F}(s t:state 64 F)e out len i dst:
code s=Yi ->Ya s YI3 out ->w2n out+56<=scratchStart ->
eval s YcOY=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_&Body&_&_&End).
rewrite Body in At.
destruct(YcOu _ _ _ _ _ _ _ At eq_refl)as(pos&Pos&Mid).
rewrite(YcOr s len i Len I)in Pos;injection Pos as<-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in*.
assert(O:Ya mid YI3 out)by(unfold mid,YI3,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcOu _ _ _ _ _ _ _ Mid eq_refl)as(lp&Lp&Seq).
change(eval mid YcOn=Some lp)in Lp;rewrite(YcOt mid out pos O P)in Lp;injection Lp as<-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in*.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,YcOo=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya2 _ _ _ _ Seq)as[(Bad&_)|(a&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ More)as[(_&Eq)|(a&z&Bad&_)];[symmetry;exact Eq|].
destruct Put as(rhs&Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(YcOo,_)=_|- _=>
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaT _ _ no_nested_lane YcOp z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as<-.
assert(Small:w2n pos<32)by exact(YcOs len i Active Bound).
unfold ptr;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.

Theorem Ycwh {F}(start s:state 64 F)p args b ls rt out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
Ya(set_locals ls(dec_clock s))YI3 out ->
forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(Ycwf _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)
as(x&len&Cx&Scan&Out&Ext&Len&Bound).
destruct(YcOq x u _ out len Cx Out Len Scan eq_refl)as(entry&i&Ce&In&V&L&I&Active).
exact(Ycwg entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End QaYR.

Module QC8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qyp QAO QaCv QaMj QaMk QaMl QdP QcD Qab QQv QaU Qbw Qbq Qow QgI Qbg Qag Qav.
Import panLang.
Import QbI QaMm QaYQ QaYR Qva QaAF Qm2 Qbc QU5 Qwe Qkw.
Definition Ycwi {F}(s:state 64 F)(a:word 64):=exists hp fp sp,YaL s hp fp sp/\ YbI hp fp sp/\w2n a+8<=w2n hp.
Lemma Ycwj {F}(u z:state 64 F)a:globals z=globals u ->Ycwi u a ->Ycwi z a.
Proof. intros G(hp&fp&sp&P&O&B);exists hp,fp,sp;split;[unfold YaL in*;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycwk {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YzD ->YhL start key) ->
let en:=set_locals ls(dec_clock s)in
Ya en YI3 out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycwi en addr ->
evaluate(b,en)=(r,t) ->Yaf r ->Ycwi t addr/\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>Ycwi u addr/\ Ymt addr(memory s addr)u).
assert(Same:forall u z,Yy z=Yy u ->P u ->P z).
{ intros u z E(Room&Cell);split;[exact(Ycwj u z addr(f_equal snd E)Room)|exact(YwX addr(memory s addr)u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->YcNx q=true ->Ya u YI3 out).
{ intros q u V G;unfold Ya;rewrite(YcO2 en u q C V G);exact Out. }
assert(Caught:YdW decoder_body en P YcNz).
{ intros u o z Visit[(hp&fp&sp&Ptr&Ord&Hi)Cell]E Good.
destruct(Ycwe u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Ymt in*;rewrite Low by lia;exact Cell]. }
assert(Keep:YdW decoder_body en P decoder_body).
{ refine(Yyl decoder_body en P Same YcOG YcOH _ _ decoder_body decoder_plan).
- intros q Check;unfold YcOG in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(Ydk _(@Yg5 F)_ Pure _ _ _(YP _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YcOF in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i&In&Eq);apply bool_decide_spec in Eq;subst e.
destruct(YcOT start s u p args decoder_body ls rt i e0 val(proj1 M)Constants At Here Enter Visit V)as(w& ->).
rewrite(YcOB u out i(KeepOut _ _ Visit eq_refl))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite Yq in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(Yae7 e0 u val Scalar V)as(w& ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(Ycwh _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,Ymt in*;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as<- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as<- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YB3 _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
*apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcO8 u z _ o(YP _ en C _ _ Visit)E Good).
*apply bool_decide_spec in Clear;rewrite Clear.
refine(YbMf _ _ P Same None _ _ eq_refl _).

intros u body loc sh o z Visit Prior Call E Good;pose proof(YP _ en C _ _ Visit)as Cu.
destruct Call as(vals&Values&Lookup&T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite YWj in Lookup.
cbn[YcNv extra.OPT_MMAP]in Values;rewrite(YcOB u out 8(KeepOut _ _ Visit eq_refl))in Values;injection Values as<-.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(Ym7 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(Ycwj u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(YbS0 st z _ Cu E)end|exact(proj1 Prior)]|].
unfold Ymt;lazymatch type of E with evaluate(_,?st)=_=>pose proof(YbRz st z(out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)
ltac:(rewrite Yq by lia;lia)E)as K end.
rewrite(K addr)by(left;rewrite Yq by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YcOH in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(Ycwd u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Ymt in*;rewrite Low by lia;exact Cell]. }
assert(Flow:YaW r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow||contradiction).
exact(Keep en _ t(reached_root _ _) (conj Arenas eq_refl)Run Flow).
Qed.

Theorem Ycwl {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YzD ->YhL start key) ->
let en:=set_locals ls(dec_clock s)in
Ya en YI3 out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycwi en addr ->
evaluate(b,en)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(Ycwk start s t p args b ls rt r addr out
M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.

Theorem Ycwm {F}(start s t:state 64 F)p args b ls rt ret addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YzD ->YhL start key) ->
let en:=set_locals ls(dec_clock s)in
Ya en YI3 out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycwi en addr ->
evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(Ycwl start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End QC8.

Module QaYS.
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
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag.
Definition after_open_site:=Seq preparation prepared.
Import QbE QaEz Q1W QwM QaM QvI Qai QbH QQ.
Import Parameters.
Theorem Ycwn {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists msg,Ya s(strlit "msg")msg/\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(Yki _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(Yki _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YPG in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yki _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye9 msg(eq_sym Sh))as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _(dec_clock x))=(Some(panSem.Return _),?z) |- _=>
pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _|- _=>destruct H as(_&_&_&Tick);lia end. }
destruct(YbdW start x m C Open Vmsg)as(proc&Eq&Visit&Ptr&_).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(YcSO start proc m(lower+1)M(YLH start(lower+1)M Base Prior Saved)ltac:(lia)Visit Ptr).
Qed.
End QaYS.

Module QaYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCL Qcw QcU Qzo QcY Qdx Qeq.
Lemma Ycwo {F} mark parent(wrapper u:state 64 F)q:
YpH mark parent ->excludes_site(YhU mark(YiZ mark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->collect_sites(YiZ mark)after_block_read=[] ->code wrapper=Yi ->
reached after_block_read wrapper q u ->mark q=true ->
exists x,reached after_block_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf8 mark _ _ D P after_block_read wrapper u q C Good Off At Mark)
as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc5 _ _ _ _ _ C Visit Here)as I.
unfold YeZ in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN2(YiZ mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Ycwp {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=YcwY name n seq in
YpH mark seq ->YpH seqmark bind ->
excludes_site(YhU mark(YiZ mark))(fun _=>true)after_block_read=true ->
excludes_site(YhU seqmark(YiZ seqmark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->
collect_sites(YiZ mark)after_block_read=[] ->collect_sites(YiZ seqmark)after_block_read=[] ->YCI after_block_read=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yz ->reached after_block_read wrapper call caller ->
exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(Ycwo mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Ycwo seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yo9 allocmark after_block_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,YcwY in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdT st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Theorem Ycwq {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yz ->reached after_block_read wrapper YJN caller ->
exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
apply(Ycwp wrapper caller base YJN hash_tail(strlit "h")32 hash_site YbpF YbpG);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem Ycwr {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yz ->reached after_block_read wrapper YvO caller ->
exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yz.
Proof.
apply(Ycwp wrapper caller base YvO decode_tail(strlit "a")56 YG5 YcNh YcNi);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaYT.

Module QaYU.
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
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qql Qu9 QgN Qzs Q3F QyZ Qex QfE QaO Qa1 Qkw QqE Qwe QaU.
Import list.
Import extra.
Import QaEu QCL Qi1 Qbv Qam QY QQv Qbw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN Qbv QU Qbc QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QC3 QbI QxK Qai QbH Qyp Qva QfW Qu9 QiW QC8 QQj Qbw QQv Qi1 QaL Qaj QaYS Qf8 Qav QZ Qad Qau.
Import SourceSemantics.
Import Qy9 QQj QQv Qbw Qah Qb7 QY Qav QaU Qaa Qrq QaEx Qkw Qao Qab.

Import QaYT Qcw.
Example only_witness_hash:forallb(YaG YbpH Yn3)(functions guestAst)=true/\excludes_site YbpH Yn3 after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->
YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_witness_hash)_ _ _ _ C(proj2 only_witness_hash)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpH ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Ycws {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->
Yo en base ->w2n base<=w2n Yz ->w2n addr+8<=w2n base ->
w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->
YcE after_block_read en(Ymt addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=YiB addr initial).
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7D _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ym7 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Ycwq en s base(YP _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbpL start s YJN M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpD=Some vs)in A;cbn[YbpD extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybml entry t Yc8 Yc7 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxW,Yij,Yny;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End QaYU.

Module QaYV.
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
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qql Qu9 QgN Qzs Q3F QyZ Qex QfE QaO Qa1 Qkw QqE Qwe QaU.
Import list.
Import extra.
Import QaEu QCL Qi1 Qbv Qam QY QQv Qbw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN Qbv QU Qbc QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QC3 QbI QxK Qai QbH Qyp Qva QfW Qu9 QiW QC8 QQj Qbw QQv Qi1 QaL Qaj QaYS Qf8 Qav QZ Qad Qau.
Import SourceSemantics.
Import Qy9 QQj QQv Qbw Qah Qb7 QY Qav QaU Qaa Qrq QaEx Qkw Qao Qab.

Import Qcw QaYT QcU Qeq Qcz QfW.
Theorem Ycwt {F}(start wrapper s:state 64 F)base p args b ls rt:
code start=Yi ->reached QG.entry_call start after_block_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->reached after_block_read wrapper p s ->
YN p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yz.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(Yn _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YG5 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(Ycwr wrapper s base(YP _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.

Theorem Ycwu {F}(start wrapper s:state 64 F)base lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start after_block_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->
reached after_block_read wrapper YvO s ->lower<=clock s ->
exists hp fp sp,YaL s hp fp sp/\ YbI hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y8 s).
{ refine(YkR YG5 start s YvO lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yo9 YG5 after_block_read wrapper s YvO(w2n base)decoder_call_allocations(YP _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem Ycwv input ctxt s0 k(en last:state 64 _)base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
YN site(strlit "decode_account_from_leaf")args ->
YcE after_block_read en(Ymt a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
destruct(Ycwt start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YG5 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Ywc _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycwu start en u base lower M(Yae _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(Ycwl start u t YvO args b ls rt r a out M(Yae _ _ _ D)All Here Enter(YZg input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Ymt in*;rewrite Cell;exact Prior.
Qed.
End QaYV.

Module Qj0.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8.
Theorem Ycww input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->Ycvd st YaH 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycvf start _ _ _ M(Yae _ _ _ D)E Run).
Qed.
Theorem Ycwx input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->Ycvd u YaH 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycww input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qj0.

Module Qgg.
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
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN.
Import SourceSemantics.
Import Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai.

Import Qcw Qf7 QeK QaYU QaYV QaYT QzI Qah.
Lemma Ycwy {F}(en s:state 64 F)p args:
code en=Yi ->reached after_block_read en p s ->YN p(strlit "key_to_nibbles")args ->args=YboP.
Proof.
intros C At Here;pose proof(YaT YboQ Yn3(proj1 dispatch_key_arguments)
after_block_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboQ]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOy)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma Ycwz {F}(en s:state 64 F)site args b ls rt buf addr:
code en=Yi ->reached after_block_read en site s ->YN site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaH=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(Ycwy en s site args C At Here)as ->.
change(FLOOKUP(globals s)YOy=Some(ValWord buf))in Buf.
cbn[YboP extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboO _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qah.entry_ok YaH Yqs)(functions guestAst)=true/\keeps_key YaH Yqs after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YcwW en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YcwT in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(Ycws start en base a p args(memory en a)M(Yae _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(Ycwv input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yak YaH Yqs(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as K.
apply(Ycwz en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem Ycx0 input ctxt s0 k en last base nib owner tab stop lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Ysn en owner tab stop ->
Yo en base ->w2n base<=w2n Yz ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->
w2n YG<=w2n owner ->w2n YG<=w2n tab ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Ysn last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YcwX en last owner tab stop result(path_mapped _ _ _ _ M Root)Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;
destruct Where as[->|(off&B& ->)];rewrite Yq by(pose proof(w2n_lt base);lia);lia.
Qed.
End Qgg.

Module QaYW.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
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
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN.
Import SourceSemantics.
Import Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai.

Import Qcw Qf7 QeK QaYU QaYV QaYT QzI Qah.

Local Opaque guestAst Yi.
Import QHj Q2Q Q1w Qgg Qcq Qc8 Qvp Qj0 QF0 QaNR QpM QeL Qa9 Qfs.
Theorem Ycx1 input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRN true start sys ptr C Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcRO true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe(eq_refl:Ye7 Yd3 YHr YMJ(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcwH input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YP _ _ C _ _ Visit)as Cs;destruct(YcvX key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yak _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Import QQl QcB Qjb Qh8.
Theorem Ycx2 input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
reached(Yh guestFn_process_checked_system_transaction)sys p u ->Ycvd u YaH 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe(eq_refl:Ye7 Yd3 YHr YMJ(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycww input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem Ycx3 input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
reached(Yh guestFn_process_checked_system_transaction)sys after_block_read en ->
Yo en base ->w2n base<=w2n Yz ->YED en base bs tab ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,Yo t stop/\w2n base<=w2n stop<=w2n Yz/\YED t stop bs tab/\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Ce.
destruct(Ycx2 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YjQ en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yho after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(YcvC t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YcvB en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yap _ _(proj1 Qc8.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaYW.

Module QaYX.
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
Import QeL QaT Qc1 QcB QdS.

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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qaz QF0 QxE QcE QaYW QrW.
Theorem Ycx4 {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
exists buf base,Yo sys base/\w2n buf+64<=w2n base/\
forall p en,reached(Yh guestFn_process_checked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init(eq_refl:Ye7 Yd3 YHr YMJ(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Reach)as Cs.
destruct(YcSv start st M B Reach)as(buf&Buf&Floor).
assert(At:reached Yem st Qc1.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yo9 fresh_tx_site Yem st sys Qc1.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yak _ _ Table _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem Ycx5 input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
Ya sys(strlit "target")key ->Yo sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Ye7 Yd3 YHr YMJ(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YHN input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Ycx1 input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(Ycx4 start sys M(Yae _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYX.

Module QaYY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QeK Qi2 QcB QrW QMt QLu Qby QaRX Q9F QaYA QHj Q1w.

Import QcE Qan Q2Q QkZ QaNj Q4U Qu0 QaYJ QjY.
Lemma Ycx6 {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yz/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yo after hp/\
Yan after owner 8 src/\YHe after frontier src 20 24/\
forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,YAq after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YNr start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qu0.YcaL mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YQ _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcQw _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcPi mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target
Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
Lemma Ycx7 {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YNr start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qu0.YcaL mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
Lemma Ycx8 {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

pose proof Root as At.
destruct(YNr start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yap(strlit "bs")setter_member(proj1(YcQz _(or_intror eq_refl))) (YdX 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycvq mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem Ycx9 {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdX 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
Yo sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(YtI start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycx7 start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(Ycx8 start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(Ycw1 sys mid second base FreshKeep F1)).
destruct(Ycx6 start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(Ycw1 sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yap(strlit "bs")setter_member(proj1(YcQz _(or_intror eq_refl))) (YdX 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycvr second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot|change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QaYY.

Module QaYZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY QaYX QaYK QaYY QaNR.
Theorem YcxA input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcRG(Yh guestFn_process_checked_system_transaction)sys YY5 wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock wrapper ->
exists st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys/\
reached(Yh guestFn_process_checked_system_transaction)sys block_lookup_tail st/\
reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_checked_system_transaction)sys YRt ready/\follows_route YcwE YRt ready YY5 wrapper/\Yl ready=Yl codefin/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\
Yo st cur/\aligned 3 cur/\w2n cur<=w2n Yz/\
Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yo sys owner/\clock wrapper<=clock sys/\Ysn st owner ct ce/\YPL st owner tab cur ct ce/\
(forall h,Yo fin h ->w2n h<=w2n Yz ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(Ysn fin owner ct ce ->Ysn lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yz ->w2n lim<=w2n h ->YED fin lim bs bt ->
exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YED lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yz ->YPL fin owner tab cur ct ce ->exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YPL lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(YcwF start sys wrapper(proj1 M)AtSys Route)as(mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
assert(FreshAt:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ycx6 start sys mid mark after target M B FreshAt New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YP _ _(proj1 M)_ _ Root). }
destruct(Ycvs _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YMo _ _ _ _ _ Path).
destruct(Ycx9 start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YAq done_ owner ct ce cr).
{ apply(YcaK second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold Yky;lia|cbv[cr record_offset];lia|change(Yan(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YAq(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcPc start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(Ycx7 start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold Yo in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc1.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yo in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(Ycx5 input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yan second base 8 src)by(change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YHe second h src 20 24).
{ change(YHe(Yl second)h src 20 24);rewrite Frame;change(YHe after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(YcwJ second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YHe second frontier src 20 24)by(change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTP second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yo in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(Yn _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YA5 _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Yc1 second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yo fin f ->w2n f<=w2n Yz ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result f)by(change(Yo(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yo(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Ysn(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yo(Yl result)f);rewrite FinalFrame;exact Hf.
++change(YED(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result floorp)by(change(Yo(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YPL result base src cur ct ce)by(change(YPL(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YcwG result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End QaYZ.

Module QaYa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY QaYN QbC QkZ Q85 QaNj QP4 QaYO QMt QaYX QaYK QaYZ QaNR Q2G QaYE Qq4.
Lemma YcxB {F}(s:state 64 F)hp bs tab(old small:word 64->N->Prop):
(forall b n,small b n ->old b n) ->Yx4 s hp bs tab old ->Yx4 s hp bs tab small.
Proof.
intros Sub(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n(Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n(Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaYa.

Module QaYb.
Import alist.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE QPl Qc1 QaM Qai QaV QMB QaYa QaYK QaNR Q2G Qq4 Q4U QaYX QkZ Q4K.
Definition YcxC:=match YRt with Seq p _=>p|_=>Skip end.
Definition YcxD:=match YRt with Seq _ p=>p|_=>Skip end.
Definition YRv:=match YcxD with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:YY5=YRv.
Proof. vm_compute;reflexivity. Qed.
Lemma YcxE {F}(s t:state 64 F):evaluate(YcxC,s)=(None,t) ->t=s.
Proof.
change YcxC with(If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];discriminate|congruence].
Qed.
End QaYb.

Module QmK.
Import alist.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV.
Definition YsW:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition Yzn:=match YhJ with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.


Lemma YcxF {F}(s sys:state 64 F)p q:
Seq p q<>sysbody ->excludes_site YHr YUQ p=true ->mapped s ->reached(Seq p q)s sysbody sys ->
exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys/\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[congruence|].
inversion E;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(proj1 M)No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End QmK.

Module QaYc.
Import alist.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV Qb0 Qbi QmP Qa0 QZQ Qa4 QaE Qat.








Lemma YcxG {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(Ydv,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QaYc.

Module Qrm.
Import alist.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV.

Import QPl Qq4 QmK QaYc Qb0 QaY QaM Qai.
Definition YiU:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition YAo:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition YM4:=match Yfp with Seq p _=>p|_=>Skip end.
Definition YyC:=match Yfp with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq YAo YyC.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,
reached QG.entry_call start YiU s ->evaluate(YiU,s)=(None,t) ->
lower<=clock t ->Ycvm s ->Ycvm t.




Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
End Qrm.

Module QaYd.
Import alist.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Definition request_loop:=match Qc5.declaration_named(strlit "i")Yh1 with
|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.




Hypothesis M:mapped start.










End RequestPath.
End QaYd.

Module Qd6.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt QbV Qg3 Qhk QhO QaK QaG QZ Qdd QaY6 QY QaH QaYd.
Definition Yn9 {F}(s:state 64 F)bo limit(fields:list(N*word 64)):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit/\YaJ limit(globals s) /\
forall off v,List.In(off,v)fields ->off+8<=88/\Yan s bo off v.
Lemma YcxH {F}(s t:state 64 F)bo limit fields:
globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->Yn9 s bo limit fields ->Yn9 t bo limit fields.
Proof.
intros G W D(B&Gap&Floor&Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[now rewrite D|unfold Yj;rewrite W;exact Val]].
Qed.
Lemma YcxI {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:
mapped s ->Yn9 s bo limit fields ->QJ.entry_call s(YN8 k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yn9 t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Ent Run.
destruct(Ycuo k s t args pc ls sh ret limit(Ycup limit(memory s))M Ent Floor ltac:(auto)ltac:(intros a L;reflexivity)Run)as(New&W).
split;[rewrite(Ycuq k _ _ _ _ _ _ _(proj1 M)Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite W;[exact Val|destruct Floor as(h&Ptr&Lo&Hi);rewrite Yq by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma YcxJ {F}(s t:state 64 F)bo limit fields off e v:
Yn9 s bo limit fields ->eval s e=Some(ValWord v) ->off<88 ->
(forall k x,List.In(k,x)fields ->k<>off) ->
evaluate(Store(Yfn(strlit "bo")off)e,s)=(None,t) ->
Yn9 t bo limit fields/\Yan t bo off v.
Proof.
intros(Bo&Gap&Floor&Fields)V Bound Away Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(YbH _ _ _ _ _ _(Ydx _ _ _ _ Bo)V Run)as(Dom&At&W).
destruct(Ybj _ _ _ _ Run)as(_&G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[now rewrite D|]].
unfold Yj;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma YcxK {F}(s t:state 64 F)bo limit fields off e:
mapped s ->Yn9 s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->
evaluate(Store(Yfn(strlit "bo")off)e,s)=(None,t) ->Yn9 t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Bound Above Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(Ybj _ _ _ _ Run)as(_&G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold Yj;rewrite(YrW s t(Yfn(strlit "bo")off)e(bo+n2w off)%w(w2n bo+off)M(Ydx _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite Yq by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End Qd6.

Module Qhc.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt QbV Qg3 Qbf Qak QbD Qd6 Qhk QmK QaY6 Qab QaG QY.
Lemma YcxL {F} k key args q(s sys:state 64 F):
mapped s ->YUQ(YN8 k)=true ->
let p:=DecCall key One(YN8 k)args q in reached p s sysbody sys ->
exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin)in
QJ.entry_call s(YN8 k)args pc ls sh/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\
reached p s q mid/\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in*;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Yfb _ _ _ _(proj1 M)Edge)No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One|- _=>destruct(Ye9 v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition YcxM key off(q:prog 64):=Seq(Store(Yfn(strlit "bo")off)(Var Local key))q.
Lemma YcxN {F}k key args off q(s sys:state 64 F)bo limit fields:
mapped s ->YUQ(YN8 k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
Yn9 s bo limit fields ->
let body:=DecCall key One(YN8 k)args(YcxM key off q)in reached body s sysbody sys ->
exists mid value,reached body s q mid/\reached q mid sysbody sys/\Yn9 mid bo limit fields/\Yan mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(YcxL k key args(YcxM key off q)s sys M Allow R)as(pc&ls&sh&value&fin&Ent&Call&At&Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yn9 st bo limit fields)by(exact(YcxI k s fin args pc ls sh(ValWord value)bo limit fields M L Ent Call)).
destruct(YcxF st sys(Store(Yfn(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(mid&StoreRun&Next&Visit).
destruct(YcxJ st mid bo limit fields off(Var Local key)value Ls ltac:(apply YaS)Bound Apart StoreRun)as(Kept&Slot).
exists mid,value;split;[eapply Yn;[exact At|exact Visit]|auto].
Qed.
Definition YcxO:=match Yr4 with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))))=>q|_=>Skip end.
Lemma YcxP {F}(s sys:state 64 F)bo:
mapped s ->Yn9 s bo(w2n bo+88)[(64,n2w 0)] ->reached Yr4 s sysbody sys ->
exists q,reached Yr4 s YcxO q/\reached YcxO q sysbody sys/\Yn9 q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(YcxN BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Init R)as(a&_&A&Ar&La&_).
destruct(YcxN BlockAllocate(strlit "rcs")_ 32 _ a sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M A)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Ar)as(b&_&B&Br&Lb&_).
pose proof(Yn _ _ _ _ _ _ A B)as AB.
destruct(YcxN BlockList(strlit "logs")_ 40 YcxO b sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&_&C&Cr&Lc&_).
exists c;split;[eapply Yn;[exact AB|exact C]|auto].
Qed.
End Qhc.

Module QhS.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt Qg3 Qhk QmK QaY6 Qab QaG QY Qhc QbV Qb5 Qd6 QhO QaQ Qak Qae Qad Qbo Qbf.
Definition req_args:list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition YcxQ:=match YcxO with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma YcxR {F}(s sys:state 64 F)bo:
mapped s ->Yn9 s bo(w2n bo+88)[(64,n2w 0)] ->reached YcxO s sysbody sys ->
exists u arr,reached YcxO s YcxQ u/\reached YcxQ u sysbody sys/\
w2n bo+88<=w2n arr/\Yn9 u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(YcxL BlockAllocate(strlit "reqs")req_args(YcxM(strlit "reqs")56 YcxQ)s sys M eq_refl R)as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(YcxI BlockAllocate s fin req_args pc ls sh(ValWord value)bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs&Args&Look&NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YN8 BlockAllocate)with(strlit "alloc")in Look;rewrite Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en fin(n2w 128) (ValWord value)(proj1 M)eq_refl Run)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
assert(End:w2n bo+88<=w2n value/\w2n value<=w2n Yz).
{ destruct L as(_&_& (base&Ptr&Bound) &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as<-;exact Bound. }
set(next:=Yab value(n2w 128))in*;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yn9 st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(YcxF st sys(Store(Yfn(strlit "bo")56)(Var Local(strlit "reqs")))YcxQ ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(u&Write&Next&Visit).
destruct(YcxJ st u bo _ _ 56(Var Local(strlit "reqs"))value Ls ltac:(apply YaS)ltac:(lia)ltac:(intros j x[E|[]];apply(f_equal fst)in E;cbn in E;lia)Write)as((Bo&Bound&Floor&Fields) &New).
exists u,value;split;[eapply Yn;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x[Pair|Old];[injection Pair as<- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma YcxS {F}(s sys:state 64 F)bo arr:
mapped s ->Yn9 s bo(w2n arr+128)(req_fields arr) ->reached YcxQ s sysbody sys ->
exists t,reached YcxQ s Ywl t/\reached Ywl t sysbody sys/\Yn9 t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(Yfn(strlit "bo")80)(Var Local(strlit "ntx")))Ywl).
destruct(YcxN BlockList(strlit "rls")_ 72 tail s sys bo _(req_fields arr)M eq_refl ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)L R)as(u&_&A&Rest&Lu&_).
destruct(YcxF u sys(Store(Yfn(strlit "bo")80)(Var Local(strlit "ntx")))Ywl ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t&StoreRun&Next&Visit).
exists t;split;[eapply Yn;[exact A|exact Visit]|split;[exact Next|]].
apply(YcxK u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)StoreRun).
Qed.
End QhS.

Module Qg9.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QhW QfX QaB Qb5 QbV Qd6.
Definition YcxT f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(YaG(Ykz "bal_init")YcxT)(functions guestAst)=true/\
checked_spine(Ykz "bal_init")YcxT Yr4=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcxU {F}(s a b:state 64 F):code s=Yi ->
reached Yr4 s Ywl a ->reached Yr4 s Ywl b ->a=b.
Proof. intros C A B;exact(YccF _ _(proj1 builder_spine_checked)Yr4 s a b Ywl(proj2 builder_spine_checked)C eq_refl A B). Qed.
End Qg9.

Module QhU.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD QaY Q7I QfV Qbd Qgt Qhk QeR Qho Qb0 QgU Qav QaXV Qge Qcz Qai Qyu Qkh Qph QjW Qb5 Qd6.
Lemma YcxV {F}(s t:state 64 F)bo limit fields:
mapped s ->Y8 s ->Yn9 s bo limit fields ->evaluate(YO0,s)=(None,t) ->Yn9 t bo limit fields.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Fields)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ycv6 en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YRG _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz&Dom&Word);split;[exact Sz|split;[change(memaddrs mid(bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QhU.

Module QaYe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaD QaN Qgs QaK Qc5 QaG Qbf QaP QiG Qak QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QW8 QaJ4 QaJ3 QaLB QaLC QaIO Qab.
Import lemmas.
Lemma YcxW {F}(s t:state 64 F)pl payload off n out:
Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "o_wd")off ->
Ya s(strlit "nwd")n ->w2n pl+136<dimword 64 ->
evaluate(YbyM,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(YbH s u _ _ _ _(Ybd _ _ _ _ P)V Write)as(_&Word&_).
pose proof(proj1(Ybj _ _ _ _ Write))as L.
assert(Keep:Yc2u 56(match YbyM with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply Yc2z;[lia|first[apply Yc2x|apply Yc2y]|]|apply Yc2v]. }
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_&_&Frame);rewrite Frame;[exact Word|left;rewrite Yq by lia;lia].
Qed.
Theorem YcxX {F}(s t:state 64 F)pl payload len bal wd out:
code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "len")len ->
Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->
w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->
evaluate(Yc91,s)=(Some(panSem.Return out),t) ->
exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows/\memory t(pl+n2w 56)%w=panSem.Word count/\
w2n payload<=w2n rows/\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(YcIU s t pl len bal wd out C P L B W Fit Run)as(_&_&Cnt&_).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Next& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as<-.
rewrite C in Look;destruct(YcIT _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yc6D st z(bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia)Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall k x,k<>strlit "nwd" ->Ya s k x ->Ya b k x)by(intros k x Ne H;unfold b;apply Yat;[congruence|exact H]).
exists(payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(YcxW b last pl payload wd(n2w(w2n(bal-wd)%w/44))out(K(strlit "pl")_ ltac:(discriminate)P)(K(strlit "p")_ ltac:(discriminate)Buf)(K(strlit "o_wd")_ ltac:(discriminate)W)ltac:(unfold b;apply YaS)Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound(w2n bal-w2n wd)44(w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le(w2n bal-w2n wd)44 ltac:(lia));lia.
Qed.
End QaYe.

Module QaYf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaD QaN Qgs QaK Qc5 QaG Qbf QaP QiG Qak QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QaIO QW8 QaJ4 QaJ3 QaLC QaIv QfS.
Import lemmas.
Import QaLD QaGQ QJ Qaa Qad QbK Qdo QaGi QaS Qae QQ QaGM QaYe.
Definition YcxY(mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\w2n base<=w2n rows/\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem YcxZ {F}(s t:state 64 F)pl hp base lo wd bal len out:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n pl+136<=w2n hp ->
Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->
Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
w2n base+w2n len<dimword 64 ->evaluate(YbyP,s)=(Some(panSem.Return out),t) ->
YcxY(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(Yc90 s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)
as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Yc92 b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)
as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
unfold YcxY;rewrite<-Mem;apply(YcxX u last pl base len bal wd out C).
all:first[exact(Inherit(strlit "pl")pl ltac:(discriminate)P)|exact(Inherit(strlit "p")base ltac:(discriminate)Base)|exact(Inherit(strlit "len")len ltac:(discriminate)L)|exact(Inherit(strlit "o_bal")bal ltac:(discriminate)B)|exact(Inherit(strlit "o_wd")wd ltac:(discriminate)W)|assumption].
Qed.
End QaYf.

Module QaYg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaD QaN Qgs QaK Qc5 QaG Qbf QaP QiG Qak QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QaIO QW8 QaJ4 QaJ3 QaZ Qay Qb7 QaIQ QaGV Qhm Qa00 QaGS QaGN QaJ5 QaIU QJ Qaa QaJ6 QaB Qbg QfI Qag QQ QaLA QaLE Qad Qae QaIv QXm Qk7 QaGQ QG.
Import lemmas.
Import QaLF QaLG QaLH QaYf.
Lemma Ycxa {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start Yc9A s ->Yo s hp ->w2n hp<=w2n Yz ->
w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->
Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->
Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(Yc9A,s)=(Some(panSem.Return out),t) ->YcxY(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(YaD YcIZ _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YWp s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcO _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcO _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybj _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybj _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
apply(YcxZ z t pl hp base lo wd bal len out(YQ _ _ _ _ Count(YQ _ _ _ _ Ptr M))ltac:(unfold Yo;rewrite Gz,Gb;exact H)Hi Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap NoWrap Run).
Qed.
Definition Ycxb keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,
mapped start ->mapped s ->reached QG.entry_call start p s ->Yo s hp ->w2n hp<=w2n Yz ->
w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->
w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->YcIb s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->YcxY(memory t)pl base len.
Lemma Ycxc:Ycxb Yc98 Yc99.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(YcIc s Yc98 Vars)as Ready.
destruct(YcIP start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Ycxa start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold Yo;rewrite Gl;exact H)Hi Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap NoWrap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma Ycxd keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
Ycxb(key::keys)p ->Ycxb keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yw9 _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcIb b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit
(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap NoWrap New Tail).
Qed.
Theorem Ycxe:Ycxb[]YcIg.
Proof.
do 4(apply Ycxd;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(Ycxc F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn[Yc98 List.In]in*;tauto.
Qed.

Import QaLF QaLG QeJ.

Lemma Ycxf a e p:Ycxb[]p ->Ycxb[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(YcO _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybj _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YQ _ _ _ _ Put M)R ltac:(unfold Yo;rewrite Gl;exact H)
Hi Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap NoWrap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma Ycxg:Ycxb[]YcIm.
Proof. apply Ycxf,Ycxf,Ycxe. Qed.
Theorem Ycxh {F}(start s t:state 64 F)hp scratch base len out:
mapped start ->mapped s ->reached QG.entry_call start YcIj s ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(YcIj,s)=(Some(panSem.Return out),t) ->YcxY(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(YaD YcIk YcIl _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YWp s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcIl s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ya8 _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(Yao4 _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yo s ptr)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yab hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcIm b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(Ycxg F start b last top scratch hp base len out Ms(YQ _ _ _ _ Call M)Rb);
[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply YaS|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End QaYg.

Module QaYh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaD QaN Qgs QaK Qc5 QaG Qbf QaP QiG Qak QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QaIO QW8 QaJ4 QaJ3 QaZ Qay Qb7 QaIQ QaGV Qhm Qa00 QaGS QaGN QaJ5 QaIU QJ Qaa QaJ6 QaB Qbg QfI Qag QQ QaLA QaLE Qad Qae QaIv QXm Qk7 QaGQ QG.
Import lemmas.
Import QaLF QaLG QeJ.
Import QaLH QaLI QaGX QG6 QaGt Qab Qa3 Qah ProtectedGlobal.
Import GasLimit.
Import QaLJ QaVu QaGl QaGr QaGt QjC QY QaYg QaYf.
Theorem Ycxi {F}(start s t:state 64 F)si pl scratch raw n ret:
mapped start ->reached QG.entry_call start YV8 s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yz ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->
extra.OPT_MMAP(eval s)Ybyg=Some[ValWord raw;ValWord n] ->evaluate(YV8,s)=(Some(panSem.Return ret),t) ->
YcxY(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YrX _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcIs _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(YcIq pl)+32=w2n pl)by(apply YcIr;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Ycxh start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(YcIo start entry z pl(YcIq pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybd inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbH inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybj _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbG(strlit "ssz_offs")_(Ybx(strlit "ssz_offs")6)YcIj eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybyi u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply Yq;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(Ybzt F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows&count&X&Y&Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows/\memory last(pl+n2w 56)%w=panSem.Word count/\w2n raw<=w2n rows/\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End QaYh.

Module QaYi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaHA QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QjJ QjC Qak QoV QaG.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHD Qaj Qk2 Qsj QQb QaHC Qis QaHY QaHZ QaJ8 QaK Qae QaJ9 QaVp QaGX QaN QaGJ Qak Qch QaGZ Qgs QaHA Qaf Qa7 Qab.
Local Opaque guestAst evaluate_decls.
Import QaVv QaYh QaYf.
Definition Ycxj(mem:word 64->word_lab 64) (pl:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\
sourceBase<=w2n rows/\w2n rows+44*w2n count<=w2n pl.
Theorem Ycxk input start final base scratch:
mapped start ->Yc9G input start final base scratch ->sourceBase<=w2n base<=w2n Yz ->
let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in Ycxj(memory final)(Yab si(n2w 96)).
Proof.
intros M(s&t&len&ret&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)BaseLo si.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yab si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Y9c _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yw9 _ _ _ _ V0)as(lo& ->).
destruct(Y9c _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yw9 _ _ _ _ V1)as(vh& ->).
destruct(Y9c _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yw9 _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YcmI start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)
as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(YgF _ _ _ _ Ybyq _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfH _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybyp b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybyg=Some[ValWord raw;ValWord n]).
{ cbn[Ybyg extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yo c pl)by(unfold Yo;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(Ycxi start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(pose proof(w2n_lt pl);lia)Args Ec)as(rows&count&Ptr&Num&Low&End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yz)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QaUh Qav Qau.
Theorem Ycxl input ctxt s0 k s t base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygn s ->evaluate(Ygn,s)=(None,t) ->Yo s base ->
let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in Ycxj(memory t)(Yab si(n2w 96)).
Proof.
intros D At Run H;destruct(Yc14 input ctxt s0 k s t D At Run)as(b&scratch&Hb&Bytes).
unfold Yo in H,Hb;rewrite H in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YciQ(set_clock k s0)s M(Yae _ _ _ D)At)as(hp&fp&sp& (Hp&_) &Low&High&_).
rewrite H in Hp;injection Hp as<-.
exact(Ycxk input(set_clock k s0)t base scratch M(proj2(Yc9H input(set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End QaYi.

Module QhQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QaHx QFN QaLL QaIv QaII QaHv QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUo Qjb Qah QaB QaVA QaV4 QaVB QaVC Qbk QdE QaHE QaYi.
Lemma Ycxm m1 m2 pl:
Ycxj m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->Ycxj m2 pl.
Proof. intros(rows&count&Ptr&Num&Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QaVf Qjp.
Definition YhA {F}(start:state 64 F)(si:word 64) :=
forall ws,Yo(YcC start)ws ->w2n ws+640<=w2n si.
Theorem Ycxn input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygn d ->evaluate(Ygn,d)=(None,c) ->reached YnH c p u ->Yd3 p=true ->
exists si pl fin key b,YhA start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycxj(memory b)pl/\Y9d b pl fin/\Y8 b/\Yb4 b Yc8 Yc7 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjl input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciD input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjs c u p si(w2n fin)Mc Si Floor Path Mark)
as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yak _ _ Post YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciG h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciE _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3H input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
destruct(YciW start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc33 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(Yck8 _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(YcmB start d Ygn M Base(YGx _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yo in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycxl input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycxm(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YcjT c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaL in*;rewrite Gb;exact AtArena|split;[unfold Yb4 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEs start d Ygn M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Ygn,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yak _ _(proj1 mpt_scratch_checks)YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ycik input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycik input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.

Qed.
End QhQ.

Module QaYj.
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
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch Qe6 QaN Qcb Qav QbK.

Import Qc8 Qey Qa9 Qan Qab Qdi QaS Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8 Qam Qay Qa1 Qak QaW0 Qf9 QaW3 QcU Qeq QDd QaW4 Qbk QfC QaVB QDc.
Example state_init_checks_floor:YCI(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycxo {F}(s t:state 64 F)low rv:
mapped s ->YaJ low(globals s) ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return rv),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t rv(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(Yo9 YHz root s u YN7 low(proj2 block_record_floor_checks) (proj1 M)state_init_checks_floor Floor At eq_refl)as(bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last rv eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YAZ,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem Ycxp {F}(s u:state 64 F)high:
mapped s ->YaJ high(globals s) ->reached YcQP s Yem u ->
exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(Ycmk(panLang.Call(Some(None,None))(strlit "state_init")YGo)YcQv s Yem u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(Ycmv z u(proj1(YQ _ _ _ _ Init M))Rest)as<-.
destruct(YbC _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Ycxo(set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End QaYj.

Module QaYk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QaHx QFN QaLL QaIv QaII QaHv QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUo Qjb Qah QaB QaVA QaV4 QaVB QaVC Qbk QdE QaHE QaVg QaVk QaVj QaW2 QaW3 QaW4 QfC Qa9 QaNG QaYi QhQ QaYj.
Theorem Ycxq input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yem u ->
exists si pl(fin bs:word 64),YhA start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\
w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaJ(w2n fin)(globals u) /\Ycxj(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd3 Yem=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjr HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ycxn input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmE b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Ysp v(w2n fin)Yc8 Yc7 out)by(unfold Ysp;change(Ysp b(w2n fin)Yc8 Yc7 out);unfold Ysp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmG v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycms h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ycmt db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxp z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycmu z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmv last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(Ycxm(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.
End QaYk.

Module QaYl.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaX2 QaV4 QaX4 Qfg Qa9 QaX3 QhQ QdE QaYi QaYk.
Theorem Ycxr input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
exists h hdr si pl key bs arr n,YhA start si/\reached QG.entry_call start YxJ h/\
reached YxJ h(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo h hdr/\w2n hdr<=w2n Yz/\Ycz h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\
w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycxj(memory h)pl/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoA h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTC input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycps input ctxt s0 k st D Reach)
as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycxq input ctxt s0 k st D Reach)
as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycq4 st sys pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)
as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yp6 st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yo in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycq0 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QaYl.

Module QaYm.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QdE QMn QaKp QaKo QDg QFu QaKr QaOW Qgo QaOV QcE Qab Qaj QG QaS Qau QGh QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOd Qdb Qay Qa6S Qam QaOi QaOg QaOU QRm Q5F QaKt Qa0 QbL.
Local Opaque guestAst Yi evaluate.
Import QaPA QaP9 Qai QaOj.

Import QaTe QaTg QaTi QfD QaTT QeU QaOf QaKn QaTV QaOV QaOk QaTU Qfo QaTf QaUZ QaTj.
Definition Ycxs(first second:word 64) :DescriptorPairCheck:=
{|accept_pair:=fun _ p n=>p=first/\ n=second|}.
Definition YJx {F}(s:state 64 F)(slot first second:word 64):=
memory s slot=Word first/\memory s(slot+n2w 8)%w=Word second.
Lemma Ycxt {F}(s:state 64 F)slot h first second:
YJx s slot first second<->
@YmU(Ycxs first second)F s slot h 1.
Proof.
split.
- intros(P&N)j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first/\memory s(slot+n2w 8)%w=Word second/\first=first/\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p&n&P&N& -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma Ycxu {F}(row st:state 64 F)key i slot first second:
code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->YJx row slot first second ->
follows_route[binding_tail;seq_first]Yin row indexed_set_call st ->YJx st slot first second.
Proof.
intros C Ix Key Low Room(P&N) (b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")key)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia)Run)as(width&Limit&_&G&Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite Yq by lia;lia);exact N.
Qed.
Theorem Ycxv input ctxt s0 k hdr lower row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yin row ->YcW8 row hdr h ->Ycfd row h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->YoA row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YJx row slot first second ->
evaluate(Yin,row)=(None,t) ->lower<=clock t ->YJx t slot first second.
Proof.
intros D start Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHi _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya4 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yin row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHG _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcVo input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcW6 input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcVn start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbC _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHc setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkC;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgC row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
(Ycff row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcW4 start row Yin M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YJx st slot first second)by(apply(Ycxu row st key(n2w i)slot first second(YP _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YcgA st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVp st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcX _ _ _ _ Inc)as(val&_& ->).
pose proof(Yci2(pair_check:=Ycxs first second)start lower M Base)as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h hdr slot 1 ptr len v Visit Hin(Ycff st h Owned Fst)Ptr Len Good
(proj1(Ycxt st slot h first second)Wst)ltac:(lia)Low Ord Order T Call Time)as(_&After).
exact(proj2(Ycxt mid slot h first second)After).
Qed.
End QaYm.

Module QaYn.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD QaSV QgX QaSZ QaV QaSb QaS7.
Definition after_request_encoding:=match YJP with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Ycxw {F}(s t:state 64 F) (hdr:word 64)ret:
mapped s ->YaJ(w2n hdr)(globals s) ->evaluate(YJP,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached YJP s after_request_encoding u/\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
Yo u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yz/\Ycci u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(YrX _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceE en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a B;apply Older;lia.
Qed.
End QaYn.

Module QaYo.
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
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.

Import Parameters.
Import QaT4 QaTQ QaT3 QaTP QaSi QaSR QaOO Qcb QPa Qa3 ProtectedGlobal QaOS QaNo QaSO Qab Qav QcE Qcz Qai QaON QJ.
Import QaTS QaOK Qyg.
Definition Ycxx {F}(s t:state 64 F) (hdr:word 64):=
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem Ycxy {F}(s t:state 64 F)h hp hdr live kinds node ret:
mapped s ->Y8 s ->Yd2 s h hp live kinds ->YmE s h live kinds ->live node ->
Ya s(strlit "node")node ->w2n hdr<=w2n h ->Yb4 s Yc8 Yc7 YG ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(Ycey s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)
as(fr&head&post&next&At&Loop&Stack&Frames&Grow&PH&DH&AH&Older&Exit).
pose proof(YcfT head post h next hdr fr[fr]live kinds
(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(YcfR s head _(proj1 M)At Lay)Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_&_&_&_&_&_&Room&_);lia.
Qed.
Theorem Ycxz {F}root(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start(Yh guestFn_node_rlp)s ->
Yd2 s h hp live kinds ->YmE s h live kinds ->live node ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros M Low(Runtime&Arena)At Pool Typed In Nd E.
destruct(YcVW root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
pose proof Pool as(_&_&_&Hp&_);destruct(Runtime s hp At Hp)as(Cap&Lay).
destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:Ycxx en z hdr).
{ apply(Ycxy en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End QaYo.

Module QaYp.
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
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import list.
Import QaSJ QcE Qad QaZ Qay.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].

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
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import QcE Qcb Q3F QaN ProtectedGlobal Qa3 QQ7 Qay.
Definition header_keccak_args:list(exp 64):=[Ykn(strlit "pl")64;Ykn(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).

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
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaSc Qcb QcE Qad QaYo QaX9 QaSK.
Theorem Ycy0 {F}(s t:state 64 F)base hp n dst hdr:
mapped s ->YJC s YOO YQ6 ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
Ycci s base n(w2n hp) ->w2n YG<=w2n hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\Ycxx s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by lia.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycdn entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)
Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem Ycy1 {F}(s t:state 64 F)hdr dst ret:
mapped s ->Yb4 s Yc8 Yc7 YG ->
Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
Ycxx s t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit E.
destruct(YaD(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(YhE _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Ykn(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbC _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Ykn(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Ykn(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yg0 s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(Ybmn s u(Ykn(strlit "pl")64)(Ykn(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem Ycy2 {F}(s t:state 64 F)base hp n rh bh hdr ret:
mapped s ->YJC s YOO YQ6 ->Yb4 s Yc8 Yc7 YG ->
Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
Ycci s base n(w2n hp) ->w2n YG<=w2n hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
Ycxx s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(YaD(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(Ycy0 s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G&Tu).
pose proof(YhE _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb4 u Yc8 Yc7 YG)by(unfold Yb4;rewrite G;exact Layout).
pose proof(Ycy1 u t hdr bh ret(YQ _ _ _ _ Hash M)LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End QaYp.

Module QaYq.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs QbL QaOV QaKt QcE.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qds QaOj QaOi Q5F QRm QaOk QaPB QaP9 Qai.

Import Qgz Qau Qaj Qad QaN QaTU QgJ QaTc QaTV QeU QfD QaSi QaRr QaKo QyM Qdl QaYm QaTe QaTj QaUZ.
Theorem Ycy3 input ctxt s0 k head t hdr mark lower arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YuW head ->YcW8 head hdr mark ->Ycfd head mark ->
Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->YoA head arr mark n ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->YxG start hdr arr) ->w2n hdr<=w2n mark ->
YJx head slot first second ->w2n slot+16<=w2n mark ->YxG start hdr slot ->
evaluate(YuW,head)=(None,t) ->lower<=clock t ->YJx t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Ycc6 start mark hdr lower M(Yae _ _ _ D)Low Prior Saved)as Writes.
pose proof(YcgF input ctxt s0 k hdr lower D(Yci3 start lower M(Yae _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached YuW head YuW s ->YcW8 s hdr mark ->
Ycfd s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoA s arr mark n ->
YJx s slot first second ->evaluate(YuW,s)=(None,t) ->YJx t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yin,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yin,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yin eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YceH input ctxt s0 k(dec_clock s)hdr arr D M(Yae _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct(YceH input ctxt s0 k(dec_clock s)hdr arr D M(Yae _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))as(key&K&Safe).
destruct(YceH input ctxt s0 k(dec_clock s)hdr slot D M(Yae _ _ _ D)Row(proj1(proj2 Tree))SlotOrder)as(key' &K' &Safe');rewrite K in K';injection K' as<-.
pose proof(Ycxv input ctxt s0 k hdr lower(dec_clock s)u mark arr n(w2n ix)key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph&Tab&Hm);pose proof(YcWo input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybk(strlit "slice_arr")Yin eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybk(strlit "n")Yin eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv Typed0 Arr Count V Initial Loop).
Qed.
End QaYq.

Module QaYr.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qck QaT QcP QaM Qi0 Qao QqC QHd QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qws QZ QaS QEQ QdE Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM.
Import Q3F QaN ProtectedGlobal Qa3 Qa1 Qa8j QaG.
Definition publish_root_digest:=match YcVQ with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Import QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qam Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL.

Import QaTR QaSi QaSR Qav QaOO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Definition allocate_root_digest:=match YcVQ with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import QaYo QaTS QaOK Qyg.
Theorem Ycy4 {F}(s t:state 64 F)hdr node dst len ret:
code s=Yi ->Yb4 s Yc8 Yc7 YG ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
Ycxx s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(YhE _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbH u v _(Var Local(strlit "h"))_ dst(Ybd u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybj _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(YlZ v t _ _ _ Dv Done)as[-> ->].

intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(Ybmn s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.

Theorem Ycy5 {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=Yi ->Yb4 s Yc8 Yc7 YG ->
Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdT(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb4 en Yc8 Yc7 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc8));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc7));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ycy4 en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yz);lia)Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite(K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.

Theorem Ycy6 {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start YcVQ s ->
Yd2 s h hp live kinds ->YmE s h live kinds ->live node ->Ya s(strlit "node")node ->
Ycz s hdr ->evaluate(YcVQ,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycxz root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(YcfX root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(Ycy5 after last hdr node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
End QaYr.

Module QaYs.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QRm QPa Qyg QaOP QaOQ Qdb QlJ Qay QaOM Qam QaKr QDg.

Import QG6 QaTS QaOG QaOI QaSi Qo4 QaOL QaYr QaYo QaTT.
Theorem Ycy7 {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start(Yh guestFn_node_hash)s ->Yd2 s h hp live kinds ->
YmE s h live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzc s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVQ en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycxx en last hdr);apply(Ycy6 root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Definition Ycy8 {F}(s t:state 64 F)(hdr dst:word 64):=
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->
(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem Ycy9 {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start nonempty_root_hash s ->
Yd2 s h hp live kinds ->YmE s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycy8 s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycxx en z hdr).
{ exact(Ycy7 root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaD copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(YlZ u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
pose proof(Qex.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.


Theorem YcyA {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->YcfW origin start ->reached origin start(Yh guestFn_mpt_root)s ->
YE9 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycy8 s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit T E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFO s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(YnV _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(Ycy9 origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.


Theorem YcyB {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->YcfW origin start ->reached origin start index_root_tail s ->
YE9 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->Ycz s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycy8 s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YbC _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkC _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcyA origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVK(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YlZ released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QaYs.

Module QaYt.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaOO QaOP QaOR QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy.


Import QaTU QaTT QaTS Qcz QaON Qai QfW QaYm QaYq QaYs QaYo QaTV QgJ Qgz QaTe QaUa Qha QaUZ.
Theorem YcyC input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9C s initial arr n ->(0<n ->YxG start hdr arr) ->
YxG start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n initial ->YJx s slot first second ->
YaJ(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst ->
(w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YJx t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YrX _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YrX _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFK inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHa start u M B(Yn _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:Ycz u hdr).
{ apply(Yp6 s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq YuW index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YuW,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ YuW eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcW8 head hdr mark).
{ split;[exact(YcJg u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s YuW head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(Ycc7 input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi&Arr0&N0&Bound&Size&V0).
unfold Yo in Hi;rewrite Hp in Hi;injection Hi as<-.
assert(Call:Y9C s mark arr n)by(unfold Y9C;auto 8).
destruct(Ycfy s head mark arr n Call Keys Old)as(Ah&Nh&Vh).
assert(Phead:YJx head slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia. }
pose proof(Ycy3 input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv
(Ycg5 head mark Owned)Ah Nh Vh Bound Size Order Low Phead ltac:(lia)SlotOrder Loop Clk)as Ppost.
pose proof(Yci4 input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:Ycz post mark)by(apply(Yp6 post post hdr mark Tpost Low);auto).
assert(EndFrame:Ycy8 post final mark dst).
{ apply(YcyB index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Ycfg start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (Ycff post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybk(strlit "out")YuW eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybk(strlit "mark")YuW eq_refl head post None Loop Logic.I);exact Mark. }
change(YJx final slot first second);destruct Ppost as(P1&P2);split;rewrite EndFrame;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem YcyD input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9C s initial arr n ->(0<n ->YxG start hdr arr) ->
YxG start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJx s slot first second ->
YaJ(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YJx t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark&Hp&Low&Cap).
destruct Call as(Initial&Rest);unfold Yo in Initial,Hp;rewrite Hp in Initial;injection Initial as<-.
eapply(YcyC input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);
try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End QaYt.

Module QaYu.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD QaV Qgz QaTc QaTV QgJ QeU QaYt QaYm QaUa.
Theorem YcyE input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
YaJ(w2n hdr)(globals pre) ->Ycz pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yz ->Ya pre(strlit "wr")wd ->
Yo pre mark ->eval pre(Ykn(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykn(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->YxG start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoA pre arr mark n ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YxG start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJx pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre YwE b/\
evaluate(YwE,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaJ(w2n hdr)(globals b) /\locals b=locals pre/\Ycz b hdr/\YJx b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")YcUc)YwE pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre YwE b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(YhE _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Ycc9 pre b YcUc(w2n hdr)C Floor Call)|]]]].
split;[exact(YhE _ _ _ _ Call)|].
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykn(strlit "pl")32;Ykn(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y9C entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Ycfi input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(Yci4 input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YcyD input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QaYu.

Module QaYv.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ QaOH QgB QaNl QaK QaOI QaOJ Qmd Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD Qae Qaw QcX QaRu QaRv QaRw QgX QaSY QaSV QaV Qgz QaTV QgJ QaTb QaYm QaYt.
Theorem YcyF input ctxt s0 k s t hdr wd(n:N)ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YwE s ->YaJ(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->
eval s(Ykn(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YxG start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJx s slot first second ->evaluate(YwE,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached YwE s YJP u/\evaluate(YJP,u)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals u) /\YJx u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ycfz s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)
as(base&top&b&last&Hit&Phase&Arr&Nn&Wb&Hp&Before&Range&Limit&Prefix&Old&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")args)YJP b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached YwE s YJP u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Ywc _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaJ(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Ycc9 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y9C entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(Ycfx b base top n Prefix);[destruct Tab as(bs&tab&_&_&L&Lo&Hi&_);lia|exact Limit]. }
assert(Pb:YJx b slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
eapply(YcyD input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields(fun _=>or_introl Before)SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaYv.

Module QaYw.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ QaOH QgB QaNl QaK QaOI QaOJ Qmd Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD Qae Qaw QcX QaRu QaRv QaRw QgX QaSY QaSV QaV Qgz QaTV QgJ QaTb.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y9C entry mark arr n ->(0<n ->YxG start hdr arr) ->Ycfh entry hdr lower.
Import QaUc QaSY Qha QaYv QaYm Qgz.
Theorem YcyG input ctxt s0 k s t hdr wd ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YwE s ->YaJ(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YxG start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJx s slot first second ->
evaluate(YwE,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached YwE s YJP u/\evaluate(YJP,u)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals u) /\YJx u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YceB s t hdr wd ret Ms Floor W E)as(base&top&count&b&last&Hit&Phase&Read&Arr&Nn&Wb&Hp&Range&Limit&_).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")args)YJP b last ret eq_refl Phase)as(u&Call&Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "slice_arr")base/\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(Yci9 entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(YcyF input ctxt s0 k s t hdr wd(w2n count)ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QaYw.

Module QaYx.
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
Import Qau Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan QaYu QaYm QaN QY QU QaYi QaYv QaYw.
Theorem YcyH input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf0 en ->Yo en hdr ->w2n hdr<=w2n Yz ->Ycz en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) ->w2n arr+16*n<=w2n hdr ->
YoA en arr hdr n ->YJx en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->
YxG start hdr slot ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre b last,reached Yf0 en indexed_transactions pre/\reached indexed_transactions pre YJP b/\evaluate(YJP,b)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals b) /\YJx b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V(Row0&Num0)SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcU9 start en M(Yae _ _ _ D)Site)as Layout.
destruct(YcdX en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcU6 en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(YcdY p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(Yn _ _ _ _ _ _ At Next)as To;pose proof(Yn _ _ _ _ _ _ Site To)as Here.
destruct(YccH en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(YcdW en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&B).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YceG en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ycg2 pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:YoA pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Yqj in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycfv hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaO _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:YJx pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
destruct(YcyE input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))
as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(Yn _ _ _ _ _ _ Here Path)as Hb.
destruct(YcyG input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt Yz);lia)Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))
as(u&last' &More&Finish&Fl&Pu).
exists pre,u,last';split;[exact To|split;[exact(Yn _ _ _ _ _ _ Path More)|auto]].
Qed.
End QaYx.

Module QaYy.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc Qhe Qhg QgW Qgo Qai QQ7 Qg5 QaSZ QaSV QaSc QaX6 QaX7 QaX8 QaXA QaXB QfX Qe6 QaV QPa QaN Qgz QeU QaYm QaYn QaYp QaYi QhQ QaYx.
Theorem YcyI input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf0 en ->Yo en hdr ->w2n hdr<=w2n Yz ->Ycz en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) ->w2n arr+16*n<=w2n hdr ->
YoA en arr hdr n ->YJx en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->
YxG start hdr slot ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
YJx fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YcyH input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)
as(pre&b&lastb&To&Hit&Phase&Fb&After).
pose proof(Yn _ _ _ _ _ _ To Hit)as PB.
pose proof(Yn _ _ _ _ _ _ Site PB)as Bs.
destruct(Ycxw b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)
as(base&hp&m&u&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&_&Keep).
pose proof(Yn _ _ _ _ _ _ Bs HitU)as Us.
pose proof(Yn _ _ _ _ _ _ Hit HitU)as PU.
pose proof(YcqD pre u(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(YcqL true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(YcqL false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
pose proof(Ycy2 u lastu base hp m rh bh hdr ret(path_mapped _ _ _ _ M Us)
(Ycq9 start u M(Yae _ _ _ D)Us)(YcqA start u M(Yae _ _ _ D)Us)
Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yz);lia)BL ltac:(pose proof(w2n_lt Yz);lia)Prefix ltac:(lia)U)as Out.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YTQ YcqB YccG Closed Yf0 Spine en u after_request_encoding(proj1 Me) (Yn _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(Yrs _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yy in Data;injection Data as Mem G.
destruct After as(P&N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End QaYy.

Module QaYz.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaX2 QaV4 QaX4 Qa9 QaX3 QhQ QdE QaYi QaYk QcD Qaz Qfx QaY Qea Qbr Qch Qfg.
Definition YcyJ:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition YcyK(p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:
unique_route YcyJ YcyK Yem YxJ/\
spine_check YcyJ YcyK YcyK Yem=true/\
Qag.Ylx no_reads(before_mark YcyK Yem)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcyL input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->
exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yo h hp/\
w2n(YE bs)+64<=w2n hp/\Yr1 h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct header_scan_checked as(U&Check&Read).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Ycn8 input ctxt s0 k st D Origin)as(bs&hp&G&H&Bound&Layout).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Yf5 _(@Yg5 _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact Bound|]]].
apply(Ycn7 st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaYz.

Module QaZ0.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhQ QaYl QaYy QaYi QaYm QaYz Qfx Qaz.
Theorem YcyM input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists h hdr ret fin si pl bs,YhA start si/\reached QG.entry_call start YxJ h/\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in
reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\
YaJ(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\Ycz out hdr/\memory out si=Word pl/\Ycxj(memory out)pl/\w2n(YE bs)+64<=w2n hdr/\Yr1 out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ycxr input ctxt s0 k sys D Root)
as(h&hp&si&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).

destruct(YcyL input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yo in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaT _ _(proj1 header_excludes_system)Yf0(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Yf0,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start Yf0 entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YxG start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(YcyI input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(YcqO entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(Yf0,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs|].
split;[exact(YcqN input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(Ycxm(memory h)(memory fin)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(Ycn7 h _ bs Layout).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros a Lo Top;apply Keep;lia.
Qed.
End QaZ0.

Module QaZ1.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QaZ0 QhQ QaYi.
Definition YcyN {F}(s:state 64 F)(si pl:word 64) :=
memory s si=Word pl/\Ycxj(memory s)pl.
Lemma YcyO {F}(s t:state 64 F)si pl(hi:word 64):
YcyN s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->YcyN t si pl.
Proof.
intros(Obj&Slice)Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(Ycxm(memory s)(memory t)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hi);lia.
Qed.
Import Qfx Qaz.
Theorem YcyP input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists s hdr si pl bs,reached QG.entry_call start Ym4 s/\reached Ym4 s(Yh guestFn_process_unchecked_system_transaction)sys/\
Y8 s/\YaJ(w2n hdr)(globals s) /\Ycz s hdr/\Ya s(strlit "si")si/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YhA start si/\
w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcyN s si pl/\w2n(YE bs)+64<=w2n hdr/\Yr1 s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcyM input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(h&hdr&ret&fin&si&pl&bs&Digit&Bind&At&End&Si&Front&Gap&PlHi&BsHi&Floor&Bs&Tab&Obj&Slice&KeyEnd&Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip YpT)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycq2 panLang.Skip YpT out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcsT start out sys hdr lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)
as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(YcsW start v sys hdr M Visit Rest Av Fv Tv)
as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yak _ _(proj1 block_pointer_after_init)Ym4 last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(YcyO out last si pl hdr(conj Obj Slice)Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(Ycn7 out last bs Group).
+rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QaZ1.

Module QaZ2.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam QdE QGh Qan Qcb QfO QBC Qla Qqh QaKm QaTn QaH7 QaV9 Qjp QdJ QaVe Qa9 Qg3 Qfz.
Example validation_before_workspace_exclusion:
List.forallb(YaG(Ykz "validate_header")Ydj)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcyQ {F} a b(s u:state 64 F)p:code s=Yi ->
Ykz "validate_header" (Seq a b)=false ->excludes_site(Ykz "validate_header")Ydj a=true ->
Ykz "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem YcyR {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhq=Some(ValWord(n2w 0)) ->
Ykz "validate_header" p=true ->reached QG.entry_call start p u ->
exists ws,Yo(YcC start)ws/\FLOOKUP(globals u)Yhq=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YfX(Seq Yml(Seq YmS(Seq mpt_ssz_start(Seq YCF YEz)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcyQ YfX _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(YxV entry a M0 Base Mem)as Aa.
destruct(YcyQ Yml _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcyQ YmS _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcyQ mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcyQ YCF _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(YQ _ _ _ _ Mpt Md)as Me.
change(reached(Seq YbeY after_workspace)e p u)in T5.
destruct(YcyQ YbeY _ e u p(proj1 Me)eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(YYz,a)=(None,e))by(unfold YYz;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(Ybec _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhq=Some(ValWord(n2w 0))).
{ rewrite(Ybed YYz _ _(proj1 Ma)eq_refl Before),(Ybed YfX entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybea e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QaZ2.

Module QaZ3.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ Qay Qjp QaZ1 QaZ2 QaXw QhQ Qfx Qaz.
Theorem YcyS input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists out hdr si pl bs,reached QG.entry_call start Yoo out/\reached Yoo out(Yh guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals out) /\Ycz out hdr/\Ya out(strlit "si")si/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcyN out si pl/\w2n(YE bs)+64<=w2n hdr/\Yr1 out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcyP input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hdr&si&pl&bs&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T&Si&B&Digit&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcyR start s Ym4 M(Yae _ _ _ D) (YGx _ _ D)eq_refl Visit)
as(ws&HpW&W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsj start s M(Yae _ _ _ D)Visit)as Sc.
change(reached(Seq YJK Yoo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YJK _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJK,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxh en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Normal)]]. }
assert(Writes:Ycse en ws)by(exact(Ycug start en ws M At W)).
destruct(Ycsf en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(Ycsg en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(Yxh,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
*apply(YcyO s(set_locals(locals s)mid)si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
*apply(Ycn7 s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End QaZ3.

Module QaZ4.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qav Qah Qdo QnF Qgh QcX QaZ1 QaZ3 Qfg Qfx Qaz.
Theorem YcyT input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists t hdr si pl bs,reached QG.entry_call start Yy6 t/\reached Yy6 t(Yh guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals t) /\Ycz t hdr/\Ya t(strlit "si")si/\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcyN t si pl/\w2n(YE bs)+64<=w2n hdr/\Yr1 t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(YcyS input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hdr&si&pl&bs&Site&Next& (floor&Ptr&Low&High) &Table&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuk start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycui _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdO _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2j)Yoo s Yy6 t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2j(Ykz "execute_block")Yaul Yy6)by(exact(proj2(proj2 U))).
rewrite(Yl6 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(Ykz "execute_block")Yoo,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr0 s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpB _(YsE _)_(YbJD _) (before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yp6 s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold Ya;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+apply(YcyO s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+apply(Ycn7 s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End QaZ4.

Module QeQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QY.
Open Scope N_scope.

Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=
Ya s(strlit "pl")pl/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl/\w2n pl+64<=w2n bs/\
sourceBase<=w2n rows/\w2n rows+44*w2n n<=w2n bs/\Yj s pl 48=panSem.Word rows/\Yj s pl 56=panSem.Word n.
End QeQ.

Module QaZ5.
Import QaV Qac Qbf Qc5 Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaZ4 QaZ1 QcX QdR QaD QaZ QaYi QeQ QbV QaX3 QgY QaN QY.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:
Ya entry(strlit "si")si ->YcyN entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached YiK entry(Yh guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached YiK entry Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\
Yl s=Yl entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>
destruct(Yg0 _ _ _ Read)as(w& ->);destruct(YKK _ _ _ _ Read)as(x&X&W);
unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaS]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qfx Qaz.
Theorem YcyU input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists s hdr pl rows n bs,reached QG.entry_call start Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals s) /\Ycz s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Yr1 s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcyT input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yn5 Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start YiK entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[exact(Yn _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(Yr1(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaJ(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+change(Ycz(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaT _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfb _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaZ5.

Module QhM.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QbV Qg3 Qhk QeQ QaXx QaO Qgt Qbf QaK Qdd.
Lemma YcyV {F}(s t:state 64 F)pl rows n bs:
withdrawal_inputs s pl rows n bs ->
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n bs ->memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros(P&B&Lo&Hi&R&N&X&Y)L G W;split;[unfold Ya;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold Yj in*;rewrite !W by(rewrite Yq;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition YcyW {F}(s t:state 64 F)(hdr:word 64):=
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma YcyX {F}(s u t:state 64 F)hdr:
YcyW s u hdr ->YcyW u t hdr ->YcyW s t hdr.
Proof. intros(P&B&M)(Q&C&N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition YcyY(p:prog 64):=forall F(s sys:state 64 F)hdr bo,
mapped s ->YKr s hdr bo ->reached p s sysbody sys ->
exists t,reached p s Ywl t/\reached Ywl t sysbody sys/\YKr t hdr bo/\YcyW s t hdr.
Lemma YcyZ:YcyY Ywl.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma Ycya off value q:off<88 ->YcyY q ->YcyY(Seq(Store(Yfn(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system) (Store(Yfn(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(Ycus _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(YQ _ _ _ _ E M)as Map;set(after:=st)in*end.
assert(Wt:YcyW s after hdr).
{ destruct Layout as(Bo&Low& (hp&H&End&Cap) &Tab);destruct(Ybj _ _ _ _ Run)as(L&G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(YrW s after(Yfn(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(Ydx _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(YcyX _ _ _ _ Wt Last)))].
Qed.
Lemma Ycyb k key sh args q:YUQ(YN8 k)=true ->key<>strlit "pl" ->YcyY q ->
YcyY(DecCall key sh(YN8 k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Yfb _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Ycur k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YQ _ _ _ _ E M)as Map;pose proof(Ycuq k _ _ _ _ _ _ _(proj1 M)C E)as G;
destruct(Ycuo k _ _ _ _ _ _ _(w2n bo+88)(Ycup(w2n bo+88)(memory s))M C(proj1(proj2(proj2 Layout)))ltac:(auto)ltac:(intros a A;reflexivity)E)as(_&Mem)end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in*end.
assert(Wt:YcyW s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(YcyX _ _ _ _ Wt Last)))].
Qed.
Theorem Ycyc:YcyY Yr4.
Proof. repeat first[apply YcyZ|apply Ycya;[vm_compute;reflexivity|]|apply(Ycyb BlockAllocate);[reflexivity|discriminate|]|apply(Ycyb BlockList);[reflexivity|discriminate|]]. Qed.
End QhM.

Module QaZ6.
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
Import Qau QY QU Qaw Qak Qdm Qan Qc8 QcE QbV QaXF QQt QaRR Qav Qcb QeQ QZ Qac QcX QhM.
Lemma Ycyd {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->w2n hdr<=w2n hp ->
evaluate(Ytp,s)=(None,a) ->evaluate(YpW,a)=(None,t) ->YcyW s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YQ _ _ _ _ Alloc M)as Ma.
destruct(Ysj s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(Ycb8 s a(strlit "bo")88(proj1 M)Alloc)as Mem.
assert(La:locals a=locals s)by exact(Yauj _ _ _ _ _ Alloc).
destruct(YbC _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y4L a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body)as(Globals&Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma Ycye {F}(s a t:state 64 F)pl rows n bs hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->w2n bs<=w2n hp ->
withdrawal_inputs s pl rows n bs ->
evaluate(Ytp,s)=(None,a) ->evaluate(YpW,a)=(None,t) ->
withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(Ycyd s a t bs hp fp sp M P O Low Alloc Clear)as(Pl&Bs&Keep).
exact(YcyV s t pl rows n bs W Pl Bs Keep).
Qed.
End QaZ6.

Module QhX.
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
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaXy QaXz QbV Qho QLU Qcz Qai Qyu Qkh Qph QjW QaZ5 QaZ6 QeQ QQt Qdt Qa5o QB7 QZ Qae QaXF QaH.
Import alignment.
Import QhO.


Import Qfx Qaz.
Theorem Ycyf input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists t hdr bo hp fp sp pl rows n bs,reached QG.entry_call start Yr4 t/\reached Yr4 t(Yh guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaL t hp fp sp/\YbI hp fp sp/\Ycz t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yan t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr/\Yr1 t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(YcyU input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&pl&rows&n&bs&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Ytp,_)=(None,_),B:evaluate(YpW,_)=(None,_) |- _=>destruct(Ycuz _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);
pose proof(Ycye _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ycyd _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(Ytp,s)=(None,?allocated),Clear:evaluate(YpW,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);
exact(Ycv9 allocated t bo(proj1(YQ _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7f;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:Yr1 t bs).
{ apply(Ycn7 s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End QhX.

Module Qfr.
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
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD QaY Q7I QfV Qbd Qgt Qhk QeR Qho Qb0 QgU Qav QaXV Qge Qcz Qai Qyu Qkh Qph QjW Qb5 QhM QeQ.
Import alignment.
Definition YTc {F}(s:state 64 F)(floor:N):=
exists lo buf stop,floor<=w2n lo/\Yo s stop/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yz/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf YvL.
Lemma Ycyg {F}(s t:state 64 F)floor:
mapped s ->Y8 s ->YaJ floor(globals s) ->evaluate(YO0,s)=(None,t) ->
YTc t floor/\exists lo,floor<=w2n lo/\YcyW s t lo.
Proof.
intros M(hp&fp&sp&P&O) (old&Ptr&End&Hi)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ycv6 en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&BufAl&Space&Buf&Tables&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YRG _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End Qfr.

Module QaZ7.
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
Import Parameters SourceSemantics.
Import QDC Qa1 QaDM QdI QiZ Qay QcS Qnu Qex.
Definition Ycyh source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem Ycyi {F}(s t:state 64 F)blob len source length:
mapped s ->Ya s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate((Ycyh source length),s)=(None,t) ->
w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdH s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YAF(Ycyh source length)eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(YhE _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbiW _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbhJ en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(Qex.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (source)length(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaZ7.

Module QaZ8.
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
Import QLF QaNy QaO1 Qae Qad QaD Qa0 Qay QaZ7 QaS2 QaB QZ QJ Qq4 QaYE Q4K QMB QU.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition Ycyj:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition Ycyk:=match append_body with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition Ycyl:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(Ycyh(loc "data")(loc "n"))Ycyk).
Lemma Ycym {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem Ycyn {F}(s t:state 64 F)hp len ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")len ->
evaluate(append_body,s)=(Some(panSem.Return ret),t) ->
exists(pub fin:state 64 F)(next:word 64),evaluate(Ycyk,pub)=(Some(panSem.Return ret),fin) /\
memory t=memory fin/\globals t=globals fin/\globals pub=globals s|+(strlit "heap_ptr",ValWord next) /\
memaddrs pub=memaddrs s/\be pub=be s/\
Ya pub(strlit "blob")hp/\Ya pub(strlit "n")len/\
w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yz/\
forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s Ycyj=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(Ybd s _ _(n2w 8)Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[Ycyj]Ycyl,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z size val(proj1 M)eq_refl Call)as(p&Ptr&Bound&Limit& -> &Mem&Gb)end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call M)).
assert(Lb:locals b=locals s|+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp size)))in Gb.
destruct(Ydq(StoreByte(loc "blob")(loc "type_byte"))_ _ _ _(fun a b w=>Ycym a b _ _ w)Payload)as(u&Tag&More).
destruct(YaD(Ycyh(loc "data")(loc "n"))_ _ _ _ eq_refl More)as(pub&Copy&End).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YEE(loc "blob")(loc "type_byte")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&TagFrame).
assert(Bu:Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(Ycyi u pub hp len(loc "data")(loc "n")(YQ _ _ _ _ Tag Mb)Bu Nu Hi Copy)as(Small&Lp&Gp&CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(Yab hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(YQ _ _ _ _ Copy(YQ _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold Ya;rewrite Lp;exact Bu|split;[unfold Ya;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaZ8.

Module QaZ9.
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
Import QaO0 QaNy QaK QaG Qa0 QaZ Qbf QaZ8 QaH QaQ Qc6 Qak Qab Qac QaD QZ Qay QY.
Lemma Ycyo {F}(s:state 64 F)bo off w:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo off w ->
eval s(Yba(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D&W);unfold Yba;cbn[eval];rewrite(Ydx _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(Yj s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition Ycyp(extra:bool):exp 64:=Op asm.Add
([Yba(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then[Const(n2w 8)]else[]).
Lemma Ycyq {F}(s:state 64 F)bo base idx extra:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 56 base ->Ya s(strlit "k")idx ->
let slot:=(base+idx*n2w 16)%w in
eval s(Ycyp extra)=Some(ValWord(if extra then(slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(Ycyo _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc Ycyp List.app eval extra.OPT_MMAP];
rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Ycyr {F}(s t:state 64 F)bo base idx blob bytes rv:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yan s bo 56 base ->Yan s bo 64 idx ->Ya s(strlit "blob")blob ->Ya s(strlit "n")bytes ->
let slot:=(base+idx*n2w 16)%w in(bo+n2w 56)%w<>slot ->
evaluate(Ycyk,s)=(Some(panSem.Return rv),t) ->
globals t=globals s/\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Writes& ->).
change(eval s(Yba(strlit "bo")64)=Some v)in Read;rewrite(Ycyo _ _ _ _ B Count)in Read;injection Read as<-.
set(b:=set_var(strlit "k")(ValWord idx)s)in*.
assert(Id:Ya b(strlit "k")idx)by apply YaS.
destruct(YcO _ _ _ _ _ _ Writes)as(u&S0&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(z&S8&More).
destruct(YcO _ _ _ _ _ _ More)as(last&SN&End).
destruct(Ybj _ _ _ _ S0)as(Lu&Gu);destruct(Ybj _ _ _ _ S8)as(Lz&Gz);destruct(Ybj _ _ _ _ SN)as(Lw&Gw).
assert(BlobB:Ya b(strlit "blob")blob)by(apply Yat;[discriminate|exact Blob]).
destruct(YbH _ _ _(loc "blob")_ _(Ycyq b bo base idx false B Array Id)BlobB S0)as(_&W0&F0).
assert(Au:Yan u bo 56 base).
{ destruct Array as(D&W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold Yj;rewrite F0 by exact Apart;exact W]. }
assert(Nu:Ya u(strlit "n")bytes)by(unfold Ya;rewrite Lu;apply Yat;[discriminate|exact Nn]).
destruct(YbH _ _ _ _ _ _(Ycyq u bo base idx true ltac:(rewrite Gu;exact B)Au ltac:(unfold Ya;rewrite Lu;exact Id)) (Ybd u _ _(n2w 1)Nu)S8)as(_&W8&F8).
destruct(YbH _ _ _ _ _ _(Ydx z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (Ybd z _ _(n2w 1)ltac:(unfold Ya;rewrite Lz,Lu;exact Id))SN)as(_&Wn&Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End QaZ9.
