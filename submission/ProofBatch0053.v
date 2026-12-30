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
Module QhJ.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK Qay QaXg QaXy.
Theorem Ycun input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out hdr,reached QG.entry_call start Yow out/\reached Yow out(Yi guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals out) /\YcA out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycsq input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&out&hdr&ws&Root&W&Visit&Next&Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(Ycum start en ws M Root W))]].
Qed.
End QhJ.
Module Qht.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z Qau Qg7 QgX QgY Qd9 Qbp Qcf Qfj QaXX Qcw Qai QyB Qkp Qpw QjL.
Theorem Ycuo:Ycs8 YcrB Yow Yzb.
Proof. unfold YcrB;repeat first[apply YcsB|apply Ycs9;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition Ycup(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f[panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem Ycuq {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yow s ->lower<=clock s ->Y8 s.
Proof. intros M B Prior Saved At Cut;eapply(YkO Ycup start s Yow lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qht.
Module QhM.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag Qdk QnP Qf4.
Theorem Ycur input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hdr,reached QG.entry_call start Yzb t/\reached Yzb t(Yi guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals t) /\YcA t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycun input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Site&Next& (floor&Ptr&Low&High) &Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuq start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycuo _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdJ _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&_);destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
exists t,hdr;split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpQ _(YsP _)_(YbJE _) (before_mark(YkG "execute_block")Yow)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
apply(Yqk s t hdr hdr Table(N.le_refl _)).
- rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yar _ _(proj1 Qfj.block_pointer_after_init) (before_mark(YkG "execute_block")Yow,s)(proj1 Ms)eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr5 s last hp fp sp Ms P O Run);lia.
Qed.
End QhM.
Module QaXz.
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
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Qa7h Qdd Qa3B Qfv.
Import Qfs Qaw Qad Qg1 Qae QaCn Qbc QaEo Qlj QaP QaDh QaDj QaS Qdk QeM QnP Qf4 QlD.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition YOw k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition Ycus:=Yqn Ybcc(strlit "lst_new").
Lemma Ycut {F} low:@YsC(YaJ low)F Ycus.
Proof. exact(@YCP _(YsP low)F Ybcc(strlit "lst_new") (Ybcd low)). Qed.
Lemma Ycuu {F}k(s t:state 64 F)args pc ls sh ret low frame:mapped s ->QJ.entry_call s(YOw k)args pc ls sh ->YaJ low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaJ low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs&Args&L&Tick);rewrite(proj1 M)in L.
split.
- apply(Ycut low(YOw k)ltac:(destruct k;vm_compute;reflexivity)vs pc ls sh L(dec_clock s)t ret M Floor Run).
- destruct Floor as(hp&Heap&Lo&Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+rewrite(Ybn4 _ _ _ _(dec_clock s)t ret L(proj1 M)Run);exact Held.
+destruct(Ybj3 ListHeader s args pc ls sh(proj1 M)Call)as(-> &cap&Cap).
exact(Ybif(set_locals ls(dec_clock s))t hp cap ret frame(proj1 M)Heap Hi Cap Run Below Held).
+destruct(Ybj3 HashTableHeader s args pc ls sh(proj1 M)Call)as(-> &key&cap&Key&Cap).
exact(Ybit(set_locals ls(dec_clock s))t hp key cap ret frame(proj1 M)Heap Hi Key Cap Run Below Held).
Qed.
End QaXz.
Module Qgz.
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
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP QcV Qg2 QbH Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Qa7h Qdd Qa3B Qfv.
Import Qfs Qaw Qad Qg1 Qae QaCn Qbc.
Import QaXz QcE QaP QaS ProtectedGlobal Qa2.
Definition Ycuv(low:N) (m:YyE):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low;holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition YKJ {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaJ(w2n bo+88)(globals s) /\YcA s hdr.
Lemma Ycuw {F}k(s t:state 64 F)args pc ls sh ret:code s=Yh ->QJ.entry_call s(YOw k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C(vs&_&L&_)Run key K;rewrite C in L.
refine(Ybx key 4(YOw k)_ vs pc ls sh L(set_locals ls(dec_clock s))t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma Ycux {F} k(s t:state 64 F)args pc ls sh ret hdr bo:mapped s ->YKJ s hdr bo ->QJ.entry_call s(YOw k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YKJ t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Call Run.
destruct(Ycuu k s t args pc ls sh ret(w2n bo+88) (Ycuv(w2n bo+88)(memory s))M Call Floor ltac:(auto)ltac:(intros a A;reflexivity)Run)as(Ft&Mem).
pose proof(Ycuw k s t args pc ls sh ret(proj1 M)Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(Yqk s t hdr hdr Tab(N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma Ycuy {F}(s t:state 64 F)hdr bo off value:mapped s ->YKJ s hdr bo ->off<88 ->evaluate(Store(Yfs(strlit "bo")off)value,s)=(None,t) ->YKJ t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Off Run;destruct Floor as(hp&H&End&Cap).
pose proof(proj2(Ybl _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold YaJ;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(Yqk s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(Yr6 s t(Yfs(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdC _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qgz.
Module Qhp.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z QaXz Qgz QbT Qg7.
Definition Yww:=Yauk "bal_init" Ysj.
Definition Ycuz(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YKJ s hdr bo ->reached p s sysbody sys ->exists t,reached p s Yww t/\reached Yww t sysbody sys/\YKJ t hdr bo.
Lemma Ycv0:Ycuz Yww.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma Ycv1 off value q:off<88 ->Ycuz q ->Ycuz(Seq(Store(Yfs(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system) (Store(Yfs(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo(YQ _ _ _ _ E M)(Ycuy _ _ _ _ _ _ M Layout Small E)Tail)as(t&At&Rest)end.
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma Ycv2 k key sh args q:YVp(YOw k)=true ->Ycuz q ->Ycuz(DecCall key sh(YOw k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(Yfi _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Ycux k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YQ _ _ _ _ E M)as Map;lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t&At&Rest)end end.
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem Ycv3:Ycuz Ysj.
Proof. repeat first[apply Ycv0|apply Ycv1;[vm_compute;reflexivity|]|apply(Ycv2 BlockAllocate);[reflexivity|]|apply(Ycv2 BlockList);[reflexivity|]]. Qed.
End Qhp.
Module QaY0.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC.
Theorem Ycv4 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists en hdr,reached QG.entry_call start YiU en/\reached YiU en(Yi guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals en) /\YcA en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycur input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next&T).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yoc Yauo)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(YaU _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaY0.
Module QaY1.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QbT QaXH QQJ QaRT Qau Qcd.
Theorem Ycv5 {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n hdr<=w2n hp ->YcA s hdr ->evaluate(YtE,s)=(None,a) ->evaluate(Yp7,a)=(None,t) ->let next:=Yab hp(n2w 88)in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next/\YaK t next fp sp/\Ybz next fp sp/\YcA t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YQ _ _ _ _ Alloc M)as Ma.
destruct(Ysx s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(YcbD s a(strlit "bo")88(proj1 M)Alloc)as Mem.
destruct(YbE _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y48 a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body)as(Globals&Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold YaK;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(Yqk s(set_locals(locals a)mid)hdr hdr T(N.le_refl _)).
+change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+rewrite(proj2(YQ _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QaY1.
Module QhY.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY0 QaY1 QbT QaXH Qht QMC Qcw Qai QyB Qkp Qpw QjL.
Theorem Ycv6 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start Ysj t/\reached Ysj t(Yi guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaK t hp fp sp/\Ybz hp fp sp/\YcA t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycv4 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtE,_)=(None,_),B:evaluate(Yp7,_)=(None,_) |- _=>destruct(Ycv5 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End QhY.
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
Import Qma Qfp Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QbQ QY QaH.
Import QaB Qak Qag QA3 QfS Quo QcK QaQ Qd4 QcC Qaq.
Record field_allocation:= { field_spec:record_table;field_start:word 64;field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F)base(lo hi:word 64)plan:Prop:=match plan with|[]=>w2n lo<=w2n hi|f::more=>w2n lo<=w2n(field_start f) /\YAF s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi/\allocated_fields s base(field_limit f)hi more end.
End QaY2.
Module QaY3.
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
Import QaB Qbd QT Qaw QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Ycv7:prog 64:=Seq(Ybng "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma Ycv8 {F}(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Ycv7,s)=(Some(panSem.Return ret),t) ->let stop:=Yab hp(n2w 64)in Yo t stop/\w2n hp+64<=w2n stop<=w2n Yz/\
aligned 3 stop/\memory t=memory s/\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold Ycv7 in Run;destruct(YaD(Ybng "bal_key_buf" _)_ s t ret eq_refl Run)as(u&A&Tail).
destruct(YaD(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))_ u t ret eq_refl Tail)as(z&Assign&End).
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as<-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Ybng in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock s=?0)eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]fin]eqn:Body;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdU en fin(n2w 64)v C eq_refl Body)as(h&Hp&Room&Bound& -> &Mem&Gl).
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(HP:Yo fin(Yab hp(n2w 64)))by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim)Bound)|split;[unfold Yab;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaY3.
Module QaY4.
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
Import QeW QcC.
Import QaY2 QaQ Qd4 QaW QbQ QkR Qau Qlh QlD.
Local Abbreviation builder_new_body:=(Yi guestFn_htab_new).
Definition Ycv9 name size half:prog 64:=Call(Some(Some(Global,name),None))(strlit "htab_new")(YGU size half).
Lemma YcvA {F}(s t:state 64 F)name hp size stride half:mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->name<>strlit "heap_ptr" ->YbnL size stride half=true ->evaluate(Ycv9 name size half,s)=(None,t) ->FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,YxJ t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold Ycv9 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YGU extra.OPT_MMAP eval]in Run.
assert(Decl:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn[length map combine option.OPTION_BIND]in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st)in Run end.
destruct(evaluate(builder_new_body,en))as[[r|]fin]eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-.
destruct(Y2j en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body)as(-> &stop&Ptr&A&Bounds&Tab).
split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+unfold Yo;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+split;[exact A|split;[exact Bounds|]].
eapply Ybmg;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(YbjJ en fin hp _ a M H Lim B Body).
Qed.
End QaY4.
Module QeS.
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
Import QeW QcC.
Import QaY2 QaQ Qd4 QaW QbQ QkR Qau Qlh QlD.
Local Abbreviation builder_new_body:=(Yi guestFn_htab_new).
Import Qbd QaB QaY Qhi QaY3 QaY4 Qag QfS.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with[]=>Ycv7|r::rs=>Seq(Ycv9(builder_name r)(builder_size r)32)(builder_steps rs)end.
Definition YvS:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].
Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with[]=>true|r::rs=>negb(bool_decide(builder_name r=strlit "heap_ptr")) &&YbnL(builder_size r)(builder_stride r)32&&forallb(entry_ok(builder_name r)YSd)(functions guestAst) &&keeps_key(builder_name r)YSd(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows YvS=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=match rows with[]=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop/\YzE s stop lo(builder_size r)(builder_stride r)Yz8/\
initialized_builder_tables s stop buf rs end.
Theorem YcvB {F} rows(s t:state 64 F)hp ret:check_builder_rows rows=true ->mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yz/\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows/\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(Ycv8 s t hp ret(proj1 M)H Lim Run)as(P&End&A&Mem&Buf).
exists hp,(Yab hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn[check_builder_rows]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok]Closed]Keeps] &More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr")by(intro Bad;apply(proj2(bool_decide_spec _))in Bad;congruence).
destruct(YaD(Ycv9(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run)as(u&E&Tail).
destruct(YcvA s u _ hp _(builder_stride row)32 M H Low Lim Al Ne Ok E)as(G& (hi&Ptr&A&Room&Created) &Old).
destruct(IH u hi More(YQ _ _ _ _ E M)Ptr ltac:(lia)ltac:(lia)A Tail)as(buf&stop&Stop&Align&Heap&BufAl&End&Buf&Layout&Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+exists hi;split;[rewrite(Yar _ _ Closed(builder_steps rs,u) (proj1(YQ _ _ _ _ E M))Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(Ybmg u t hi hi hp _ _ _ Created(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail))Frame).
+intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem YcvC {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->aligned 3 hp ->evaluate(Yi guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yz/\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf YvS/\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(YcvB YvS s t hp ret builder_rows_checked). Qed.
End QeS.
Module Qb2.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC QaX Q7Z QfS Qbd Qgz Qhp QeS Qht QbW QgY Qau QaXX Qgi Qcw Qai QyB Qkp Qpw QjL.
Definition YaV:=Yauk "process_unchecked_system_transaction" Yww.
Definition YPo:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:Yww=Seq YPo(Seq panLang.Skip YaV).
Proof. reflexivity. Qed.
Lemma YcvD {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yww s ->lower<=clock s ->Y8 s.
Proof. intros M B Prior Saved At Cut;eapply(YkO(YkG "bal_init")start s Yww lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma YcvE {F}(s t:state 64 F)hdr bo:mapped s ->Y8 s ->YKJ s hdr bo ->evaluate(YPo,s)=(None,t) ->YKJ t hdr bo.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Tab)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "bal_init")=Some([],(Yi guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YcvC en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yar _ YSd _(Yi guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(Yqk s(set_locals(locals s)mid)hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb2.
Module QhR.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY0 QaY1 QbT Qht QMC Qcw Qai QyB Qkp Qpw QjL QQJ Qdr Qa5n QCG QZ Qad QaXH QaH.
Import alignment.
Lemma YcvF {F} (s t:state 64 F)bo:code s=Yh ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(Yp7,s)=(None,t) ->Yj t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
destruct(Y48 s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)as(G&_).
unfold lookup_code in Look;rewrite C,YWO in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(Yaug 88 st mid bo ret ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl A Room Body)as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.
Theorem YcvG input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start Ysj t/\reached Ysj t(Yi guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaK t hp fp sp/\Ybz hp fp sp/\YcA t hdr/\Yan t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycv4 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtE,_)=(None,_),B:evaluate(Yp7,_)=(None,_) |- _=>destruct(Ycv5 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtE,s)=(None,?allocated),Clear:evaluate(Yp7,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(YcvF allocated t bo(proj1(YQ _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7A;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End QhR.
Module QaY5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qof QiH Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import asm.
Import QaRH QeK QgG Qad QAc QaS Qae Qao Qaf.
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation codebody:=(Yi guestFn_get_code).
Local Abbreviation opttail:=(YmT opt).
Example account_heap_checked:YbVj(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yh YbVj.
End QaY5.
Module Q28.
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
Import QeK Qaq Qgh Qiv Qlh QkR Qc2 QdQ Qaf Qau QHX QcE.
Lemma YcvH {F}(s t:state 64 F)base bs tab:YEU s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->YEU t base bs tab.
Proof.
intros(Bs&Slot&B&Gap&TEnd&Shape)Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Ready&Count&Twice&Min&Ak&An&Ao&End)].
+left;apply(YNJ s t base base tab _ _ _ Empty(N.le_refl _)Dom).
intros off O;unfold Yj;rewrite Same;[reflexivity|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia].
+right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblo s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YkF;lia)Dom Byte).
intros seg len a Member(Low&High).
pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
destruct Member as[(-> &_)|[(-> &_)|[(-> &_)|(-> &_)]]];lia.
Qed.
End Q28.
Module Q1U.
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
Import QeK Qaq Qem QnK Qgh Qme Qan QcE QHX Qlh.
Lemma YcvI {F}(s:state 64 F)hp next bs tab:YEU s hp bs tab ->w2n hp<=w2n next ->YEU s next bs tab.
Proof.
intros(B&Slot&Low&Gap&Fit& [Empty|Live])H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(Ybmg s s hp next tab 20 24 Yz8 Empty H eq_refl);auto.
- right;destruct Live as(ks&ns&ord&half&pos&n&Ready&Lim&Count&Min&Ak&An&Ao&Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Q1U.
Module QaY6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qad Qae QQ QU Qbc QBA Qtq Qfu Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QxK QAc Qc5 QbJ QaB QaS Qag Qqq QHX Q28 Q1U Qfj Qdk.
Theorem YcvJ {F}(s t:state 64 F)ret:mapped s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,Yo z hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YEU z limit bs tab ->exists stop,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\YEU t limit bs tab.
Proof.
intros Map Run;rewrite Yv1 in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqs _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpQ _(YsP(w2n hp))_(YbVk(w2n hp))Ygj eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(YEU u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(YcvH b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(YcaX b u hp M Hp Hi Call);lia].
exact(Yar _ _(proj1 Qfj.block_pointer_after_init) (Ygj,b)(proj1 M)eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End QaY6.
Module QaY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qad Qae QQ QU Qbc QBA Qtq Qfu Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QxK QAc Qc5 QbJ QaB QaS Qag Qqq QHX Q28 Q1U Qfj Qdk QvJ.
Theorem YcvK {F}(s t:state 64 F)ret:mapped s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,Yo z hp ->w2n hp<=w2n Yz ->exists stop,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z/\be t=be z/\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite Yv1 in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqs _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpQ _(YsP(w2n hp))_(YbVk(w2n hp))Ygj eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yar _ _(proj1 message_transaction_pointer) (Ygj,b)(proj1 M)eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(YcaX b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End QaY7.
Module QBY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qof QiH Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import asm.
Import QaRH QeK QgG Qad QAc QaS Qae Qao Qaf.
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation codebody:=(Yi guestFn_get_code).
Local Abbreviation opttail:=(YmT opt).
Import QaY5 QaY6 QHX.
Local Opaque guestAst Yh YbVj.
Import QaY7.
Lemma YcvL {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yh ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\
evaluate(YdZ 8 "addr",mark)=(None,after) /\reached root start opttail after/\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
Ya lookup(strlit "addr")target/\Yl ef=Yl codefin/\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YEU result limit bs tab ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YEU lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YsB result owner tab stop ->YsB lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yi guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YKa _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaD(YdZ 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YKa _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yh)by(change(code endget=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(YjL _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(YbVk low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YcvJ get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YcvK get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(Ycac get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QBY.
Module QaY8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qof QiH Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS QaY5 QeK Qad Qae QiT Quk QG Qdm QaX QbB Qdg QbC Qbm QaC.
Local Abbreviation system_body:=(Yi guestFn_process_unchecked_system_transaction).
Import QHX.
Import QBY.
Theorem YcvM {F}(start wrapper:state 64 F):code start=Yh ->reached QG.entry_call start Yhl wrapper ->exists sys mid ex ef target ev mark after,reached QG.entry_call start system_body sys/\follows_route(seq_second::binding_tail::YGu)system_body sys Yhl wrapper/\evaluate(Qof.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid/\evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(YdZ 8 "addr",mark)=(None,after) /\
reached system_body sys(YmT(Yi guestFn_get_account_optional))after/\
exists result value,evaluate(YmT(Yi guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\
exists lookup codefin cv,reached system_body sys(Yi guestFn_get_code)lookup/\evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
(exists ready,reached system_body sys Yll ready/\follows_route YGu Yll ready Yhl wrapper/\Yl ready=Yl codefin) /\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YEU result limit bs tab ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YEU lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YsB result owner tab stop ->YsB lookup owner tab stop.
Proof.
intros C Site;destruct(YeG _ _ _ _ _ _ system_prefix_to_out C Site)as(sys&At&Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YGu)
(Seq Qof.fresh_tx_call Y4z)sys Yhl wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root system_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yll)mid Yll z)in Binding.
assert(Cm:code mid=Yh)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Yfh target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached system_body sys(Yi guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(YcvL _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(Yn _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yi guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YBh _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YMJ _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Yc5 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(Yn _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaY8.
Module Qdw.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC.
Definition Yj8:=match YaV with Seq p _=>p|_=>panLang.Skip end.
Definition YoZ:=match YaV with Seq _ p=>p|_=>panLang.Skip end.
Definition YkW:=match Yj8 with panLang.Call _ _ args=>args|_=>[]end.
Example beacon_call_shape:YaV=Seq Yj8 YoZ/\Yj8=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")YkW.
Proof. split;reflexivity. Qed.
Lemma YcvN {F}(s t:state 64 F):code s=Yh ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&H)|(p&u&E&Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(YaU _ _(proj1 header_excludes_system)q st _ _(Yfi _ _ _ _ C E)eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition YcvO {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid/\globals t=globals mid/\reached YoZ t sysbody sys.
Theorem YcvP {F}(b sys:state 64 F):mapped b ->reached YaV b sysbody sys ->exists en,reached YaV b sysbody en/\globals en=globals b/\memory en=memory b/\memaddrs en=memaddrs b/\(en=sys \/YcvO en sys).
Proof.
intros M R;destruct beacon_call_shape as(S&A);rewrite S in R.
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(YcvN(set_locals ls(dec_clock t))sys(proj1 M)Body)]]].
- match goal with H:evaluate(Yj8,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached YaV b Yj8 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Run)]].
+split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qdw.
Module Qex.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z Qdw Qb2 Qah QcD Qcf.
Definition Yjs:=Yauk "process_unchecked_system_transaction" YoZ.
Definition YDp:=match YoZ with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition YcvQ:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:YoZ=Dec(strlit "lasth")One YcvQ(Seq YDp Yjs) /\
excludes_site YHT YVp YDp=true/\YlJ no_reads YDp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcvR {F}(s sys:state 64 F):mapped s ->reached YoZ s sysbody sys ->exists at_history,reached YoZ s Yjs at_history/\reached Yjs at_history sysbody sys/\
memory at_history=memory s/\globals at_history=globals s/\memaddrs at_history=memaddrs s/\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S&No&Read);rewrite S in R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(q&t&E2&Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YDp(set_var(strlit "lasth")val s)_ _(proj1 M)No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(YDp,_)=(None,_) |- _=>pose proof(Yf7 _(@Yhb F)_ Read(set_var(strlit "lasth")val s)_ _(proj1 M)H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom&_&Byte&_)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qex.
Module Qdp.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac.
Definition Y2L {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\Yl t=Yl mid/\clock t=clock mid/\reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t/\reached tail t sysbody sys.
Theorem YcvS {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yl en=Yl b/\(en=sys \/Y2L args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(YcvN(set_locals ls(dec_clock t))sys(proj1 M)Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Run)]].
+split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition Ygx:=match Yjs with Seq p _=>p|_=>panLang.Skip end.
Definition YhQ:=match Yjs with Seq _ q=>q|_=>panLang.Skip end.
Definition YcvT:=match Ygx with panLang.Call _ _ args=>args|_=>[]end.
End Qdp.
Module QaY9.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2.
Theorem YcvU input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b hdr bo,reached QG.entry_call start YaV b/\reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\YKJ b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycv6 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKJ s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(Ycv3 _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(YcvE _ _ hdr bo Mb A Kept H)as Layout end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End QaY9.
Module QaYA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qfy QeB QqW.
Local Abbreviation site:=YOv.
Example block_before_fork_check:forallb(YaG YH0 YPJ)(functions guestAst)=true/\
init_spine YH0 YPJ 13 Ypg=true/\
snd(split_sequence 13 Ypg)=Seq Y5v YC1/\YH0 site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcvV {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start site s ->exists u v ret last,reached QG.entry_call start YAu u/\evaluate(YAu,u)=(Some(panSem.Return ret),v) /\
globals last=globals v/\reached YC1 last site s/\code last=Yh.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcz _ _ 13 Ypg main site s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRV 13 Ypg main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y5v YC1)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yh)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed Y5v _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y5v,x)=(None,_) |- _=>destruct(Yc5 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yh(strlit "fork_init")=Some([],(YAu,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qag Qco Qfy QqW Qrh QT QN QG QQ QJ Qax Qfl Qmd Qld Qc4 QcG Qdx QbL Qao QaM Qll ProtectedGlobal Qad QaS.
Example block_target_heap_checks:forallb(YaG YH0 QcG.writer_family)(functions guestAst)=true/\
excludes_site Yl1 YEi YC1=true/\YjY[]YC1=true/\Yhm YC1=true/\
forallb(fun k=>keeps_key k YEi YC1)Yt8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcvW {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->List.In key Yt8 ->YcRF key s.
Proof.
intros M B At Member;destruct(YcvV start s(proj1 M)At)as(en&mid&ret&last&Reach&Run&Globals&Post&C).
destruct(YcRG start en mid key ret Member M B Reach Run)as(ptr&Ptr&Low&Floor).
destruct block_target_heap_checks as(Table&NoInit&Marks&Pure&All).
destruct output_floor_checks as(_&Closed&_).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Stable) &_) &_) &_) &_).
exists ptr;split.
- rewrite(proj2(Yal _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(Ynf YC1 last(w2n ptr+24)C _ YH0 Table Marks Pure _ _ _ Post(proj2(proj2(proj2 block_before_fork_check)))).
+intros p u args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+change(YaJ(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QaYA.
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
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH.
Import QDz Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QaVg QdK QaYA QqW Qrh QpV.
Definition YcvX key:=forallb(Qag.entry_ok key YEi)(functions guestAst).
Example target_functions_all:forallb YcvX Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvY key:=keeps_key key YEi YBc.
Example target_fields_all:forallb YcvY Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvZ key:=keeps_key key YEi Yeo.
Example target_attempt_all:forallb YcvZ Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycva key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb Ycva Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycvb key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb Ycvb Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycvc a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qag.entry_ok functions keeps_key YEi YBc Yeo Yt8.
Lemma Ycvd key:List.In key Yt8 ->forallb(Qag.entry_ok key YEi)(functions guestAst)=true/\
keeps_key key YEi YBc=true/\keeps_key key YEi Yeo=true/\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall YcvX Yt8))target_functions_all key Member)|split;[exact((proj1(forallb_forall YcvY Yt8))target_fields_all key Member)|split;[exact((proj1(forallb_forall YcvZ Yt8))target_attempt_all key Member)|split;[exact(Ycvc key(strlit "bs") ((proj1(forallb_forall Ycva Yt8))target_not_bs_all key Member))|exact(Ycvc key(strlit "heap_ptr") ((proj1(forallb_forall Ycvb Yt8))target_not_heap_all key Member))]]]].
Qed.
Lemma Ycve(gs:fmap varname(v 64))key(hp bs:word 64):key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End Qxj.
Module QxM.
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
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH.
Import QDz Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QaVg QdK QaYA QqW Qrh QpV Qxj.
Definition Ycvf {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Theorem Ycvg {F}(start s t:state 64 F)ret key:mapped start ->base_addr start=n2w sourceBase ->List.In key Yt8 ->reached QG.entry_call start(Yi guestFn_state_init)s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Ycvf t key.
Proof.
intros M Base Member Site Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YcvW start u key M Base Visit Member)as(ptr&W&Low&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(Ycvd key Member)as(Stable&Kept&_&NB&NH).
exists bs,ptr;split;[rewrite Gl,(Yar _ _(proj1 block_pointer_after_init) (YBc,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yar _ _ Stable(YBc,mid)(proj1(YQ _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ycve _ _ _ _ NB NH);exact W.
Qed.
End QxM.
Module QaYB.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf QfE Qan QU Qii QeL Qdg Qdm QeG Qc2 QeB QDz.
Lemma Ycvh {F} a b(s u:state 64 F):List.forallb(YaG YH0 YGR)(functions guestAst)=true ->code s=Yh ->YH0(Seq a b)=false ->excludes_site YH0 YGR a=true ->reached(Seq a b)s YOv u ->exists t,evaluate(a,s)=(None,t) /\reached b t YOv u.
Proof.
intros Early C Off Clean Path;assert(Mark:YH0 YOv=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem Ycvi {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YOv u ->exists buf,FLOOKUP(globals u)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(YaG YH0 YGR)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry YOv u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ycvh Yf3 _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(Ycvh Ymr _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Ycvh YmX _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(Ycvh mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(Ycvh YCX _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbE _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YjJ(Yky(w2n buf+64))u).
{ refine(Ynf YEQ e(w2n buf+64)Ce _ YH0(proj2 block_record_floor_checks)Marks Writes Floor YOv u T5 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QaYB.
Module QQK.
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
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH.
Import QDz Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QaVg QdK QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii.
Definition Ycvj {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem Ycvk {F}(start s t:state 64 F)ret key bytes allow:mapped start ->reached QG.entry_call start(Yi guestFn_state_init)s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
(forall u,reached QG.entry_call start YOv u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\YaJ(w2n ptr+bytes)(globals u)) ->forallb(Qag.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow YBc=true ->key<>strlit "bs" ->key<>strlit "heap_ptr" ->Ycvj t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr&W&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(Yar _ _(proj1 block_pointer_after_init) (YBc,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yar _ _ Closed(YBc,mid)(proj1(YQ _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ycve _ _ _ _ NB NH);exact W.
Qed.
Theorem Ycvl {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_state_init)s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Ycvj t YaH 64.
Proof.
intros M B At Run;apply(Ycvk start s t ret YaH 64 Ys1 M At Run(fun u R=>Ycvi start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QQK.
Module Qb7.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qaz.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTG _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run).
Qed.
Theorem YmG input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qb7.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe QvB QeK QiT QLV.
Import QaRI QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb Qxx.
Import QgM QAc QaS QaHJ QoM QaL Qag QaRH QaG QaRb QSW QaO QbC.
Local Abbreviation row s owner tab stop:=(YsB s owner tab stop \/YcaS s owner tab stop).
Import QjO QlD.
Definition Ycvm:=Eval vm_compute in grow_preparation 10[strlit "htab_new"].
Definition Ycvn f:=existsb(fun g=>bool_decide(f=g))Ycvm.
Example warm_constructor_checks:forallb(Qag.entry_ok(strlit "ts")Ycvn)(functions guestAst)=true/\
keeps_key(strlit "ts")Ycvn(Yi guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaRe QaL.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yhl last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:Yyo(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YQ _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(Ycad s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YMh(DecCall bind sh(strlit "htab_new")args tail)Yhl ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yma _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y2v(set_locals ls(dec_clock s))z(Yi guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ycad(set_locals ls(dec_clock s))z msg owner tab stop);try assumption.
*exact(Yar _ _(proj1 warm_constructor_checks) (Yi guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks)_ _ Run).
*intros a Low;eapply(YbjJ(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbr YcbS.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGU 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGU 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yhl)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last(_&_&_&Row) (q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End Warm.
End QaYC.
Module Qsh.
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
Import QeL QaT Qc2 Qcz QdQ.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydm)(functions guestAst)=true/\keeps_key(strlit "bs")Ydm Yeo=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycvo {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->exists buf base,Yo sys base/\w2n buf+64<=w2n base/\
forall p en,reached(Yi guestFn_process_unchecked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Reach)as Cs.
destruct(YcT0 start st M B Reach)as(buf&Buf&Floor).
assert(At:reached Yeo st Qc2.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yph fresh_tx_site Yeo st sys Qc2.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yal _ _ Table _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End Qsh.
Module QaYD.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB QeK QiT QLV.
Import QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb QaS QlD QaRd QoL QaY QaRe Qsh Qa7 QaRI Qxx QHX Q28.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yi guestFn_te_new else Yi guestFn_msg_new.
End QaYD.
Module QaYE.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe QvB QeK QiT QLV.
Import QaRI QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb Qxx.
Import QgM QAc QaS QaHJ QoM Qag QaRH QaG QaRb QSW QaO QbC QjO QlD QaRe QaL QaYD Qsh QHX Q28.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\YEU s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yhl last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yyo(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YQ _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(YcvH s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YMh(DecCall bind sh(strlit "htab_new")args tail)Yhl ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yma _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y2v(set_locals ls(dec_clock s))z(Yi guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YcvH(set_locals ls(dec_clock s))z limit bs tab R);[|exact D|exact Byte|].
*exact(Yar _ _(proj1 Qsh.block_pointer_after_init) (Yi guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M)eq_refl _ _ Run).
*intros a Above Low;eapply(YbjJ(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbr YcbS.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGU 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGU 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yhl)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End BlockWarm.
End QaYE.
Module QaYF.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY9 Qdw Qb2 Qgz Qdm Qcy QHX Q1U Qaz Qb7 QLV QeK QaYC QiH QiT.
Theorem Ycvp input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists first buf,reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)first/\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\YcA first buf/\
(first=sys \/YcvO first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(YcvU input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b&hdr&bo&Visit&Next&Bo&Low& (hp&Ptr&End&Hi) &Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvP b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&G&Mem&Dom&Which).
assert(T:YcA first hp)by(apply(Yqk b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)first)by exact(Yn _ _ _ _ _ _ Visit At).
destruct(YmG input ctxt s0 k first _ first D R(reached_root _ _))as(owner&B&K).
destruct T as(bs&tab&Bs&Slot&Lo&Gap&Fit&_&Tight&Empty);rewrite Bs in B;injection B as<-.
exists first,(YE bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.
Import QaYE.
End QaYF.
Module Q3e.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY9 Qdw Qb2 Qgz Qdm Qcy QHX Q1U Qaz Qb7 QLV QeK QaYC QiH QiT QaYF Qk2.
Definition Ycvq(buf b:word 64)(len:N):=b=buf/\len=64.
Definition Ycvr {F}(s:state 64 F)(owner buf:word 64):=88<=w2n buf/\exists bs tab,Yyb s owner bs tab(Ycvq buf).
End Q3e.
Module QaYG.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY9 Qdw Qb2 Qgz Qex Qdp Qac Q3e Qk2 QaNl Qsh Qb7 Qaz.
Definition Ycvs {F}(s:state 64 F):=exists hp buf,Yo s hp/\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\Ycvr s hp buf.
End QaYG.
Module QaYH.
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
Import QeK Qaq Qgh Qan QHX Q3G.
Theorem Ycvt {F}(s t:state 64 F)buf bs block hp ret:mapped s ->YEU s buf bs block ->Yo s hp ->w2n hp<=w2n Yz ->w2n buf+24<=w2n hp ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M(Bs&Slot&Low&Gap&Fit& [Empty|Live])H Hi Len Run.
- destruct(YcPf s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_&_&Keep);split;intros;apply Keep;lia.
- destruct(YoV s t bs block ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Addr&T&K&V&Call).
change(YHB(Yl s)buf block 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n YG)by(vm_compute;discriminate).
split;intros;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
+refine(Yblg en fin block ks ns ord pos 20 24(2*half)next hp key(n2w 1)rv buf(w2n hp-w2n buf)Me He ltac:(lia)Hi ltac:(lia)T K V _ ltac:(lia)ltac:(lia)ltac:(lia)_ Call a _).
*right;split;[unfold YkF;lia|split;[exact Ready|repeat split;intros;lia]].
*unfold YnJ,YV;repeat split;lia.
*unfold YB;lia.
+eapply(YcPS en fin block hp ks ns ord pos 20 24(2*half)next _ key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)He ltac:(lia)Hi Me T V K(or_introl(or_introl eq_refl))Call);assumption.
Qed.
End QaYH.
Module QNh.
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
Import QeK Qaq Qgh Qan QHX Q3G Q4Z Qk2 Q8t QaYH.
Lemma Ycvu {F}(s:state 64 F)cap hp bs tab owns:Yyb s cap bs tab owns ->w2n cap<=w2n hp ->Yyb s hp bs tab owns.
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows)More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k&n&o&h&L&H&E&Min&Ak&An&Ao&End&Sep)|(k&n&o&h&pos&next&Sep&R&Range&Count&Min&Ak&An&Ao&End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem Ycvv {F}(s t:state 64 F)cap bs tab hp ret owns:mapped s ->Yyb s cap bs tab owns ->w2n cap<=w2n hp ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,YB b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs&Slot&Low&Gap&Fit&Apart&Rows).
destruct(YoV s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&rv&actual&Entry&Exit&_&T&K&V&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
change((YzE(Yl s)cap tab 20 24 owns \/YG8(Yl s)cap tab 20 24(YvO owns tab 24)))in Rows;rewrite<-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks&ns&ord&half&L&Hd&E&Half&_&_&_&_&Sep)|(ks&ns&ord&half&pos&next&Sep&R&Range&Count&Half&_)].
- refine(Yblg en fin tab ks ns ord(n2w 0)20 24(2*half)(n2w 1)hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(Yblg en fin tab ks ns ord pos 20 24(2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
right;split;[unfold YkF;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QNh.
Module QaYI.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qan Qcz Qem QkR Qau QbI Qa7 Qag QaM Qai Qcw Qax Qix QfR QbE.
Example fresh_call_visible:forallb(YaG fresh_tx_site Yl4)(functions guestAst)=true/\
keeps_key(strlit "bs")Ydm Qc2.fresh_tx_call=true/\
forallb(Qag.entry_ok(strlit "bs")Ydm)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaYI.
Module QaYJ.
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
Import Qem Qgh Qdy.
Theorem Ycvw {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yz ->YAF s owner src frontier(Build_record_table 8 20 24 32) ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit(Slot&Sh&First)Key Mark.
destruct(Ylk s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YzE(Yl s)frontier src(record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))Yz8)in First;rewrite<-Entry in First.
destruct First as(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YbWi en fin src(n2w 1) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&_).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblg en fin src ks ns ord(n2w 0) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))cap(n2w 1)hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold YnJ,YV;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YB;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem Ycvx {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yz ->Yan s owner 8 src ->YHB s frontier src 20 24 ->w2n src+88<=w2n frontier ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(Ylk s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YHB(Yl s)frontier src 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblg en fin src ks ns ord pos 20 24 cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[unfold YkF;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold YnJ,YV;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YB;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End QaYJ.
Module QxH.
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
Import QgG QaH QoX QcQ QJ QaN QYq QuP Qeb QaB Qof QaW Qac.
Local Abbreviation optional_tail:=(YmT(Yi guestFn_get_account_optional)).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account_optional).
Lemma Ycvy {F} root(start s t:state 64 F)owner tab target ret:reached root start optional_tail s ->code s=Yh ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 16 tab ->Yd7 s tab ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->exists m z f v,Ya m(strlit "addr")target/\Yl m=Yl s/\evaluate(YdZ 8 "addr",m)=(None,z) /\reached root start(YmT pre)z/\evaluate(YmT pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C G Field Empty K Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
change(extra.OPT_MMAP(eval s)[YcPb(strlit "ts")16;Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;rewrite(YcPc s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yx2 st mid val C Get)as Frame;pose proof(YbmD st mid tab target val C eq_refl eq_refl Empty Get)as ->end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya after(strlit "addr")target)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP Yh(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yh)by(change(code mid=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(YcUe root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaD(YdZ 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QxH.
Module QiQ.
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
Import QnK Qam Qcy QaN.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem Ypq {F} root(start s t:state 64 F)addr val:reached root start block_lookup_tail s ->code s=Yh ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->Yl t=Yl s \/exists en fin before last rv,reached root start(Yi guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached root start after_block_read before/\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yx2 st mid v C Get)as Frame end.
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
destruct(Yc5 after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yi guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yh)by(change(code mid=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End QiQ.
Module QaYK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QT QbH Qdk QaS Qf4 Qip.
Definition Ycvz:=Ybk8++[strlit "htab_set"].
Definition Ycw0:=fold_left Yqn Ycvz YMp.
Example mark_heap_checks:arena_check Ycw0(YdZ 8 "addr")=true/\
arena_check Ycw0(Yi guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycw1 {F} low p:arena_check Ycw0 p=true ->
@Y7c(YaJ low)F p.
Proof.
intros Check;refine(YpQ _(YsP low)_ _ _ Check).
exact(YoE Yqn(@YsC(YaJ low)F)
(@YCP(YaJ low)(YsP low)F)Ycvz
YMp(YbJD low)).
Qed.
End QaYK.
Module QaYL.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF.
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
Import Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy Qvb.
Lemma Ycw2 {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YNM start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qvb.YcaQ mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
End QaYL.
Module Q0O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qah Qbe QJ QgG Qaf QQ Qaw Qaa QaC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None|_=>None end.
Theorem YN7 {F} (Env:@read_env F allow)mark p target:find_read_prefix mark p=Some target ->forall(s t:state 64 F)val,code s=Yh ->evaluate(p,s)=(Some(panSem.Return val),t) ->Yy t=Yy s \/exists en last,reached p s target en/\evaluate(target,en)=(Some(panSem.Return val),last) /\
Yy en=Yy s/\Yy t=Yy last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;try(lazymatch type of Found with Some _=Some _=>injection Found as<-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]]end);try(lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+injection Run as -> <-;left;exact(Ydq _ Env p1 Check _ _ _ C One).
+pose proof(Ydq _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val(eq_trans(evaluate_code_invariant _ _ _ _ One)C)Run)as[Same|(en&last&At&Tail&Before&After)].
*left;exact(eq_trans Same Data).
*right;exists en,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(YKa _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&rv&z&u&Args&Lookup&_&Call&Post&Tail&Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in*end.
assert(B:Yy bound=Yy s)by exact Data.
assert(E:Yy t=Yy u)by exact(f_equal(@Yy F)Exit).
assert(Cb:code bound=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en&last&At&Ev&Before&After)].
+left;now rewrite E,Same,B.
+right;exists en,last;split;[exact(Yn _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition Ycw3(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition Ycw4:=match find_read_prefix(arithmetic_reader 8)Ycw3(Yi guestFn_get_code)with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix(arithmetic_reader 8)Ycw3(Yi guestFn_get_code)=Some Ycw4/\Ycw3 Ycw4=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q0O.
Module QMS.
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
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Definition YIy:=match Ycw4 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:Ycw4=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(YdZ 40 "k")YIy) /\
arithmetic_read_only(arithmetic_reader 8)YIy=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycw5 {F}(s t:state 64 F)hp owner tab stop buf ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YsB s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yo t hp/\(YsB t owner tab stop \/YcaS t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[unfold Yo;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(YcaU _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcaU _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcaW entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YsB u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qvb.YcaQ u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Om:YcaS mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
split;[unfold Yo;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(YcaV _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Write)as(_&_&Bm&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QMS.
Module QjR.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB Qan Qcz Qem QkR Qau QbI Qa7 Qag QaM Qai Qcw Qax Qix QfR QbE QHX QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF.
Import words.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy Qvb Qem QaYJ QaYL QAe QvB Qag QaYI.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcE Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->YcA s limit ->YcA t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yqk s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem YtW {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->exists base,Yo s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y8 s).
{ refine(YkO fresh_tx_site start s Qc2.fresh_tx_call lower(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base&fp&sp&Ptr&Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qc2.fresh_tx_call M B eq_refl Site)as(other&H&Low&Fit&Al).
change(Yo s base)in Hp;unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof Run as Whole.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YcEa en z base v Ms Hp(conj Low Fit)Exec)as(Ts&_)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(Yar _ _(proj2(proj2 fresh_call_visible)) (Qc2.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible))_ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDL en z v a Ms Exec base fp sp Ptr Ord End)as(h&_&_&_&Keep);exact Keep end.
Qed.
Lemma Ycw6 {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
assert(At:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YNM start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yar(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (YdZ 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycvw mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End QjR.
Module Q41.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB Quk QbE Qai QaM QaYI Qem QaYJ QxH QiQ QaYK QaS QaYL QeK QiT Qcz Qsh QMS QLV Qbv QaRZ Q9V QaYC QHX Q1U.
Import QjR QcE Qan Q28 Qk2 QaNl.
Lemma Ycw7 {F}(s t u:state 64 F)hp:block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G&D&B&M)(G' &D' &B' &M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma Ycw8 {F}(s t:state 64 F)owner cap bs tab owns:block_prefix_frame s t owner ->w2n cap<=w2n owner ->Yyb s cap bs tab owns ->Yyb t cap bs tab owns.
Proof.
intros(G&D&B&M)Bound Rows;pose proof Rows as(_&_&Floor&_).
apply(YcTX s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ycw9 {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdZ 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->Yo sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtW start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycw2 start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(Ycw6 start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(Ycw7 sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.Qvb.YcaR start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(Ycw7 sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yar(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (YdZ 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycvx second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot|change(YHB(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Q41.
Module Qru.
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
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm.
Lemma YcwA {F}(s t:state 64 F)hp bs tab owns:Yyb s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yyb t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YNJ s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTV s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qru.
Module QPH.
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
Import QT QN QZ QaG QaL Qa0 QaB Qru QU QaYG Qk2 Qad.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcwB(off:N):exp 64:=Op Add[Var Global(strlit "bs");panLang.Const(n2w off)].
Definition YcwC(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma YcwD off e:off<72 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->YcwC(panLang.Store(YcwB off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(YcwB off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[YcwB eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybl _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma YcwE g p q:YcwC p ->YcwC q ->YcwC(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YcwF p q:YcwC p ->YcwC q ->YcwC(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya3 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Definition YcwG:=match Yi guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma YcwH:YcwC YcwG.
Proof.
apply YcwE;[apply YcwF|apply YcwE].
- apply(YcwD 56);[reflexivity|intros;eexists;reflexivity].
- apply(YcwD 64);[reflexivity|intros;eexists;eassumption].
- apply(YcwD 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YcwI {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+72<=w2n a ->evaluate(Yi guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaD YcwG(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(YcwH _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
Import Qae.
End QPH.
Module QaYM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaN QJ Qaw QN Qaf Qeb QaB Qof QiH Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS QaY5 QeK Qad Qae QiT Quk QG Qdm QaX QbB Qdg QbC Qbm QaC.
Local Abbreviation system_body:=(Yi guestFn_process_unchecked_system_transaction).
Import QHX.
Import QBY QaNT.
Local Abbreviation checked_body:=(Yi guestFn_process_checked_system_transaction).
Definition YcwJ:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition YR0:=match YcwJ with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YcwK:=[seq_second;binding_tail].
Theorem YcwL {F}(start sys wrapper:state 64 F):code start=Yh ->reached QG.entry_call start checked_body sys ->follows_route YcRL checked_body sys YZw wrapper ->exists mid ex ef target ev mark after,reached QG.entry_call start checked_body sys/\follows_route(seq_second::binding_tail::YcwK)checked_body sys YZw wrapper/\evaluate(Qof.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid/\evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(YdZ 8 "addr",mark)=(None,after) /\
reached checked_body sys(YmT(Yi guestFn_get_account_optional))after/\
exists result value,evaluate(YmT(Yi guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\
exists lookup codefin cv,reached checked_body sys(Yi guestFn_get_code)lookup/\evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
(exists ready,reached checked_body sys YR0 ready/\follows_route YcwK YR0 ready YZw wrapper/\Yl ready=Yl codefin) /\
(forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->w2n limit<=w2n hp ->YEU result limit bs tab ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\YEU lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yz ->exists next,Yo lookup next/\w2n hp<=w2n next<=w2n Yz/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yz ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YsB result owner tab stop ->YsB lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YcwK)
(Seq Qof.fresh_tx_call YcwJ)sys YZw wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YR0)mid YR0 z)in Binding.
assert(Cm:code mid=Yh)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Yfh target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached checked_body sys(Yi guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(YcvL _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(Yn _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yi guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YBh _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YMJ _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Yc5 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(Yn _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYM.
Module QQq.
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
Import QeK Qaq Qgh Qiv Qlh QkR Qc2 QdQ Qaf Qau QHX QcE QaNk.
Definition YQd {F}(s:state 64 F)(owner tab stop ct ce:word 64):=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yan s owner 8 tab/\
w2n owner+72<=w2n tab/\w2n tab+88<=w2n ct/\w2n ct+88<=w2n ce/\w2n ce<=w2n stop/\
YG8 s stop tab 20 24(YcTT ct ce).
Lemma YcwM {F}(s t:state 64 F)owner tab stop ct ce:YQd s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->YQd t owner tab stop ct ce.
Proof.
intros(Ts&Slot&O&T&C&H&ks&ns&ord&half&pos&next&Ex&Ready&Count&Twice&Min&Ak&An&Ao&End)G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)| | |left];rewrite Yq by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(Yblo s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YkF;lia)Dom Byte).
intros seg len a Member(Lo&Hi).
pose proof Ready as((Lay&_) &_);pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)stop Lay End seg len Member)as Fits.
pose proof Lay as((NF&NE&_) &KF&KE&_).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QQq.
Module QGu.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Theorem YcwN input ctxt s0 k st key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->List.In key Yt8 ->Ycvf st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycvg start _ _ _ key M(Yae _ _ _ D)Member E Run).
Qed.
Theorem Y7D input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRU start sys ptr C Root Ptr)as(key&Member&Target).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcwN input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YP _ _ C _ _ Visit)as Cs;destruct(Ycvd key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yal _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
End QGu.
Module QxR.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QaNg Qaz Qbv.
Theorem YIc input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YcA st buf.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcT7 _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(owner&lo&buf&G&Buf&Low&tab&stop&First& (Slot&Foot&Empty) &High&_).
destruct(YcT4 start _ _ _ M(Yae _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(YcTG _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(bs&Bg&K);rewrite G in Bg;injection Bg as<-;rewrite Buf in K;injection K as Eq.
assert(T:YzE last buf tab 20 24 Yz8)by(apply(YNJ _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite<-Eq;split;[lia|exact T]].
Qed.
Import QfB QaT Qbi QeL QbC.
End QxR.
Module QaYN.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qaz.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTG _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run).
Qed.
Import QGu QxR Qsh QcE.
Theorem YcwO input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")key ->Yo sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YIc input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Y7D input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(Ycvo start sys M(Yae _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYN.
Module QaYO.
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
Import QeK Qaq Qem QnK Qgh Qme Q8t Qeb.
Theorem YcwP {F}(s t:state 64 F)owner tab hp key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 8 tab ->88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YHB s hp tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(YdZ 8 "addr",s)=(None,t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\Yan t owner 8 tab/\YHB t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(Ylk s t _ _ owner tab key(proj1 M)Bs Slot Key Run)as(en&fin&v&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YHB(Yl s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YvL en tab ks ns ord 20 24 cap pos next ->YoU tab hp ks ns ord cap 24 key 20).
{ apply(YcTL en hp tab key Older ltac:(lia)). }
destruct(Yble en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold YkF;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yar(strlit "ts")setter_member(proj1(YcR4 _(or_introl eq_refl))) (YdZ 8 "addr",s)(proj1 M)eq_refl _ _ Run);exact Bs.
- split;[|change(YHB(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell;change(memory(Yl t)(owner+n2w 8)%w=memory(Yl s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblg en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v owner 72 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold YkF;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YnJ,YV;repeat split;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaYO.
Module QaYP.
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
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V QaNl.
Definition YcwQ(prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=prior b n \/YcTW owner hp b n.
Lemma YcwR {F}(s:state 64 F)owner hp bs tab prior:Yyb s owner bs tab prior ->Yyb s owner bs tab(YcwQ prior owner hp).
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n[P|(_&_&Above&_)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
+left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Lay as((_&NE&_) &_&KE&_);unfold YnJ;repeat split;right;lia.
+right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Ready as((Lay&_) &_);pose proof Lay as((_&NE&_) &_&KE&_);unfold YnJ;repeat split;right;lia.
Qed.
End QaYP.
Module Q9r.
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
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb.
Lemma YcwS {F}(s t:state 64 F)row name owner tab stop key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->YAF s owner tab stop row ->Ya s(strlit name)key ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->YdH s t(w2n tab) (w2n stop-w2n tab).
Proof.
intros M G(Slot&Fit&Empty)Key Run.
destruct(Ylk s t _ _ owner tab key(proj1 M)G Slot Key Run)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YzE(Yl s)stop tab(record_key_size row)(record_stride row)Yz8)in Empty;rewrite<-Entry in Empty.
destruct Empty as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
intros a Where;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
refine(YbcM en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half)_ rv Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma YcwT {F}(s t:state 64 F)hp bs bt owns buf:Yyb s hp bs bt owns ->owns buf 64 ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yyb t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(YcTO s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem YcwU {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YsB s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->Yyb s limit bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yyb t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(YcwT s t limit bs bt owns buf Layout OwnBuf Data Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YcwT s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(YcaU _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcTP entry z limit bs bt owns buf(ValWord key)Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia)Make)as Lz;pose proof(YcaW entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YsB u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qvb.YcaQ u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(Yyb u limit bs bt owns)in Lz.
assert(Fr:=YcwS u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:Yyb mid limit bs bt owns)by(apply(YcTO u mid limit bs bt owns tab(w2n stop-w2n tab)Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:YcaS mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
apply(YcwT mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem YcwV {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YsB s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->Yyb s hp bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yyb t hp bs bt owns.
Proof. exact(YcwU s t hp owner tab stop buf ret bs bt owns hp). Qed.
End Q9r.
Module QaYQ.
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
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq.
Theorem YcwW {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YsB s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YQd s owner addr limit tab stop ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YQd t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply(YcwM s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:YQd en owner addr limit tab stop)by(apply(YcwM s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(YcaU _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcaW entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Around);assert(Lz:YQd z owner addr limit tab stop)by(apply(YcwM entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YsB u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qvb.YcaQ u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YQd u owner addr limit tab stop)in Lz.
assert(Fr:=YcwS u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YQd mid owner addr limit tab stop).
{ apply(YcwM u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:YcaS mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
apply(YcwM mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QaYQ.
Module QaYR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QQ7 QQv Qbu QJ Qaf QQ QN QT QG.
Definition YcwX f:=bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "key_to_nibbles").
Definition YcwY f:=account_writer f&&negb(YcwX f).
Import QbX Qao Qab Qbt QiV Qbr QU Qam Qbu Qah.
End QaYR.
Module Qgc.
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
Import Qfn QaX QiH Qcy QAe Qdm QaW QgI QcD Qbe QeK QQ7 QbX QdN Qbu Qao Qaf Qah Qbt Qag QjO.
Definition YcwZ f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition Ycwa f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:YeN Ylr(call_frame_check YcwZ Ycwa 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycwb:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition YqG f:=existsb(fun g=>bool_decide(f=g))Ycwb.
Example witness_ts_check:forallb(Qag.entry_ok(strlit "ts")YqG)(functions guestAst)=true/\keeps_key(strlit "ts")YqG after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ycwc {F}(s:state 64 F)(a:word 64):=
(forall p f args,YcwZ f=true ->YN p f args ->YcF after_block_read s(YmB a(memory s a))p f args) /\
(forall p st f args b ls rt,reached after_block_read s p st ->YN p f args ->Ycwa f=true ->QJ.entry_call st f args b ls rt ->Ye0 b(set_locals ls(dec_clock st))a).
Lemma YjW {F}(s t:state 64 F)a rv:code s=Yh ->Ycwc s a ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yd0 after_block_read s(YmB a(memory s a))after_block_read).
{ apply(Yyp after_block_read s(YmB a(memory s a)) (Yw5 a(memory s a))Ylr(call_frame_check YcwZ Ycwa 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(Yw5 a(memory s a)u z);[|exact In].
exact(Ydq _(@Yhb F)q Pure u z o(YP _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbpP YcwZ Ycwa 16 after_block_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
Theorem Ycwd {F}(s t:state 64 F)owner tab stop rv:mapped s ->YsB s owner tab stop ->
(forall a,(a=(owner+n2w 40)%w \/exists off,off<=80/\a=(tab+n2w off)%w) ->Ycwc s a) ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->YsB t owner tab stop.
Proof.
intros M(Ts& (D&Handle) &Fit&Empty)Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(Yar(strlit "ts")YqG(proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check)_ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t(owner+n2w 40)%w=panSem.Word tab);rewrite(YjW s t _ rv(proj1 M)(Sites _(or_introl eq_refl))Run);exact Handle]|split;[exact Fit|]].
apply(YNJ s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Bound;exact(YjW s t _ rv(proj1 M)(Sites _(or_intror(ex_intro _ off(conj Bound eq_refl))))Run).
Qed.
End Qgc.
Module QC9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Ycwe name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QC9.
Module QvC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbt QbX QaP Qax QjO QqF Qaf QdR Qjw Qfw QwY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qiw Qcl Qgg Qc6 Qao QU Qvg QlI Qdn QgO QxK Qae Qad QQ Qab QZ.
Local Abbreviation deploy:= (Yi guestFn_account_deployable).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition Ycwf args:=YcNa Ysw args||YcNa block_reads args.
Definition Ycwg(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YIS f&&negb(Ycwf args)
|_=>false end.
Definition Ycwh:=Eval vm_compute in grow_preparation 14[strlit "account_deployable"].
Definition Ycwi f:=existsb(fun g=>bool_decide(f=g))Ycwh.
Example deploy_set_sites_checked:forallb(YaG Ycwg Ycwi)(functions guestAst)=true/\
excludes_site Ycwg Ycwi deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End QvC.
Module QDq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qad Qaw QQ QJ QG Qaa QaT Qqs Qvr QgP Qax QqO Qvi Qao QbL QfX QeM Qae Qaf QbX Qco QT QbC QU Qi3 QfR.
Open Scope N_scope.
Local Opaque evaluate.
Import Qix Qya QC9 QAl Qcw Qai QbE Qbr QcG Qau.
Example decoder_call_writers:forallb(YaG YHt Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(YaG YHt Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(YaG YHt QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QDq.
Module QaYS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qad Qaw QQ QJ QG Qaa QaT Qqs Qvr QgP Qax QqO Qvi Qao QbL QfX QeM Qae Qaf QbX Qco QT QbC QU Qi3 QfR.
Open Scope N_scope.
Local Opaque evaluate.
Import QaP QrU Qa1C Qay QJO Qa7e Qhi Qdd QaU Qkx QwG QqJ QaMk Qbu Qau QzH QVZ QaMl QaMm Qbn QyF Qpc.
Theorem Ycwj {F}(s t:state 64 F)f args b ls sh r hp fp sp:List.In f YcOB ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\ YPh s t(w2n hp).
Proof.
intros In M Ptr Ord(vs&Args&L&Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YcOA 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QrU.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaHV vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold Ybz in Ord;lia]].
- destruct(YXY vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold Ybz in Ord;lia]].
- assert(Fn:FLOOKUP Yh(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qam.Yaj s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YbBF en t hp fp sp v M Ptr Ord Run)as(count&_&_&Inc&P&O&Low&Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma Ycwk {F}(s t:state 64 F)hp fp sp r:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(YcO4,s)=(r,t) ->YaX r ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\ YPh s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YcO4,Yafn in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
exact(Ycwj s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcOD;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcOA 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End QaYS.
Module QaYT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qad Qaw QQ QJ QG Qaa QaT Qqs Qvr QgP Qax QqO Qvi Qao QbL QfX QeM Qae Qaf QbX Qco QT QbC QU Qi3 QfR.
Open Scope N_scope.
Local Opaque evaluate.
Import Qya QBd QGn QzH QjO Qbj Qay QaY Qpc Qdr Qbt Qam QaL QaO QaP.
Import asm.
Import lemmas.
Import panLang.
Import QZ QBd QaCv QyF QaMn QaMq QGn QjO Qbw Qfe.
Import asm.
Import panLang.
Import Qab QaMt QaMs QaMr QaMq QZ QaMu.
Theorem Ycwl {F}(start s u:state 64 F)p xs b ls rt q out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->Ya(set_locals ls(dec_clock s))YJl out ->reached b(set_locals ls(dec_clock s))q u ->YcOb q=true ->exists x len,code x=Yh/\reached YcOm x q u/\Ya x YJl out/\w2n out+56<=scratchStart/\
eval x YcOd=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcOj en u q C Visit Mark)as(st&z&Region&Guard&Tail).
pose proof(YP _ en C _ _ Region)as Cs;destruct(YcOk st z Cs Guard)as(-> &len&Len&Fit).
destruct scan_prefix_shape as(Shape&Clear&Reset&End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YcO1 st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YcOF start s st p xs decoder_body ls rt YcO1 M Base At Here Enter ClearAt eq_refl)as(out' &Out&Ext).
assert(EntryOut:Ya st YJl out)by(unfold Ya;rewrite(YcO7 en st YcO1 C ClearAt eq_refl);exact Output).
unfold Ya in EntryOut,Out;rewrite EntryOut in Out;injection Out as<-.
destruct(YcOo _ _ _ _ _ Cs Clear Tail Mark)as(mid&Z&After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YcOo _ _ _ _ _ Cm Reset After Mark)as(x&Init&Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached YcOm x q u).
{ destruct(Ya2 _ _ _ _ Last)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(YcOm,_)=_|- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaU _ _ no_nested_lane YcOn y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YJl \/k=strlit "f1" ->FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k YcOl=true/\framed k YcO1=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybi k YcOl(proj1 Bind)mid x None Init Logic.I);exact(Ybi k YcO1(proj2 Bind)st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(YcOp st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma Ycwm {F}(s t:state 64 F)e out len i dst:code s=Yh ->Ya s YJl out ->w2n out+56<=scratchStart ->eval s YcOd=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_&Body&_&_&End).
rewrite Body in At.
destruct(YcOz _ _ _ _ _ _ _ At eq_refl)as(pos&Pos&Mid).
rewrite(YcOw s len i Len I)in Pos;injection Pos as<-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in*.
assert(O:Ya mid YJl out)by(unfold mid,YJl,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcOz _ _ _ _ _ _ _ Mid eq_refl)as(lp&Lp&Seq).
change(eval mid YcOs=Some lp)in Lp;rewrite(YcOy mid out pos O P)in Lp;injection Lp as<-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in*.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,YcOt=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya2 _ _ _ _ Seq)as[(Bad&_)|(a&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ More)as[(_&Eq)|(a&z&Bad&_)];[symmetry;exact Eq|].
destruct Put as(rhs&Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(YcOt,_)=_|- _=>assert(Cz:code z=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaU _ _ no_nested_lane YcOu z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as<-.
assert(Small:w2n pos<32)by exact(YcOx len i Active Bound).
unfold ptr;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem Ycwn {F}(start s:state 64 F)p args b ls rt out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))YJl out ->forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(Ycwl _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)as(x&len&Cx&Scan&Out&Ext&Len&Bound).
destruct(YcOv x u _ out len Cx Out Len Scan eq_refl)as(entry&i&Ce&In&V&L&I&Active).
exact(Ycwm entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End QaYT.
Module QDw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qad Qaw QQ QJ QG Qaa QaT Qqs Qvr QgP Qax QqO Qvi Qao QbL QfX QeM Qae Qaf QbX Qco QT QbC QU Qi3 QfR.
Open Scope N_scope.
Local Opaque evaluate.
Import Qya QBd QGn QzH QjO Qbj Qay QaY Qpc Qdr Qbt Qam QaL QaO QaP.
Import asm.
Import lemmas.
Import panLang.
Import QZ QyF QBd QaCv QaMl QaMm QaMn QdN QcD Qab QQ7 QaU Qbu Qbn QoM QgI Qbe Qah Qau.
Import panLang.
Import QbG QaMo QaYS QaYT Qvu QaAD Qnh Qbb QVZ QwG Qkx.
Definition Ycwo {F}(s:state 64 F)(a:word 64):=exists hp fp sp,YaK s hp fp sp/\ Ybz hp fp sp/\w2n a+8<=w2n hp.
Lemma Ycwp {F}(u z:state 64 F)a:globals z=globals u ->Ycwo u a ->Ycwo z a.
Proof. intros G(hp&fp&sp&P&O&B);exists hp,fp,sp;split;[unfold YaK in*;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycwq {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YzQ ->YhR start key) ->let en:=set_locals ls(dec_clock s)in
Ya en YJl out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycwo en addr ->evaluate(b,en)=(r,t) ->Yaf r ->Ycwo t addr/\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>Ycwo u addr/\ YmB addr(memory s addr)u).
assert(Same:forall u z,Yy z=Yy u ->P u ->P z).
{ intros u z E(Room&Cell);split;[exact(Ycwp u z addr(f_equal snd E)Room)|exact(Yw5 addr(memory s addr)u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->YcO2 q=true ->Ya u YJl out).
{ intros q u V G;unfold Ya;rewrite(YcO7 en u q C V G);exact Out. }
assert(Caught:Yd0 decoder_body en P YcO4).
{ intros u o z Visit[(hp&fp&sp&Ptr&Ord&Hi)Cell]E Good.
destruct(Ycwk u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold YmB in*;rewrite Low by lia;exact Cell]. }
assert(Keep:Yd0 decoder_body en P decoder_body).
{ refine(Yyp decoder_body en P Same YcOL YcOM _ _ decoder_body decoder_plan).
- intros q Check;unfold YcOL in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(Ydq _(@Yhb F)_ Pure _ _ _(YP _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YcOK in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i&In&Eq);apply bool_decide_spec in Eq;subst e.
destruct(YcOY start s u p args decoder_body ls rt i e0 val(proj1 M)Constants At Here Enter Visit V)as(w& ->).
rewrite(YcOG u out i(KeepOut _ _ Visit eq_refl))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite Yq in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(Yae7 e0 u val Scalar V)as(w& ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(Ycwn _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,YmB in*;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as<- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as<- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YCn _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
*apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcOD u z _ o(YP _ en C _ _ Visit)E Good).
*apply bool_decide_spec in Clear;rewrite Clear.
refine(YbMg _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E Good;pose proof(YP _ en C _ _ Visit)as Cu.
destruct Call as(vals&Values&Lookup&T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite YWO in Lookup.
cbn[YcO0 extra.OPT_MMAP]in Values;rewrite(YcOG u out 8(KeepOut _ _ Visit eq_refl))in Values;injection Values as<-.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(Ynd 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(Ycwp u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(YbS1 st z _ Cu E)end|exact(proj1 Prior)]|].
unfold YmB;lazymatch type of E with evaluate(_,?st)=_=>pose proof(YbS0 st z(out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)ltac:(rewrite Yq by lia;lia)E)as K end.
rewrite(K addr)by(left;rewrite Yq by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YcOM in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(Ycwj u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold YmB in*;rewrite Low by lia;exact Cell]. }
assert(Flow:YaX r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow||contradiction).
exact(Keep en _ t(reached_root _ _) (conj Arenas eq_refl)Run Flow).
Qed.
Theorem Ycwr {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YzQ ->YhR start key) ->let en:=set_locals ls(dec_clock s)in
Ya en YJl out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycwo en addr ->evaluate(b,en)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(Ycwq start s t p args b ls rt r addr out
M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.
Theorem Ycws {F}(start s t:state 64 F)p args b ls rt ret addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YzQ ->YhR start key) ->let en:=set_locals ls(dec_clock s)in
Ya en YJl out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycwo en addr ->evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(Ycwr start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End QDw.
Module QaYU.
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
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah.
Definition after_open_site:=Seq preparation prepared.
Import QbC QaEz Q2q Qw3 QaM QvS Qai QbE QQ.
Import Parameters.
Theorem Ycwt {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists msg,Ya s(strlit "msg")msg/\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(Yko _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(Yko _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YP9 in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yko _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Yfh msg(eq_sym Sh))as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _(dec_clock x))=(Some(panSem.Return _),?z) |- _=>pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _|- _=>destruct H as(_&_&_&Tick);lia end. }
destruct(YbdY start x m C Open Vmsg)as(proc&Eq&Visit&Ptr&_).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(YcST start proc m(lower+1)M(YL3 start(lower+1)M Base Prior Saved)ltac:(lia)Visit Ptr).
Qed.
End QaYU.
Module QaYV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QC9 Qcy Qc1 QyE Qc4 Qdx Qeu.
Lemma Ycwu {F} mark parent(wrapper u:state 64 F)q:YpW mark parent ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->collect_sites(Yi4 mark)after_block_read=[] ->code wrapper=Yh ->reached after_block_read wrapper q u ->mark q=true ->exists x,reached after_block_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf2 mark _ _ D P after_block_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C Visit Here)as I.
unfold YeY in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yi4 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Ycwv {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycwe name n seq in
YpW mark seq ->YpW seqmark bind ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)after_block_read=true ->excludes_site(YhY seqmark(Yi4 seqmark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->collect_sites(Yi4 mark)after_block_read=[] ->collect_sites(Yi4 seqmark)after_block_read=[] ->YC0 after_block_read=true ->tail<>call ->Yi guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yh ->Yo wrapper base ->w2n base<=w2n Yz ->reached after_block_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(Ycwu mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Ycwu seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yph allocmark after_block_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,Ycwe in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem Ycww {F}(wrapper caller:state 64 F)base:code wrapper=Yh ->Yo wrapper base ->w2n base<=w2n Yz ->reached after_block_read wrapper YJ5 caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
apply(Ycwv wrapper caller base YJ5 hash_tail(strlit "h")32 hash_site YbpH YbpI);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem Ycwx {F}(wrapper caller:state 64 F)base:code wrapper=Yh ->Yo wrapper base ->w2n base<=w2n Yz ->reached after_block_read wrapper YvV caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yz.
Proof.
apply(Ycwv wrapper caller base YvV decode_tail(strlit "a")56 YHt YcNm YcNn);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaYV.
Module QaYW.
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
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import Qqs Qvr QgP QzG Q4g Qzk QeA QfH QaP QaZ Qkx QqJ QwG QaU.
Import list.
Import extra.
Import QaEu QC9 QiV Qbr Qam QY QQ7 Qbu.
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
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ Qbr QU Qbb QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QDq QbG Qya Qai QbE QyF Qvu QfZ Qvr Qi0 QDw QQv Qbu QQ7 QiV QaK Qaj QaYU Qga Qau QZ Qae Qav.
Import SourceSemantics.
Import Qzv QQv QQ7 Qbu Qag Qb4 QY Qau QaU Qaa QrE QaEx Qkx Qao Qab.
Import QaYV Qcy.
Example only_witness_hash:forallb(YaG YbpJ Yob)(functions guestAst)=true/\excludes_site YbpJ Yob after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yh ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_witness_hash)_ _ _ _ C(proj2 only_witness_hash)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpJ ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Ycwy {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yz ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->YcF after_block_read en(YmB addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=YiE addr initial).
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ynd 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Ycww en s base(YP _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbpN start s YJ5 M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpF=Some vs)in A;cbn[YbpF extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmn entry t Yc9 Yc8 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yx3,Yin,YnF;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End QaYW.
Module QaYX.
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
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import Qqs Qvr QgP QzG Q4g Qzk QeA QfH QaP QaZ Qkx QqJ QwG QaU.
Import list.
Import extra.
Import QaEu QC9 QiV Qbr Qam QY QQ7 Qbu.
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
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ Qbr QU Qbb QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QDq QbG Qya Qai QbE QyF Qvu QfZ Qvr Qi0 QDw QQv Qbu QQ7 QiV QaK Qaj QaYU Qga Qau QZ Qae Qav.
Import SourceSemantics.
Import Qzv QQv QQ7 Qbu Qag Qb4 QY Qau QaU Qaa QrE QaEx Qkx Qao Qab.
Import Qcy QaYV Qc1 Qeu Qcw QfZ.
Theorem Ycwz {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yh ->reached QG.entry_call start after_block_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->reached after_block_read wrapper p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yz.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(Yn _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YHt p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(Ycwx wrapper s base(YP _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yi guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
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
Theorem Ycx0 {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start after_block_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->reached after_block_read wrapper YvV s ->lower<=clock s ->exists hp fp sp,YaK s hp fp sp/\ Ybz hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y8 s).
{ refine(YkO YHt start s YvV lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yph YHt after_block_read wrapper s YvV(w2n base)decoder_call_allocations(YP _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem Ycx1 input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YN site(strlit "decode_account_from_leaf")args ->YcF after_block_read en(YmB a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
destruct(Ycwz start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YHt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Ywm _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycx0 start en u base lower M(Yae _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(Ycwr start u t YvV args b ls rt r a out M(Yae _ _ _ D)All Here Enter(YZG input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold YmB in*;rewrite Cell;exact Prior.
Qed.
End QaYX.
Module Qj5.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii.
Theorem Ycx2 input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->Ycvj st YaH 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycvl start _ _ _ M(Yae _ _ _ D)E Run).
Qed.
Theorem Ycx3 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys p u ->Ycvj u YaH 64.
Proof.
intros D start Root Later;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycx2 input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qj5.
Module Qgn.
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
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc.
Import SourceSemantics.
Import Qam QY QcG Qbv QaK QaYR QUh QeL Qa7 Qcz Qii Quf Qab QQv QwY Qdm Qai.
Import Qcy Qgc QeK QaYW QaYX QaYV QAe Qag.
Lemma Ycx4 {F}(en s:state 64 F)p args:code en=Yh ->reached after_block_read en p s ->YN p(strlit "key_to_nibbles")args ->args=YboR.
Proof.
intros C At Here;pose proof(YaU YboS Yob(proj1 dispatch_key_arguments)after_block_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboS]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOW)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma Ycx5 {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yh ->reached after_block_read en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaH=Some(ValWord buf) ->w2n buf+64<=w2n addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(Ycx4 en s site args C At Here)as ->.
change(FLOOKUP(globals s)YOW=Some(ValWord buf))in Buf.
cbn[YboR extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboQ _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qag.entry_ok YaH YqG)(functions guestAst)=true/\keeps_key YaH YqG after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yh.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Ycwc en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YcwZ in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(Ycwy start en base a p args(memory en a)M(Yae _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(Ycx1 input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yal YaH YqG(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as K.
apply(Ycx5 en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem Ycx6 input ctxt s0 k en last base nib owner tab stop lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->YsB en owner tab stop ->Yo en base ->w2n base<=w2n Yz ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->w2n YG<=w2n owner ->w2n YG<=w2n tab ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YsB last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(Ycwd en last owner tab stop result(path_mapped _ _ _ _ M Root)Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;destruct Where as[->|(off&B& ->)];rewrite Yq by(pose proof(w2n_lt base);lia);lia.
Qed.
End Qgn.
Module QaYY.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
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
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc.
Import SourceSemantics.
Import Qam QY QcG Qbv QaK QaYR QUh QeL Qa7 Qcz Qii Quf Qab QQv QwY Qdm Qai.
Import Qcy Qgc QeK QaYW QaYX QaYV QAe Qag.
Local Opaque guestAst Yh.
Import QHX Q28 Q1U Qgn Qcn Qc9 QvJ Qj5 QGu QaNT Qp3 QeL Qa7 Qfy.
Theorem Ycx7 input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRS true start sys ptr C Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcRT true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe(eq_refl:Yfc Yd4 YHT YM8(Yi guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcwN input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YP _ _ C _ _ Visit)as Cs;destruct(Ycvd key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yal _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Import QQK Qcz Qjg Qii.
Theorem Ycx8 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys ->reached(Yi guestFn_process_checked_system_transaction)sys p u ->Ycvj u YaH 64.
Proof.
intros D start Root Later;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe(eq_refl:Yfc Yd4 YHT YM8(Yi guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycx2 input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem Ycx9 input ctxt s0 k sys en t base bs tab lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys ->reached(Yi guestFn_process_checked_system_transaction)sys after_block_read en ->Yo en base ->w2n base<=w2n Yz ->YEU en base bs tab ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop,Yo t stop/\w2n base<=w2n stop<=w2n Yz/\YEU t stop bs tab/\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Ce.
destruct(Ycx8 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YjW en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yhw after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(YcvI t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YcvH en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yar _ _(proj1 Qc9.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yar _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaYY.
Module QaYZ.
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
Import QeL QaT Qc2 Qcz QdQ.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qaz QGu QxR QcE QaYY Qsh.
Theorem YcxA {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys ->exists buf base,Yo sys base/\w2n buf+64<=w2n base/\
forall p en,reached(Yi guestFn_process_checked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init(eq_refl:Yfc Yd4 YHT YM8(Yi guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Reach)as Cs.
destruct(YcT0 start st M B Reach)as(buf&Buf&Floor).
assert(At:reached Yeo st Qc2.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yph fresh_tx_site Yeo st sys Qc2.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yal _ _ Table _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem YcxB input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")key ->Yo sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Yfc Yd4 YHT YM8(Yi guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YIc input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Ycx7 input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(YcxA start sys M(Yae _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF QaRG Qcy Qfn QaX QAe Qag QvB Quk QbE Qai QaM QaYI Qem QaYJ QxH QiQ QaYK QaS QeK QiT Qcz Qsh QMS QLV Qbv QaRZ Q9V QaYC QHX Q1U.
Import QcE Qan Q28 Qk2 QaNl Q41 Qvb QaYL QjR.
Lemma YcxC {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yz/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yo after hp/\
Yan after owner 8 src/\YHB after frontier src 20 24/\
forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YAF after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YNM start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qvb.YcaQ mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YQ _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcR1 _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcPn mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target
Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
Lemma YcxD {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YNM start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qvb.YcaQ mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
Lemma YcxE {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
pose proof Root as At.
destruct(YNM start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yar(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (YdZ 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycvw mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem YcxF {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdZ 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->Yo sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(YtW start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(YcxD start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(YcxE start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(Ycw7 sys mid second base FreshKeep F1)).
destruct(YcxC start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(Ycw7 sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yar(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (YdZ 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycvx second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot|change(YHB(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QaYa.
Module QaYb.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB Quk QbE Qai QaM QaYI Qem QaYJ QxH QiQ QaYK QaS QaYL QeK QiT Qcz Qan Qsh QMS QLV Qbv QaRZ Q9V QaYC QcE QHX Qaj Qav QQq QaNk QaY8 QaYN QaYO.
Import SourceSemantics.
Local Opaque guestAst.
Import Q41 QjR QaYZ QaYM QaYa QaNT.
Theorem YcxG input ctxt s0 k sys wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys ->follows_route YcRL(Yi guestFn_process_checked_system_transaction)sys YZw wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock wrapper ->exists st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yi guestFn_process_checked_system_transaction)sys/\
reached(Yi guestFn_process_checked_system_transaction)sys block_lookup_tail st/\
reached(Yi guestFn_process_checked_system_transaction)sys(Yi guestFn_get_code)lookup/\evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yi guestFn_process_checked_system_transaction)sys YR0 ready/\follows_route YcwK YR0 ready YZw wrapper/\Yl ready=Yl codefin/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\
Yo st cur/\aligned 3 cur/\w2n cur<=w2n Yz/\
Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yo sys owner/\clock wrapper<=clock sys/\YsB st owner ct ce/\YQd st owner tab cur ct ce/\
(forall h,Yo fin h ->w2n h<=w2n Yz ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(YsB fin owner ct ce ->YsB lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yz ->w2n lim<=w2n h ->YEU fin lim bs bt ->exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YEU lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yz ->YQd fin owner tab cur ct ce ->exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YQd lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(YcwL start sys wrapper(proj1 M)AtSys Route)as(mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
assert(FreshAt:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcxC start sys mid mark after target M B FreshAt New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yh).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yh);rewrite E.
change(code mid=Yh);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YP _ _(proj1 M)_ _ Root). }
destruct(Ycvy _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YMJ _ _ _ _ _ Path).
destruct(YcxF start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YAF done_ owner ct ce cr).
{ apply(YcaP second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold YkF;lia|cbv[cr record_offset];lia|change(Yan(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YHB(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YAF(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcPh start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(YcxD start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold Yo in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc2.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yo in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(YcxB input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yan second base 8 src)by(change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YHB second h src 20 24).
{ change(YHB(Yl second)h src 20 24);rewrite Frame;change(YHB after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(YcwP second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YHB second frontier src 20 24)by(change(YHB(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTU second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yo in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(Yn _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YBh _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Yc5 second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yo fin f ->w2n f<=w2n Yz ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result f)by(change(Yo(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yo(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(YsB(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yo(Yl result)f);rewrite FinalFrame;exact Hf.
++change(YEU(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result floorp)by(change(Yo(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YQd result base src cur ct ce)by(change(YQd(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YcwM result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End QaYb.
Module QaYc.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB Quk QbE Qai QaM QaYI Qem QaYJ QxH QiQ QaYK QaS QaYL QeK QiT Qcz Qan Qsh QMS QLV Qbv QaRZ Q9V QaYC QcE QHX Qaj Qav QQq QaNk QaY8 QaYN QaYO.
Import SourceSemantics.
Local Opaque guestAst.
Import Q41 QjR QaYP Qbz Qk2 Q9r QaNl QQq QaYQ QMS QaYZ QaYM QaYb QaNT Q3e QaYG Qru.
Lemma YcxH {F}(s:state 64 F)hp bs tab(old small:word 64->N->Prop):
(forall b n,small b n ->old b n) ->Yyb s hp bs tab old ->Yyb s hp bs tab small.
Proof.
intros Sub(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n(Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n(Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaYc.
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
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG QPH Qc2 QaM Qai QaV QNh QaYc QaYM QaNT Q3e Qru Q41 QaYZ Qk2 Q4Z.
Definition YcxI:=match YR0 with Seq p _=>p|_=>Skip end.
Definition YcxJ:=match YR0 with Seq _ p=>p|_=>Skip end.
Definition YR2:=match YcxJ with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:YZw=YR2.
Proof. vm_compute;reflexivity. Qed.
Lemma YcxK {F}(s t:state 64 F):evaluate(YcxI,s)=(None,t) ->t=s.
Proof.
change YcxI with(If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];discriminate|congruence].
Qed.
End QaYd.
Module Qmr.
Import alist.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV.
Definition Ys8:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition Yzw:=match YhQ with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Lemma YcxL {F}(s sys:state 64 F)p q:Seq p q<>sysbody ->excludes_site YHT YVp p=true ->mapped s ->reached(Seq p q)s sysbody sys ->exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys/\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[congruence|].
inversion E;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(proj1 M)No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End Qmr.
Module QaYe.
Import alist.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QbW Qbf Qmw Qa0 QWS Qa1 QaE Qat.
Lemma YcxM {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(YdB,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QaYe.
Module Qq9.
Import alist.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV.
Import QPH Qru Qmr QaYe QbW QaX QaM Qai.
Definition Yi1:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition YAD:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition YNq:=match Yfu with Seq p _=>p|_=>Skip end.
Definition YyI:=match Yfu with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq YAD YyI.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,reached QG.entry_call start Yi1 s ->evaluate(Yi1,s)=(None,t) ->lower<=clock t ->Ycvs s ->Ycvs t.
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
End Qq9.
Module QaYf.
Import alist.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Local Abbreviation checked_body:=(Yi guestFn_process_checked_system_transaction).
Import Qq9 Qau.
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Definition request_loop:=match Qc5.declaration_named(strlit "i")Yh9 with|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.
Hypothesis M:mapped start.
End RequestPath.
End QaYf.
Module Qd7.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z QaXz Qgz QbT Qg7 Qhp QhR QaL QaG QZ Qdd QaY8 QY QaH QaYf.
Definition Yof {F}(s:state 64 F)bo limit(fields:list(N*word 64)):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit/\YaJ limit(globals s) /\
forall off v,List.In(off,v)fields ->off+8<=88/\Yan s bo off v.
Lemma YcxN {F}(s t:state 64 F)bo limit fields:globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->Yof s bo limit fields ->Yof t bo limit fields.
Proof.
intros G W D(B&Gap&Floor&Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[now rewrite D|unfold Yj;rewrite W;exact Val]].
Qed.
Lemma YcxO {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:mapped s ->Yof s bo limit fields ->QJ.entry_call s(YOw k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yof t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Ent Run.
destruct(Ycuu k s t args pc ls sh ret limit(Ycuv limit(memory s))M Ent Floor ltac:(auto)ltac:(intros a L;reflexivity)Run)as(New&W).
split;[rewrite(Ycuw k _ _ _ _ _ _ _(proj1 M)Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite W;[exact Val|destruct Floor as(h&Ptr&Lo&Hi);rewrite Yq by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma YcxP {F}(s t:state 64 F)bo limit fields off e v:Yof s bo limit fields ->eval s e=Some(ValWord v) ->off<88 ->
(forall k x,List.In(k,x)fields ->k<>off) ->evaluate(Store(Yfs(strlit "bo")off)e,s)=(None,t) ->Yof t bo limit fields/\Yan t bo off v.
Proof.
intros(Bo&Gap&Floor&Fields)V Bound Away Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(YbK _ _ _ _ _ _(YdC _ _ _ _ Bo)V Run)as(Dom&At&W).
destruct(Ybl _ _ _ _ Run)as(_&G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[now rewrite D|]].
unfold Yj;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma YcxQ {F}(s t:state 64 F)bo limit fields off e:mapped s ->Yof s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->evaluate(Store(Yfs(strlit "bo")off)e,s)=(None,t) ->Yof t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Bound Above Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(Ybl _ _ _ _ Run)as(_&G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold Yj;rewrite(Yr6 s t(Yfs(strlit "bo")off)e(bo+n2w off)%w(w2n bo+off)M(YdC _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite Yq by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End Qd7.
Module Qhh.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z QaXz Qgz QbT Qg7 Qbc Qak QbB Qd7 Qhp Qmr QaY8 Qab QaG QY.
Lemma YcxR {F} k key args q(s sys:state 64 F):mapped s ->YVp(YOw k)=true ->let p:=DecCall key One(YOw k)args q in reached p s sysbody sys ->exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin)in
QJ.entry_call s(YOw k)args pc ls sh/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\
reached p s q mid/\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in*;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(Yfi _ _ _ _(proj1 M)Edge)No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One|- _=>destruct(Yfh v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition YcxS key off(q:prog 64):=Seq(Store(Yfs(strlit "bo")off)(Var Local key))q.
Lemma YcxT {F}k key args off q(s sys:state 64 F)bo limit fields:mapped s ->YVp(YOw k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->Yof s bo limit fields ->let body:=DecCall key One(YOw k)args(YcxS key off q)in reached body s sysbody sys ->exists mid value,reached body s q mid/\reached q mid sysbody sys/\Yof mid bo limit fields/\Yan mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(YcxR k key args(YcxS key off q)s sys M Allow R)as(pc&ls&sh&value&fin&Ent&Call&At&Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yof st bo limit fields)by(exact(YcxO k s fin args pc ls sh(ValWord value)bo limit fields M L Ent Call)).
destruct(YcxL st sys(Store(Yfs(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(mid&StoreRun&Next&Visit).
destruct(YcxP st mid bo limit fields off(Var Local key)value Ls ltac:(apply YaS)Bound Apart StoreRun)as(Kept&Slot).
exists mid,value;split;[eapply Yn;[exact At|exact Visit]|auto].
Qed.
Definition YcxU:=match Ysj with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))))=>q|_=>Skip end.
Lemma YcxV {F}(s sys:state 64 F)bo:mapped s ->Yof s bo(w2n bo+88)[(64,n2w 0)] ->reached Ysj s sysbody sys ->exists q,reached Ysj s YcxU q/\reached YcxU q sysbody sys/\Yof q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(YcxT BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Init R)as(a&_&A&Ar&La&_).
destruct(YcxT BlockAllocate(strlit "rcs")_ 32 _ a sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M A)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Ar)as(b&_&B&Br&Lb&_).
pose proof(Yn _ _ _ _ _ _ A B)as AB.
destruct(YcxT BlockList(strlit "logs")_ 40 YcxU b sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&_&C&Cr&Lc&_).
exists c;split;[eapply Yn;[exact AB|exact C]|auto].
Qed.
End Qhh.
Module QhV.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z QaXz Qgz Qg7 Qhp Qmr QaY8 Qab QaG QY Qhh QbT Qb2 Qd7 QhR QaQ Qak Qad Qae Qbm Qbc.
Definition req_args:list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition YcxW:=match YcxU with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma YcxX {F}(s sys:state 64 F)bo:mapped s ->Yof s bo(w2n bo+88)[(64,n2w 0)] ->reached YcxU s sysbody sys ->exists u arr,reached YcxU s YcxW u/\reached YcxW u sysbody sys/\
w2n bo+88<=w2n arr/\Yof u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(YcxR BlockAllocate(strlit "reqs")req_args(YcxS(strlit "reqs")56 YcxW)s sys M eq_refl R)as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(YcxO BlockAllocate s fin req_args pc ls sh(ValWord value)bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs&Args&Look&NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YOw BlockAllocate)with(strlit "alloc")in Look;rewrite Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en fin(n2w 128) (ValWord value)(proj1 M)eq_refl Run)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
assert(End:w2n bo+88<=w2n value/\w2n value<=w2n Yz).
{ destruct L as(_&_& (base&Ptr&Bound) &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as<-;exact Bound. }
set(next:=Yab value(n2w 128))in*;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yof st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(YcxL st sys(Store(Yfs(strlit "bo")56)(Var Local(strlit "reqs")))YcxW ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(u&Write&Next&Visit).
destruct(YcxP st u bo _ _ 56(Var Local(strlit "reqs"))value Ls ltac:(apply YaS)ltac:(lia)ltac:(intros j x[E|[]];apply(f_equal fst)in E;cbn in E;lia)Write)as((Bo&Bound&Floor&Fields) &New).
exists u,value;split;[eapply Yn;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x[Pair|Old];[injection Pair as<- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma YcxY {F}(s sys:state 64 F)bo arr:mapped s ->Yof s bo(w2n arr+128)(req_fields arr) ->reached YcxW s sysbody sys ->exists t,reached YcxW s Yww t/\reached Yww t sysbody sys/\Yof t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(Yfs(strlit "bo")80)(Var Local(strlit "ntx")))Yww).
destruct(YcxT BlockList(strlit "rls")_ 72 tail s sys bo _(req_fields arr)M eq_refl ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)L R)as(u&_&A&Rest&Lu&_).
destruct(YcxL u sys(Store(Yfs(strlit "bo")80)(Var Local(strlit "ntx")))Yww ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t&StoreRun&Next&Visit).
exists t;split;[eapply Yn;[exact A|exact Visit]|split;[exact Next|]].
apply(YcxQ u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)StoreRun).
Qed.
End QhV.
Module Qhc.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QhY QfY QaB Qb2 QbT Qd7.
Definition YcxZ f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(YaG(YkG "bal_init")YcxZ)(functions guestAst)=true/\
checked_spine(YkG "bal_init")YcxZ Ysj=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycxa {F}(s a b:state 64 F):code s=Yh ->reached Ysj s Yww a ->reached Ysj s Yww b ->a=b.
Proof. intros C A B;exact(YccK _ _(proj1 builder_spine_checked)Ysj s a b Yww(proj2 builder_spine_checked)C eq_refl A B). Qed.
End Qhc.
Module QhX.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC QaX Q7Z QfS Qbd Qgz Qhp QeS Qht QbW QgY Qau QaXX Qgi Qcw Qai QyB Qkp Qpw QjL Qb2 Qd7.
Lemma Ycxb {F}(s t:state 64 F)bo limit fields:mapped s ->Y8 s ->Yof s bo limit fields ->evaluate(YPo,s)=(None,t) ->Yof t bo limit fields.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Fields)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "bal_init")=Some([],(Yi guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YcvC en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yar _ YSd _(Yi guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz&Dom&Word);split;[exact Sz|split;[change(memaddrs mid(bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QhX.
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
Import QN QT QU QZ Qaw Qdd QaC QaN Qgy QaL Qc5 QaG Qbc QaO QiO Qak QaGR QaGj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaHc QYg QaJ6 QaJ5 QaLD QaLE QaIQ Qab.
Import lemmas.
Lemma Ycxc {F}(s t:state 64 F)pl payload off n out:Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "o_wd")off ->Ya s(strlit "nwd")n ->w2n pl+136<dimword 64 ->evaluate(YbyP,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(YbK s u _ _ _ _(Ybe _ _ _ _ P)V Write)as(_&Word&_).
pose proof(proj1(Ybl _ _ _ _ Write))as L.
assert(Keep:Yc2x 56(match YbyP with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply Yc32;[lia|first[apply Yc30|apply Yc31]|]|apply Yc2y]. }
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_&_&Frame);rewrite Frame;[exact Word|left;rewrite Yq by lia;lia].
Qed.
Theorem Ycxd {F}(s t:state 64 F)pl payload len bal wd out:code s=Yh ->Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->evaluate(Yc94,s)=(Some(panSem.Return out),t) ->exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows/\memory t(pl+n2w 56)%w=panSem.Word count/\
w2n payload<=w2n rows/\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(YcIX s t pl len bal wd out C P L B W Fit Run)as(_&_&Cnt&_).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Next& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as<-.
rewrite C in Look;destruct(YcIW _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yc6G st z(bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia)Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall k x,k<>strlit "nwd" ->Ya s k x ->Ya b k x)by(intros k x Ne H;unfold b;apply Yat;[congruence|exact H]).
exists(payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(Ycxc b last pl payload wd(n2w(w2n(bal-wd)%w/44))out(K(strlit "pl")_ ltac:(discriminate)P)(K(strlit "p")_ ltac:(discriminate)Buf)(K(strlit "o_wd")_ ltac:(discriminate)W)ltac:(unfold b;apply YaS)Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound(w2n bal-w2n wd)44(w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le(w2n bal-w2n wd)44 ltac:(lia));lia.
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
Import QN QT QU QZ Qaw Qdd QaC QaN Qgy QaL Qc5 QaG Qbc QaO QiO Qak QaGR QaGj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaHc QaIQ QYg QaJ6 QaJ5 QaLE QaIx QfW.
Import lemmas.
Import QaLF QaGS QJ Qaa Qae QbH Qdk QaGk QaS Qad QQ QaGO QaYg.
Definition Ycxe(mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\w2n base<=w2n rows/\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem Ycxf {F}(s t:state 64 F)pl hp base lo wd bal len out:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YbyS,s)=(Some(panSem.Return out),t) ->Ycxe(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(Yc93 s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Yc95 b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yh)by(rewrite<-C1,C2;exact(proj1 Mb)).
unfold Ycxe;rewrite<-Mem;apply(Ycxd u last pl base len bal wd out C).
all:first[exact(Inherit(strlit "pl")pl ltac:(discriminate)P)|exact(Inherit(strlit "p")base ltac:(discriminate)Base)|exact(Inherit(strlit "len")len ltac:(discriminate)L)|exact(Inherit(strlit "o_bal")bal ltac:(discriminate)B)|exact(Inherit(strlit "o_wd")wd ltac:(discriminate)W)|assumption].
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
Import QN QT QU QZ Qaw Qdd QaC QaN Qgy QaL Qc5 QaG Qbc QaO QiO Qak QaGR QaGj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaHc QaIQ QYg QaJ6 QaJ5 QaY Qay Qb4 QaIS QaGX Qg5 Qa00 QaGU QaGP QaJ7 QaIW QJ Qaa QaJ8 QaB Qbe QfI Qah QQ QaLC QaLG Qae Qad QaIx QYD Qk8 QaGS QG.
Import lemmas.
Import QaLH QaLI QaLJ QaYh.
Lemma Ycxg {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Yc9D s ->Yo s hp ->w2n hp<=w2n Yz ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(Yc9D,s)=(Some(panSem.Return out),t) ->Ycxe(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(YaD YcIc _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YWX s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcO _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcO _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybl _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybl _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
apply(Ycxf z t pl hp base lo wd bal len out(YQ _ _ _ _ Count(YQ _ _ _ _ Ptr M))ltac:(unfold Yo;rewrite Gz,Gb;exact H)Hi Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap NoWrap Run).
Qed.
Definition Ycxh keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yo s hp ->w2n hp<=w2n Yz ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->YcIe s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->Ycxe(memory t)pl base len.
Lemma Ycxi:Ycxh Yc9B Yc9C.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(YcIf s Yc9B Vars)as Ready.
destruct(YcIS start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Ycxg start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold Yo;rewrite Gl;exact H)Hi Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap NoWrap Run);apply T,Ready;cbn;auto.
Qed.
Lemma Ycxj keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->Ycxh(key::keys)p ->Ycxh keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yxh _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcIe b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap NoWrap New Tail).
Qed.
Theorem Ycxk:Ycxh[]YcIj.
Proof.
do 4(apply Ycxj;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(Ycxi F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn[Yc9B List.In]in*;tauto.
Qed.
Import QaLH QaLI QeD.
Lemma Ycxl a e p:Ycxh[]p ->Ycxh[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(YcO _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybl _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YQ _ _ _ _ Put M)R ltac:(unfold Yo;rewrite Gl;exact H)Hi Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap NoWrap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma Ycxm:Ycxh[]YcIp.
Proof. apply Ycxl,Ycxl,Ycxk. Qed.
Theorem Ycxn {F}(start s t:state 64 F)hp scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcIm s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YcIm,s)=(Some(panSem.Return out),t) ->Ycxe(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(YaD YcIn YcIo _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YWX s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcIo s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybb _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(Yao3 _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yo s ptr)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yab hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcIp b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(Ycxm F start b last top scratch hp base len out Ms(YQ _ _ _ _ Call M)Rb);
[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaS|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End QaYi.
Module QaYj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaC QaN Qgy QaL Qc5 QaG Qbc QaO QiO Qak QaGR QaGj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaHc QaIQ QYg QaJ6 QaJ5 QaY Qay Qb4 QaIS QaGX Qg5 Qa00 QaGU QaGP QaJ7 QaIW QJ Qaa QaJ8 QaB Qbe QfI Qah QQ QaLC QaLG Qae Qad QaIx QYD Qk8 QaGS QG.
Import lemmas.
Import QaLH QaLI QeD.
Import QaLJ QaLK QaGZ QH2 QaGv Qab Qa2 Qag ProtectedGlobal.
Import GasLimit.
Import QaLL QaVw QaGn QaGt QaGv Qjd QY QaYi QaYh.
Theorem Ycxo {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YWF s ->Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yz ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->extra.OPT_MMAP(eval s)Ybyj=Some[ValWord raw;ValWord n] ->evaluate(YWF,s)=(Some(panSem.Return ret),t) ->Ycxe(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcIv _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(YcIt pl)+32=w2n pl)by(apply YcIu;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Ycxn start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(YcIr start entry z pl(YcIt pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybe inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbK inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbI(strlit "ssz_offs")_(Ybx(strlit "ssz_offs")6)YcIm eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybyl u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply Yq;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(Ybzw F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows&count&X&Y&Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows/\memory last(pl+n2w 56)%w=panSem.Word count/\w2n raw<=w2n rows/\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD Qjj Qjd Qak Qpb QaG.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHF Qaj QkK QrO QQw QaHE Qia QaHa QaHb QaJA QaL Qad QaJB QaVr QaGZ QaN QaGL Qak Qcf QaGb Qgy QaHC Qaf Qa4 Qab.
Local Opaque guestAst evaluate_decls.
Import QaVx QaYj QaYh.
Definition Ycxp(mem:word 64->word_lab 64) (pl:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\
sourceBase<=w2n rows/\w2n rows+44*w2n count<=w2n pl.
Theorem Ycxq input start final base scratch:mapped start ->Yc9J input start final base scratch ->sourceBase<=w2n base<=w2n Yz ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in Ycxp(memory final)(Yab si(n2w 96)).
Proof.
intros M(s&t&len&ret&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)BaseLo si.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yab si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Y9F _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yxh _ _ _ _ V0)as(lo& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yxh _ _ _ _ V1)as(vh& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yxh _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YcmM start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(YgK _ _ _ _ Ybyt _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybys b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybyj=Some[ValWord raw;ValWord n]).
{ cbn[Ybyj extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yo c pl)by(unfold Yo;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(Ycxo start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(pose proof(w2n_lt pl);lia)Args Ec)as(rows&count&Ptr&Num&Low&End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yz)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QaUj Qau Qav.
Theorem Ycxr input ctxt s0 k s t base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->Yo s base ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in Ycxp(memory t)(Yab si(n2w 96)).
Proof.
intros D At Run H;destruct(Yc17 input ctxt s0 k s t D At Run)as(b&scratch&Hb&Bytes).
unfold Yo in H,Hb;rewrite H in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YciV(set_clock k s0)s M(Yae _ _ _ D)At)as(hp&fp&sp& (Hp&_) &Low&High&_).
rewrite H in Hp;injection Hp as<-.
exact(Ycxq input(set_clock k s0)t base scratch M(proj2(Yc9K input(set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End QaYk.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaYk.
Lemma Ycxs m1 m2 pl:Ycxp m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->Ycxp m2 pl.
Proof. intros(rows&count&Ptr&Num&Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QaVh QjC.
Definition YhA {F}(start:state 64 F)(si:word 64) :=forall ws,Yo(YcC start)ws ->w2n ws+640<=w2n si.
Theorem Ycxt input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->Yd4 p=true ->exists si pl fin key b,YhA start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycxp(memory b)pl/\Y9G b pl fin/\Y8 b/\Yb5 b Yc9 Yc8 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjp input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjw c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(YckC _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yo in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycxr input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycxs(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YcjX c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaK in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEv start d Ygs M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(Ygs,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yal _ _(proj1 mpt_scratch_checks)YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ycip input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycip input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
Qed.
End QhQ.
Module QaYl.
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
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf Qe8 QaN Qcd Qau QbH.
Import Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QaVg QdK QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii Qam Qay QaZ Qak QaW2 Qgb QaW5 Qc1 Qeu QDz QaW6 Qbi QfC QaVD QDy.
Example state_init_checks_floor:YC0(Yi guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycxu {F}(s t:state 64 F)low rv:mapped s ->YaJ low(globals s) ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return rv),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t rv(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(Yph YH0 root s u YOv low(proj2 block_record_floor_checks) (proj1 M)state_init_checks_floor Floor At eq_refl)as(bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last rv eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(Yar _ _(proj1 block_pointer_after_init) (YBc,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem Ycxv {F}(s u:state 64 F)high:mapped s ->YaJ high(globals s) ->reached YcQU s Yeo u ->exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(Ycmo(panLang.Call(Some(None,None))(strlit "state_init")YGK)YcR0 s Yeo u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(Ycmz z u(proj1(YQ _ _ _ _ Init M))Rest)as<-.
destruct(YbE _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Ycxu(set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End QaYl.
Module QaYm.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVi QaVm QaVl QaW4 QaW5 QaW6 QfC Qa7 QaNI QaYk QhQ QaYl.
Theorem Ycxw input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yeo u ->exists si pl(fin bs:word 64),YhA start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\
w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaJ(w2n fin)(globals u) /\Ycxp(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd4 Yeo=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjv HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ycxt input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmK v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ycmx db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxv z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(Ycxs(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.
End QaYm.
Module QaYn.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaX4 QaV6 QaX6 Qfj Qa7 QaX5 QhQ QdD QaYk QaYm.
Theorem Ycxx input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->exists h hdr si pl key bs arr n,YhA start si/\reached QG.entry_call start YxO h/\
reached YxO h(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo h hdr/\w2n hdr<=w2n Yz/\YcA h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\
w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycxp(memory h)pl/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoF h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycpx input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycq9 st sys pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqk st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yo in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycq5 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QaYn.
Module QaYo.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
Import QaPC QaPB Qai QaOl.
Import QaTg QaTi QaTk QfD QaTV QeV QaOh QaKp QaTX QaOX QaOm QaTW Qfu QaTh QaUb QaTl.
Definition Ycxy(first second:word 64) :DescriptorPairCheck:=
{|accept_pair:=fun _ p n=>p=first/\ n=second|}.
Definition YJP {F}(s:state 64 F)(slot first second:word 64):=memory s slot=Word first/\memory s(slot+n2w 8)%w=Word second.
Lemma Ycxz {F}(s:state 64 F)slot h first second:YJP s slot first second<->
@Ym1(Ycxy first second)F s slot h 1.
Proof.
split.
- intros(P&N)j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first/\memory s(slot+n2w 8)%w=Word second/\first=first/\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p&n&P&N& -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma Ycy0 {F}(row st:state 64 F)key i slot first second:code row=Yh ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->YJP row slot first second ->follows_route[binding_tail;seq_first]Yiu row indexed_set_call st ->YJP st slot first second.
Proof.
intros C Ix Key Low Room(P&N) (b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")key)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDn entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia)Run)as(width&Limit&_&G&Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite Yq by lia;lia);exact N.
Qed.
Theorem Ycy1 input ctxt s0 k hdr lower row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yiu row ->YcWD row hdr h ->Ycfi row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->YoF row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YJP row slot first second ->evaluate(Yiu,row)=(None,t) ->lower<=clock t ->YJP t slot first second.
Proof.
intros D start Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHl _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya3 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yiu row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcVt input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcWB input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcVs start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbE _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkH;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgH row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(Ycfk row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcW9 start row Yiu M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YJP st slot first second)by(apply(Ycy0 row st key(n2w i)slot first second(YP _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YcgF st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVu st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcY _ _ _ _ Inc)as(val&_& ->).
pose proof(Yci7(pair_check:=Ycxy first second)start lower M Base)as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h hdr slot 1 ptr len v Visit Hin(Ycfk st h Owned Fst)Ptr Len Good(proj1(Ycxz st slot h first second)Wst)ltac:(lia)Low Ord Order T Call Time)as(_&After).
exact(proj2(Ycxz mid slot h first second)After).
Qed.
End QaYo.
Module QaYp.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC QaSX Qg3 QaSb QaV QaSd QaS9.
Definition after_request_encoding:=match YJ7 with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Ycy2 {F}(s t:state 64 F) (hdr:word 64)ret:mapped s ->YaJ(w2n hdr)(globals s) ->evaluate(YJ7,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YJ7 s after_request_encoding u/\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
Yo u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yz/\Yccn u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yi guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceJ en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a B;apply Older;lia.
Qed.
End QaYp.
Module QaYq.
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
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import Parameters.
Import QaT6 QaTS QaT5 QaTR QaSk QaST QaOQ Qcd QPG Qa2 ProtectedGlobal QaOU QaNq QaSQ Qab Qau QcE Qcw Qai QaOP QJ.
Import QaTU QaOM Qyk.
Definition Ycy3 {F}(s t:state 64 F) (hdr:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem Ycy4 {F}(s t:state 64 F)h hp hdr live kinds node ret:mapped s ->Y8 s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->Yb5 s Yc9 Yc8 YG ->evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(Ycf3 s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)as(fr&head&post&next&At&Loop&Stack&Frames&Grow&PH&DH&AH&Older&Exit).
pose proof(YcfY head post h next hdr fr[fr]live kinds(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(YcfW s head _(proj1 M)At Lay)Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_&_&_&_&_&_&Room&_);lia.
Qed.
Theorem Ycy5 {F}root(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start(Yi guestFn_node_rlp)s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yi guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M Low(Runtime&Arena)At Pool Typed In Nd E.
destruct(YcVb root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
pose proof Pool as(_&_&_&Hp&_);destruct(Runtime s hp At Hp)as(Cap&Lay).
destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:Ycy3 en z hdr).
{ apply(Ycy4 en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End QaYq.
Module QaYr.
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
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import list.
Import QaSL QcE Qae QaY Qay.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QcE Qcd Q4g QaN ProtectedGlobal Qa2 QRm Qay.
Definition header_keccak_args:list(exp 64):=[Ykh(strlit "pl")64;Ykh(strlit "pl")72;loc "bh"].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSe Qcd QcE Qae QaYq QaXB QaSM.
Theorem Ycy6 {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YJU s YPc YRC ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Yccn s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\Ycy3 s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by lia.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycds entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem Ycy7 {F}(s t:state 64 F)hdr dst ret:mapped s ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit E.
destruct(YaD(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(YhL _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Ykh(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbE _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Ykh(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Ykh(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yg4 s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(Ybmp s u(Ykh(strlit "pl")64)(Ykh(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem Ycy8 {F}(s t:state 64 F)base hp n rh bh hdr ret:mapped s ->YJU s YPc YRC ->Yb5 s Yc9 Yc8 YG ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->Yccn s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(YaD(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(Ycy6 s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G&Tu).
pose proof(YhL _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb5 u Yc9 Yc8 YG)by(unfold Yb5;rewrite G;exact Layout).
pose proof(Ycy7 u t hdr bh ret(YQ _ _ _ _ Hash M)LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End QaYr.
Module QaYs.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ QaOX QaKv QcE.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import Qds QaOl QaOk Q6q QRR QaOm QaPD QaPB Qai.
Import QgD Qav Qaj Qae QaN QaTW QgL QaTe QaTX QeV QfD QaSk QaRt QaKq Qzl Qdf QaYo QaTg QaTl QaUb.
Theorem Ycy9 input ctxt s0 k head t hdr mark lower arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yu4 head ->YcWD head hdr mark ->Ycfi head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->YoF head arr mark n ->n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->YxL start hdr arr) ->w2n hdr<=w2n mark ->YJP head slot first second ->w2n slot+16<=w2n mark ->YxL start hdr slot ->evaluate(Yu4,head)=(None,t) ->lower<=clock t ->YJP t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YccB start mark hdr lower M(Yae _ _ _ D)Low Prior Saved)as Writes.
pose proof(YcgK input ctxt s0 k hdr lower D(Yci8 start lower M(Yae _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached Yu4 head Yu4 s ->YcWD s hdr mark ->Ycfi s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoF s arr mark n ->YJP s slot first second ->evaluate(Yu4,s)=(None,t) ->YJP t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yiu,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yiu,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfT Yiu eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YceM input ctxt s0 k(dec_clock s)hdr arr D M(Yae _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct(YceM input ctxt s0 k(dec_clock s)hdr arr D M(Yae _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))as(key&K&Safe).
destruct(YceM input ctxt s0 k(dec_clock s)hdr slot D M(Yae _ _ _ D)Row(proj1(proj2 Tree))SlotOrder)as(key' &K' &Safe');rewrite K in K';injection K' as<-.
pose proof(Ycy1 input ctxt s0 k hdr lower(dec_clock s)u mark arr n(w2n ix)key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph&Tab&Hm);pose proof(YcWt input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybi(strlit "slice_arr")Yiu eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybi(strlit "n")Yiu eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv Typed0 Arr Count V Initial Loop).
Qed.
End QaYs.
Module QaYt.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qcl QaT QcP QaM Qjb Qao QqT QHP Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy Qw0 QZ QaS QFB QdD QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl.
Import Q4g QaN ProtectedGlobal Qa2 QaZ Qa8h QaG.
Definition publish_root_digest:=match YcVV with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque guestAst Yh evaluate.
Import QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qam Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON.
Import QaTT QaSk QaST Qau QaOQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Opaque guestAst Yh evaluate.
Definition allocate_root_digest:=match YcVV with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import QaYq QaTU QaOM Qyk.
Theorem YcyA {F}(s t:state 64 F)hdr node dst len ret:code s=Yh ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(YhL _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbK u v _(Var Local(strlit "h"))_ dst(Ybe u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yl7 v t _ _ _ Dv Done)as[-> ->].
intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(Ybmp s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
Theorem YcyB {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yh ->Yb5 s Yc9 Yc8 YG ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdU(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en Yc9 Yc8 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc9));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc8));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(YcyA en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yz);lia)Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite(K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.
Theorem YcyC {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start YcVV s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "node")node ->YcA s hdr ->evaluate(YcVV,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_rlp")=Some([(strlit "node",One)],(Yi guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycy5 root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(Ycfc root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(YcyB after last hdr node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
End QaYt.
Module QaYu.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QRR QPG Qyk QaOR QaOS Qda QlM Qay QaOO Qam QaKt QBz.
Import QH2 QaTU QaOI QaOK QaSk QpC QaON QaYt QaYq QaTV.
Theorem YcyD {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start(Yi guestFn_node_hash)s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "node")node ->YcA s hdr ->evaluate(Yi guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzj s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVV en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycy3 en last hdr);apply(YcyC root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Definition YcyE {F}(s t:state 64 F)(hdr dst:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->
(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem YcyF {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start nonempty_root_hash s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YcyE s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_hash")=Some([(strlit "node",One)],(Yi guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycy3 en z hdr).
{ exact(YcyD root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaD copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Yl7 u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
pose proof(QeA.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YcyG {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->Ycfb origin start ->reached origin start(Yi guestFn_mpt_root)s ->YFn s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YcyE s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit T E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFR s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(YnW _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YcyF origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.
Theorem YcyH {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->Ycfb origin start ->reached origin start index_root_tail s ->YFn s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YcyE s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YbE _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yi guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkH _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcyG origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVL(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Yl7 released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QaYu.
Module QaYv.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOQ QaOR QaOT QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA.
Import QaTW QaTV QaTU Qcw QaOP Qai QfZ QaYo QaYs QaYu QaYq QaTX QgL QgD QaTg QaUc Qhf QaUb.
Theorem YcyI input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y99 s initial arr n ->(0<n ->YxL start hdr arr) ->YxL start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n initial ->YJP s slot first second ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->Ya s(strlit "out")dst ->
(w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YJP t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHd start u M B(Yn _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcA u hdr).
{ apply(Yqk s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Yu4 index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yu4,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfT Yu4 eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcWD head hdr mark).
{ split;[exact(YcJk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yi guestFn_build_mpt_indexed)s Yu4 head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YccC input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi&Arr0&N0&Bound&Size&V0).
unfold Yo in Hi;rewrite Hp in Hi;injection Hi as<-.
assert(Call:Y99 s mark arr n)by(unfold Y99;auto 8).
destruct(Ycg3 s head mark arr n Call Keys Old)as(Ah&Nh&Vh).
assert(Phead:YJP head slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia. }
pose proof(Ycy9 input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv(YcgA head mark Owned)Ah Nh Vh Bound Size Order Low Phead ltac:(lia)SlotOrder Loop Clk)as Ppost.
pose proof(Yci9 input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:YcA post mark)by(apply(Yqk post post hdr mark Tpost Low);auto).
assert(EndFrame:YcyE post final mark dst).
{ apply(YcyH index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Ycfl start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (Ycfk post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybi(strlit "out")Yu4 eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybi(strlit "mark")Yu4 eq_refl head post None Loop Logic.I);exact Mark. }
change(YJP final slot first second);destruct Ppost as(P1&P2);split;rewrite EndFrame;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem YcyJ input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y99 s initial arr n ->(0<n ->YxL start hdr arr) ->YxL start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJP s slot first second ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YJP t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark&Hp&Low&Cap).
destruct Call as(Initial&Rest);unfold Yo in Initial,Hp;rewrite Hp in Initial;injection Initial as<-.
eapply(YcyI input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End QaYv.
Module QaYw.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC QaV QgD QaTe QaTX QgL QeV QaYv QaYo QaUc.
Theorem YcyK input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaJ(w2n hdr)(globals pre) ->YcA pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yz ->Ya pre(strlit "wr")wd ->Yo pre mark ->eval pre(Ykh(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykh(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->YxL start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoF pre arr mark n ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YxL start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJP pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre YwQ b/\
evaluate(YwQ,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaJ(w2n hdr)(globals b) /\locals b=locals pre/\YcA b hdr/\YJP b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)YwQ pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre YwQ b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(YhL _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(YccE pre b YcUh(w2n hdr)C Floor Call)|]]]].
split;[exact(YhL _ _ _ _ Call)|].
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykh(strlit "pl")32;Ykh(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y99 entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Ycfn input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(Yci9 input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YcyJ input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QaYw.
Module QaYx.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI QaOJ QgG QaNn QaL QaOK QaOL Qmt Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC Qad Qaw QcX QaRw QaRx QaRy Qg3 QaSa QaSX QaV QgD QaTX QgL QaTd QaYo QaYv.
Theorem YcyL input ctxt s0 k s t hdr wd(n:N)ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YwQ s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->YcA s hdr ->eval s(Ykh(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YxL start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJP s slot first second ->evaluate(YwQ,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached YwQ s YJ7 u/\evaluate(YJ7,u)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals u) /\YJP u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ycg4 s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)as(base&top&b&last&Hit&Phase&Arr&Nn&Wb&Hp&Before&Range&Limit&Prefix&Old&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")args)YJ7 b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached YwQ s YJ7 u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Ywm _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaJ(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(YccE b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y99 entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(Ycg2 b base top n Prefix);[destruct Tab as(bs&tab&_&_&L&Lo&Hi&_);lia|exact Limit]. }
assert(Pb:YJP b slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
eapply(YcyJ input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields(fun _=>or_introl Before)SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaYx.
Module QaYy.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI QaOJ QgG QaNn QaL QaOK QaOL Qmt Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC Qad Qaw QcX QaRw QaRx QaRy Qg3 QaSa QaSX QaV QgD QaTX QgL QaTd.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->Y99 entry mark arr n ->(0<n ->YxL start hdr arr) ->Ycfm entry hdr lower.
Import QaUe QaSa Qhf QaYx QaYo QgD.
Theorem YcyM input ctxt s0 k s t hdr wd ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YwQ s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->YcA s hdr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YxL start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJP s slot first second ->evaluate(YwQ,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached YwQ s YJ7 u/\evaluate(YJ7,u)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals u) /\YJP u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YceG s t hdr wd ret Ms Floor W E)as(base&top&count&b&last&Hit&Phase&Read&Arr&Nn&Wb&Hp&Range&Limit&_).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")args)YJ7 b last ret eq_refl Phase)as(u&Call&Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "slice_arr")base/\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(YciE entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(YcyL input ctxt s0 k s t hdr wd(w2n count)ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QaYy.
Module QaYz.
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
Import Qav Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan QaYw QaYo QaN QY QU QaYk QaYx QaYy.
Theorem YcyN input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Yo en hdr ->w2n hdr<=w2n Yz ->YcA en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoF en arr hdr n ->YJP en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YxL start hdr slot ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists pre b last,reached Yf6 en indexed_transactions pre/\reached indexed_transactions pre YJ7 b/\evaluate(YJ7,b)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals b) /\YJP b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V(Row0&Num0)SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcUE start en M(Yae _ _ _ D)Site)as Layout.
destruct(Ycdc en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcUB en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(Ycdd p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(Yn _ _ _ _ _ _ At Next)as To;pose proof(Yn _ _ _ _ _ _ Site To)as Here.
destruct(YccM en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(Ycdb en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&B).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YceL en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ycg7 pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:YoF pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YpY in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg0 hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaO _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:YJP pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
destruct(YcyK input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(Yn _ _ _ _ _ _ Here Path)as Hb.
destruct(YcyM input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt Yz);lia)Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))as(u&last' &More&Finish&Fl&Pu).
exists pre,u,last';split;[exact To|split;[exact(Yn _ _ _ _ _ _ Path More)|auto]].
Qed.
End QaYz.
Module QaZ0.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge Qhj Qhl Qg0 Qgs Qai QRm Qha QaSb QaSX QaSe QaX8 QaX9 QaXA QaXC QaXD QfY Qe8 QaV QPG QaN QgD QeV QaYo QaYp QaYr QaYk QhQ QaYz.
Theorem YcyO input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Yo en hdr ->w2n hdr<=w2n Yz ->YcA en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoF en arr hdr n ->YJP en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YxL start hdr slot ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->YJP fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YcyN input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)as(pre&b&lastb&To&Hit&Phase&Fb&After).
pose proof(Yn _ _ _ _ _ _ To Hit)as PB.
pose proof(Yn _ _ _ _ _ _ Site PB)as Bs.
destruct(Ycy2 b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)as(base&hp&m&u&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&_&Keep).
pose proof(Yn _ _ _ _ _ _ Bs HitU)as Us.
pose proof(Yn _ _ _ _ _ _ Hit HitU)as PU.
pose proof(YcqI pre u(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(YcqQ true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(YcqQ false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
pose proof(Ycy8 u lastu base hp m rh bh hdr ret(path_mapped _ _ _ _ M Us)
(YcqE start u M(Yae _ _ _ D)Us)(YcqF start u M(Yae _ _ _ D)Us)Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yz);lia)BL ltac:(pose proof(w2n_lt Yz);lia)Prefix ltac:(lia)U)as Out.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YUs YcqG YccL Closed Yf6 Spine en u after_request_encoding(proj1 Me) (Yn _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(YrC _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yy in Data;injection Data as Mem G.
destruct After as(P&N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End QaZ0.
Module QaZ1.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaX4 QaV6 QaX6 Qa7 QaX5 QhQ QdD QaYk QaYm QcD Qaz QfA QaX Qd9 Qbp Qcf Qfj.
Definition YcyP:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition YcyQ(p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:unique_route YcyP YcyQ Yeo YxO/\
spine_check YcyP YcyQ YcyQ Yeo=true/\
Qah.YlJ no_reads(before_mark YcyQ Yeo)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcyR input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yo h hp/\
w2n(YE bs)+64<=w2n hp/\Ysf h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct header_scan_checked as(U&Check&Read).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YcnC input ctxt s0 k st D Origin)as(bs&hp&G&H&Bound&Layout).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Yf7 _(@Yhb _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact Bound|]]].
apply(YcnB st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaZ1.
Module QaZ2.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhQ QaYn QaZ0 QaYk QaYo QaZ1 QfA Qaz.
Theorem YcyS input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists h hdr ret fin si pl bs,YhA start si/\reached QG.entry_call start YxO h/\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in
reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\
YaJ(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\YcA out hdr/\memory out si=Word pl/\Ycxp(memory out)pl/\w2n(YE bs)+64<=w2n hdr/\Ysf out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ycxx input ctxt s0 k sys D Root)as(h&hp&si&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(YcyR input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yo in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yi guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 header_excludes_system)Yf6(set_locals ls(dec_clock h)) (Yi guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Yf6,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start Yf6 entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YxL start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(YcyO input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(YcqT entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yar _ _(proj1 block_pointer_after_init)(Yf6,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs|].
split;[exact(YcqS input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(Ycxs(memory h)(memory fin)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(YcnB h _ bs Layout).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros a Lo Top;apply Keep;lia.
Qed.
End QaZ2.
Module QaZ3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QaZ2 QhQ QaYk.
Definition YcyT {F}(s:state 64 F)(si pl:word 64) :=memory s si=Word pl/\Ycxp(memory s)pl.
Lemma YcyU {F}(s t:state 64 F)si pl(hi:word 64):YcyT s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->YcyT t si pl.
Proof.
intros(Obj&Slice)Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(Ycxs(memory s)(memory t)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hi);lia.
Qed.
Import QfA Qaz.
Theorem YcyV input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists s hdr si pl bs,reached QG.entry_call start Yna s/\reached Yna s(Yi guestFn_process_unchecked_system_transaction)sys/\
Y8 s/\YaJ(w2n hdr)(globals s) /\YcA s hdr/\Ya s(strlit "si")si/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YhA start si/\
w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcyT s si pl/\w2n(YE bs)+64<=w2n hdr/\Ysf s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcyS input ctxt s0 k sys lower D Sys Cut Prior Saved)as(h&hdr&ret&fin&si&pl&bs&Digit&Bind&At&End&Si&Front&Gap&PlHi&BsHi&Floor&Bs&Tab&Obj&Slice&KeyEnd&Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yp5)out(Yi guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycq7 panLang.Skip Yp5 out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcsZ start out sys hdr lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(Ycsc start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yal _ _(proj1 block_pointer_after_init)Yna last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(YcyU out last si pl hdr(conj Obj Slice)Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(YcnB out last bs Group).
+rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QaZ3.
Module QaZ4.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD QGO Qan Qcd QfE QCh Qld Qqp QaKo QaTp QaH9 QaVB QjC QdK QaVg Qa7 Qg7 QfB.
Example validation_before_workspace_exclusion:List.forallb(YaG(YkG "validate_header")Ydm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcyW {F} a b(s u:state 64 F)p:code s=Yh ->YkG "validate_header" (Seq a b)=false ->excludes_site(YkG "validate_header")Ydm a=true ->YkG "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem YcyX {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->YkG "validate_header" p=true ->reached QG.entry_call start p u ->exists ws,Yo(YcC start)ws/\FLOOKUP(globals u)Yhy=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcyW Yf3 _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcyW Ymr _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcyW YmX _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcyW mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcyW YCX _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(YQ _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybea after_workspace)e p u)in T5.
destruct(YcyW Ybea _ e u p(proj1 Me)eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(YY4,a)=(None,e))by(unfold YY4;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(Ybee _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhy=Some(ValWord(n2w 0))).
{ rewrite(Ybef YY4 _ _(proj1 Ma)eq_refl Before),(Ybef Yf3 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybec e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QaZ4.
Module QaZ5.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK Qay QjC QaZ3 QaZ4 QaXy QhQ QfA Qaz.
Theorem YcyY input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out hdr si pl bs,reached QG.entry_call start Yow out/\reached Yow out(Yi guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals out) /\YcA out hdr/\Ya out(strlit "si")si/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcyT out si pl/\w2n(YE bs)+64<=w2n hdr/\Ysf out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcyV input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T&Si&B&Digit&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcyX start s Yna M(Yae _ _ _ D) (YGW _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsp start s M(Yae _ _ _ D)Visit)as Sc.
change(reached(Seq YJ2 Yow)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YJ2 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJ2,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yh(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxn,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxn en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Normal)]]. }
assert(Writes:Ycsk en ws)by(exact(Ycum start en ws M At W)).
destruct(Ycsl en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(Ycsm en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yar _ _(proj1 block_pointer_after_init)(Yxn,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
*apply(YcyU s(set_locals(locals s)mid)si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
*apply(YcnB s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End QaZ5.
Module QaZ6.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qau Qag Qdk QnP Qf4 QcX QaZ3 QaZ5 Qfj QfA Qaz.
Theorem YcyZ input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hdr si pl bs,reached QG.entry_call start Yzb t/\reached Yzb t(Yi guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals t) /\YcA t hdr/\Ya t(strlit "si")si/\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcyT t si pl/\w2n(YE bs)+64<=w2n hdr/\Ysf t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(YcyY input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Site&Next& (floor&Ptr&Low&High) &Table&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuq start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycuo _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdJ _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2J)Yow s Yzb t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2J(YkG "execute_block")Yaul Yzb)by(exact(proj2(proj2 U))).
rewrite(Ymc _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yar _ _(proj1 block_pointer_after_init) (before_mark(YkG "execute_block")Yow,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr5 s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpQ _(YsP _)_(YbJE _) (before_mark(YkG "execute_block")Yow)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqk s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold Ya;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+apply(YcyU s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+apply(YcnB s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End QaZ6.
Module QeR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QY.
Open Scope N_scope.
Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=Ya s(strlit "pl")pl/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl/\w2n pl+64<=w2n bs/\
sourceBase<=w2n rows/\w2n rows+44*w2n n<=w2n bs/\Yj s pl 48=panSem.Word rows/\Yj s pl 56=panSem.Word n.
End QeR.
Module QaZ7.
Import QaV Qac Qbc Qc5 Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaZ6 QaZ3 QcX QdS QaC QaY QaYk QeR QbT QaX5 Qg4 QaN QY.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:Ya entry(strlit "si")si ->YcyT entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached YiU entry(Yi guestFn_process_unchecked_system_transaction)sys ->exists s rows n,reached YiU entry Yas s/\reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys/\
Yl s=Yl entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YKZ _ _ _ _ Read)as(x&X&W);unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaS]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import QfA Qaz.
Theorem Ycya input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists s hdr pl rows n bs,reached QG.entry_call start Yas s/\reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals s) /\YcA s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Ysf s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcyZ input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yoc Yauo)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start YiU entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[exact(Yn _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(Ysf(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaJ(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+change(YcA(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaU _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaZ7.
Module QhP.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z QbT Qg7 Qhp QeR QaXz QaP Qgz Qbc QaL Qdd.
Lemma Ycyb {F}(s t:state 64 F)pl rows n bs:withdrawal_inputs s pl rows n bs ->FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n bs ->memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros(P&B&Lo&Hi&R&N&X&Y)L G W;split;[unfold Ya;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold Yj in*;rewrite !W by(rewrite Yq;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition Ycyc {F}(s t:state 64 F)(hdr:word 64):=FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma Ycyd {F}(s u t:state 64 F)hdr:Ycyc s u hdr ->Ycyc u t hdr ->Ycyc s t hdr.
Proof. intros(P&B&M)(Q&C&N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition Ycye(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YKJ s hdr bo ->reached p s sysbody sys ->exists t,reached p s Yww t/\reached Yww t sysbody sys/\YKJ t hdr bo/\Ycyc s t hdr.
Lemma Ycyf:Ycye Yww.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma Ycyg off value q:off<88 ->Ycye q ->Ycye(Seq(Store(Yfs(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system) (Store(Yfs(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(Ycuy _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(YQ _ _ _ _ E M)as Map;set(after:=st)in*end.
assert(Wt:Ycyc s after hdr).
{ destruct Layout as(Bo&Low& (hp&H&End&Cap) &Tab);destruct(Ybl _ _ _ _ Run)as(L&G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(Yr6 s after(Yfs(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdC _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Ycyd _ _ _ _ Wt Last)))].
Qed.
Lemma Ycyh k key sh args q:YVp(YOw k)=true ->key<>strlit "pl" ->Ycye q ->Ycye(DecCall key sh(YOw k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(Yfi _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Ycux k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YQ _ _ _ _ E M)as Map;pose proof(Ycuw k _ _ _ _ _ _ _(proj1 M)C E)as G;destruct(Ycuu k _ _ _ _ _ _ _(w2n bo+88)(Ycuv(w2n bo+88)(memory s))M C(proj1(proj2(proj2 Layout)))ltac:(auto)ltac:(intros a A;reflexivity)E)as(_&Mem)end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in*end.
assert(Wt:Ycyc s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Ycyd _ _ _ _ Wt Last)))].
Qed.
Theorem Ycyi:Ycye Ysj.
Proof. repeat first[apply Ycyf|apply Ycyg;[vm_compute;reflexivity|]|apply(Ycyh BlockAllocate);[reflexivity|discriminate|]|apply(Ycyh BlockList);[reflexivity|discriminate|]]. Qed.
End QhP.
Module QaZ8.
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
Import Qav QY QU Qaw Qak Qdl Qan Qc9 QcE QbT QaXH QQJ QaRT Qau Qcd QeR QZ Qac QcX QhP.
Lemma Ycyj {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n hdr<=w2n hp ->evaluate(YtE,s)=(None,a) ->evaluate(Yp7,a)=(None,t) ->Ycyc s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YQ _ _ _ _ Alloc M)as Ma.
destruct(Ysx s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(YcbD s a(strlit "bo")88(proj1 M)Alloc)as Mem.
assert(La:locals a=locals s)by exact(Yauj _ _ _ _ _ Alloc).
destruct(YbE _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y48 a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body)as(Globals&Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma Ycyk {F}(s a t:state 64 F)pl rows n bs hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n bs<=w2n hp ->withdrawal_inputs s pl rows n bs ->evaluate(YtE,s)=(None,a) ->evaluate(Yp7,a)=(None,t) ->withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(Ycyj s a t bs hp fp sp M P O Low Alloc Clear)as(Pl&Bs&Keep).
exact(Ycyb s t pl rows n bs W Pl Bs Keep).
Qed.
End QaZ8.
Module QhZ.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY0 QaY1 QbT Qht QMC Qcw Qai QyB Qkp Qpw QjL QaZ7 QaZ8 QeR QQJ Qdr Qa5n QCG QZ Qad QaXH QaH.
Import alignment.
Import QhR.
Import QfA Qaz.
Theorem Ycyl input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hdr bo hp fp sp pl rows n bs,reached QG.entry_call start Ysj t/\reached Ysj t(Yi guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaK t hp fp sp/\Ybz hp fp sp/\YcA t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yan t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr/\Ysf t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycya input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&pl&rows&n&bs&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtE,_)=(None,_),B:evaluate(Yp7,_)=(None,_) |- _=>destruct(Ycv5 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(Ycyk _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ycyj _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtE,s)=(None,?allocated),Clear:evaluate(Yp7,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(YcvF allocated t bo(proj1(YQ _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7A;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:Ysf t bs).
{ apply(YcnB s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End QhZ.
Module Qfx.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC QaX Q7Z QfS Qbd Qgz Qhp QeS Qht QbW QgY Qau QaXX Qgi Qcw Qai QyB Qkp Qpw QjL Qb2 QhP QeR.
Import alignment.
Definition YTN {F}(s:state 64 F)(floor:N):=exists lo buf stop,floor<=w2n lo/\Yo s stop/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yz/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf YvS.
Lemma Ycym {F}(s t:state 64 F)floor:mapped s ->Y8 s ->YaJ floor(globals s) ->evaluate(YPo,s)=(None,t) ->YTN t floor/\exists lo,floor<=w2n lo/\Ycyc s t lo.
Proof.
intros M(hp&fp&sp&P&O) (old&Ptr&End&Hi)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "bal_init")=Some([],(Yi guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YcvC en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&BufAl&Space&Buf&Tables&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yar _ YSd _(Yi guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End Qfx.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import QDW QaZ QaDM QdI Qi6 Qay QcV QnO QeA.
Definition Ycyn source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem Ycyo {F}(s t:state 64 F)blob len source length:mapped s ->Ya s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->evaluate((Ycyn source length),s)=(None,t) ->w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdH s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YAP(Ycyn source length)eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(YhL _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbiY _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbhL en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(QeA.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (source)length(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaZ9.
Module QaZA.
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
Import QMh QaO0 QaO3 Qad Qae QaC Qa0 Qay QaZ9 QaS4 QaB QZ QJ Qru QaYG Q4Z QNh QU.
Local Abbreviation append_body:=(Yi guestFn_requests_append).
Definition Ycyp:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition Ycyq:=match append_body with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition Ycyr:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(Ycyn(loc "data")(loc "n"))Ycyq).
Lemma Ycys {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem Ycyt {F}(s t:state 64 F)hp len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")len ->evaluate(append_body,s)=(Some(panSem.Return ret),t) ->exists(pub fin:state 64 F)(next:word 64),evaluate(Ycyq,pub)=(Some(panSem.Return ret),fin) /\
memory t=memory fin/\globals t=globals fin/\globals pub=globals s|+(strlit "heap_ptr",ValWord next) /\
memaddrs pub=memaddrs s/\be pub=be s/\
Ya pub(strlit "blob")hp/\Ya pub(strlit "n")len/\
w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yz/\
forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s Ycyp=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(Ybe s _ _(n2w 8)Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[Ycyp]Ycyr,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z size val(proj1 M)eq_refl Call)as(p&Ptr&Bound&Limit& -> &Mem&Gb)end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call M)).
assert(Lb:locals b=locals s|+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp size)))in Gb.
destruct(Ydv(StoreByte(loc "blob")(loc "type_byte"))_ _ _ _(fun a b w=>Ycys a b _ _ w)Payload)as(u&Tag&More).
destruct(YaD(Ycyn(loc "data")(loc "n"))_ _ _ _ eq_refl More)as(pub&Copy&End).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YEV(loc "blob")(loc "type_byte")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&TagFrame).
assert(Bu:Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(Ycyo u pub hp len(loc "data")(loc "n")(YQ _ _ _ _ Tag Mb)Bu Nu Hi Copy)as(Small&Lp&Gp&CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(Yab hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(YQ _ _ _ _ Copy(YQ _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold Ya;rewrite Lp;exact Bu|split;[unfold Ya;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaZA.
Module QaZB.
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
Import QaO2 QaO0 QaL QaG Qa0 QaY Qbc QaZA QaH QaQ Qc6 Qak Qab Qac QaC QZ Qay QY.
Lemma Ycyu {F}(s:state 64 F)bo off w:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo off w ->eval s(Ya9(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D&W);unfold Ya9;cbn[eval];rewrite(YdC _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(Yj s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition Ycyv(extra:bool):exp 64:=Op asm.Add([Ya9(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then[Const(n2w 8)]else[]).
Lemma Ycyw {F}(s:state 64 F)bo base idx extra:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 56 base ->Ya s(strlit "k")idx ->let slot:=(base+idx*n2w 16)%w in
eval s(Ycyv extra)=Some(ValWord(if extra then(slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(Ycyu _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc Ycyv List.app eval extra.OPT_MMAP];rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Ycyx {F}(s t:state 64 F)bo base idx blob bytes rv:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 56 base ->Yan s bo 64 idx ->Ya s(strlit "blob")blob ->Ya s(strlit "n")bytes ->let slot:=(base+idx*n2w 16)%w in(bo+n2w 56)%w<>slot ->evaluate(Ycyq,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Writes& ->).
change(eval s(Ya9(strlit "bo")64)=Some v)in Read;rewrite(Ycyu _ _ _ _ B Count)in Read;injection Read as<-.
set(b:=set_var(strlit "k")(ValWord idx)s)in*.
assert(Id:Ya b(strlit "k")idx)by apply YaS.
destruct(YcO _ _ _ _ _ _ Writes)as(u&S0&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(z&S8&More).
destruct(YcO _ _ _ _ _ _ More)as(last&SN&End).
destruct(Ybl _ _ _ _ S0)as(Lu&Gu);destruct(Ybl _ _ _ _ S8)as(Lz&Gz);destruct(Ybl _ _ _ _ SN)as(Lw&Gw).
assert(BlobB:Ya b(strlit "blob")blob)by(apply Yat;[discriminate|exact Blob]).
destruct(YbK _ _ _(loc "blob")_ _(Ycyw b bo base idx false B Array Id)BlobB S0)as(_&W0&F0).
assert(Au:Yan u bo 56 base).
{ destruct Array as(D&W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold Yj;rewrite F0 by exact Apart;exact W]. }
assert(Nu:Ya u(strlit "n")bytes)by(unfold Ya;rewrite Lu;apply Yat;[discriminate|exact Nn]).
destruct(YbK _ _ _ _ _ _(Ycyw u bo base idx true ltac:(rewrite Gu;exact B)Au ltac:(unfold Ya;rewrite Lu;exact Id)) (Ybe u _ _(n2w 1)Nu)S8)as(_&W8&F8).
destruct(YbK _ _ _ _ _ _(YdC z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (Ybe z _ _(n2w 1)ltac:(unfold Ya;rewrite Lz,Lu;exact Id))SN)as(_&Wn&Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End QaZB.
