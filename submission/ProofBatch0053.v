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
Module Qi1.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qhf QaD QaXk QaY2.
Theorem YctF input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out hdr,reached QG.entry_call start YoD out/\reached YoD out(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals out) /\YcB out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcrI input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&out&hdr&ws&Root&W&Visit&Next&Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(YctE start en ws M Root W))]].
Qed.
End Qi1.
Module QiM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeV QaX Qar Qiq Qh9 Qci Qai QBy Qtb.
Theorem YctG:Ycqa Ycpc YoD Yzw.
Proof. unfold Ycpc;repeat first[apply Ycqd|apply Ycqb;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition YctH(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f[panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem YctI {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoD s ->lower<=clock s ->YZ s.
Proof. intros M B Prior Saved At Cut;eapply(Yli YctH start s YoD lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End QiM.
Module Qi4.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbx Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh QcH Qac Qhf QaJ QaD Qi1 QiM Qh9 Qia Qbo Qcx QeE Qbx Qgr Qag Qda.
Theorem YctJ input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists t hdr,reached QG.entry_call start Yzw t/\reached Yzw t(Yh guestFn_process_unchecked_system_transaction)sys/\YaK(w2n hdr)(globals t) /\YcB t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctF input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Site&Next& (floor&Ptr&Low&High) &Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctI start s lower M(Yac _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YctG _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdH _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&_);destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Ypr _(YsV _)_(YbJj _) (before_mark(YkY "execute_block")YoD)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
apply(Yqh s t hdr hdr Table(N.le_refl _)).
- rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 Qgr.block_pointer_after_init) (before_mark(YkY "execute_block")YoD,s)(proj1 Ms)eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite<-(f_equal fst Mg:memory last=memory t);apply(YcpW s last hp fp sp Ms P O Run);lia.
Qed.
End Qi4.
Module QaY3.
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
Import QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qbr.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbr.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL Qgb.
Import Qh5 QaEf QmM QaP QaDY QaDa QaS Qda QnT.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition YPn k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition YctK:=YqW Ybd8(strlit "lst_new").
Lemma YctL {F} low:@YsZ(YaK low)F YctK.
Proof. exact(@YDq _(YsV low)F Ybd8(strlit "lst_new") (Ybd9 low)). Qed.
Lemma YctM {F}k(s t:state 64 F)args pc ls sh ret low frame:mapped s ->QJ.entry_call s(YPn k)args pc ls sh ->YaK low(globals s) -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaK low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs&Args&L&Tick);rewrite(proj1 M)in L.
split.
- apply(YctL low(YPn k)ltac:(destruct k;vm_compute;reflexivity)vs pc ls sh L(dec_clock s)t ret M Floor Run).
- destruct Floor as(hp&Heap&Lo&Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+rewrite(YbnX _ _ _ _(dec_clock s)t ret L(proj1 M)Run);exact Held.
+destruct(YbjY ListHeader s args pc ls sh(proj1 M)Call)as(-> &cap&Cap).
exact(YbjA(set_locals ls(dec_clock s))t hp cap ret frame(proj1 M)Heap Hi Cap Run Below Held).
+destruct(YbjY HashTableHeader s args pc ls sh(proj1 M)Call)as(-> &key&cap&Key&Cap).
exact(YbjO(set_locals ls(dec_clock s))t hp key cap ret frame(proj1 M)Heap Hi Key Cap Run Below Held).
Qed.
End QaY3.
Module QhF.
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
Import Qam QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Q75 QWJ Qa6 QaN Qgn QfR QtJ QbL Qdz Qgb.
Import Qh5.
Import QaY3 QcH QaP QaS ProtectedGlobal Qa2.
Definition YctN(low:N) (m:Yxn):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low;holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition YJL {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaK(w2n bo+88)(globals s) /\YcB s hdr.
Lemma YctO {F}k(s t:state 64 F)args pc ls sh ret:code s=Yi ->QJ.entry_call s(YPn k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C(vs&_&L&_)Run key K;rewrite C in L.
refine(YbK key 4(YPn k)_ vs pc ls sh L(set_locals ls(dec_clock s))t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma YctP {F} k(s t:state 64 F)args pc ls sh ret hdr bo:mapped s ->YJL s hdr bo ->QJ.entry_call s(YPn k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YJL t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Call Run.
destruct(YctM k s t args pc ls sh ret(w2n bo+88) (YctN(w2n bo+88)(memory s))M Call Floor ltac:(auto)ltac:(intros a A;reflexivity)Run)as(Ft&Mem).
pose proof(YctO k s t args pc ls sh ret(proj1 M)Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(Yqh s t hdr hdr Tab(N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma YctQ {F}(s t:state 64 F)hdr bo off value:mapped s ->YJL s hdr bo ->off<88 ->evaluate(Store(YfH(strlit "bo")off)value,s)=(None,t) ->YJL t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Off Run;destruct Floor as(hp&H&End&Cap).
pose proof(proj2(Ybm _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold YaK;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(Yqh s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(Ys6 s t(YfH(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdJ _ _ _ _ Bo));[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End QhF.
Module QiI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qam Qbp.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeV QaX QaY3 QhF Qcb Qiq.
Definition Yv1:=YavF "bal_init" YsO.
Definition YctR(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YJL s hdr bo ->reached p s sysbody sys ->exists t,reached p s Yv1 t/\reached Yv1 t sysbody sys/\YJL t hdr bo.
Lemma YctS:YctR Yv1.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma YctT off value q:off<88 ->YctR q ->YctR(Seq(Store(YfH(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system) (Store(YfH(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo(YI _ _ _ _ E M)(YctQ _ _ _ _ _ _ M Layout Small E)Tail)as(t&At&Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma YctU k key sh args q:YXe(YPn k)=true ->YctR q ->YctR(DecCall key sh(YPn k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(YctP k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YI _ _ _ _ E M)as Map;lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t&At&Rest)end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem YctV:YctR YsO.
Proof. repeat first[apply YctS|apply YctT;[vm_compute;reflexivity|]|apply(YctU BlockAllocate);[reflexivity|]|apply(YctU BlockList);[reflexivity|]]. Qed.
End QiI.
Module QaY4.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak Qgy QbH QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qbp Qak Qhf QaD Qi4 QbY QeV.
Theorem YctW input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists en hdr,reached QG.entry_call start Yi8 en/\reached Yi8 en(Yh guestFn_process_unchecked_system_transaction)sys/\YaK(w2n hdr)(globals en) /\YcB en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YctJ input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next&T).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq Yo6 YavJ)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(YaU _ _(proj1 header_excludes_system)YavJ _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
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
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qcb QaXK QTL QaRW Qar Qcr.
Theorem YctX {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->YcB s hdr ->evaluate(YtK,s)=(None,a) ->evaluate(Yqv,a)=(None,t) ->let next:=Yab hp(n2w 88)in FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next/\YaI t next fp sp/\YbA next fp sp/\YcB t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YI _ _ _ _ Alloc M)as Ma.
destruct(Ytr s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(Ycba s a(strlit "bo")88(proj1 M)Alloc)as Mem.
destruct(YbM _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y7s a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body)as(Globals&Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold YaI;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(Yqh s(set_locals(locals a)mid)hdr hdr T(N.le_refl _)).
+change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+rewrite(proj2(YI _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QaY5.
Module Qjk.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcH Qbp Qac Qhf QaJ Qar QbY QeV QaY4 QaY5 Qcb Qci Qai QBy Qtb.
Theorem YctY input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start YsO t/\reached YsO t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaI t hp fp sp/\YbA hp fp sp/\YcB t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctW input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqv YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqv _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqv,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End Qjk.
Module QaY6.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qqz QsK Qzl Qyr QmQ Qce.
Import QxW Qdi QaT QeK Qc8.
Record field_allocation:= { field_spec:record_table;field_start:word 64;field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F)base(lo hi:word 64)plan:Prop:=match plan with|[]=>w2n lo<=w2n hi|f::more=>w2n lo<=w2n(field_start f) /\YBP s base(field_start f)(field_limit f)(field_spec f) /\ w2n(field_limit f)<=w2n hi/\allocated_fields s base(field_limit f)hi more end.
End QaY6.
Module QaY7.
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
Import QaD Qbl QT Qax QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YctZ:prog 64:=Seq(Ybo9 "bal_key_buf"(panLang.Const(n2w 64))) (Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma Ycta {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YctZ,s)=(Some(panSem.Return ret),t) ->let stop:=Yab hp(n2w 64)in Yn t stop/\w2n hp+64<=w2n stop<=w2n Yy/\ aligned 3 stop/\memory t=memory s/\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold YctZ in Run;destruct(YaE(Ybo9 "bal_key_buf" _)_ s t ret eq_refl Run)as(u&A&Tail).
destruct(YaE(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))_ u t ret eq_refl Tail)as(z&Assign&End).
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as<-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Ybo9 in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock s=?0)eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]fin]eqn:Body;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdX en fin(n2w 64)v C eq_refl Body)as(h&Hp&Room&Bound& -> &Mem&Gl).
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(HP:Yn fin(Yab hp(n2w 64)))by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim)Bound)|split;[unfold Yab;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaY7.
Module QaY8.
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
Import QN QT QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC QZG QZg Q5q.
Import Qc8.
Import QaY6 QaT QeK Qa0 Qce QmQ.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Definition Yctb name size half:prog 64:=Call(Some(Some(Global,name),None))(strlit "htab_new")(YHS size half).
Lemma Yctc {F}(s t:state 64 F)name hp size stride half:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->name<>strlit "heap_ptr" ->Ybno size stride half=true ->evaluate(Yctb name size half,s)=(None,t) ->FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,YyF t hp stop size stride) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold Yctb in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YHS extra.OPT_MMAP eval]in Run.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn[length map combine option.OPTION_BIND]in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st)in Run end.
destruct(evaluate(builder_new_body,en))as[[r|]fin]eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-.
destruct(Y4F en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body)as(-> &stop&Ptr&A&Bounds&Tab).
split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+unfold Yn;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+split;[exact A|split;[exact Bounds|]].
eapply Ybn9;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(Ybjo en fin hp _ a M H Lim B Body).
Qed.
End QaY8.
Module Qfw.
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
Import QN QT QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC QZG QZg Q5q.
Import Qc8.
Import QaY6 QaT QeK Qa0 Qce QmQ.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbl QaD QaY7 QaY8 Qag Qfl.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with[]=>YctZ|r::rs=>Seq(Yctb(builder_name r)(builder_size r)32)(builder_steps rs)end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].
Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with[]=>true|r::rs=>negb(bool_decide(builder_name r=strlit "heap_ptr")) &&Ybno(builder_size r)(builder_stride r)32&&forallb(entry_ok(builder_name r)YT6)(functions guestAst) &&keeps_key(builder_name r)YT6(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=match rows with[]=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\ w2n lo+88<=w2n stop/\YAM s stop lo(builder_size r)(builder_stride r)YBh/\ initialized_builder_tables s stop buf rs end.
Theorem Yctd {F} rows(s t:state 64 F)hp ret:check_builder_rows rows=true ->mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(Ycta s t hp ret(proj1 M)H Lim Run)as(P&End&A&Mem&Buf).
exists hp,(Yab hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn[check_builder_rows]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok]Closed]Keeps] &More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr")by(intro Bad;apply(proj2(bool_decide_spec _))in Bad;congruence).
destruct(YaE(Yctb(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run)as(u&E&Tail).
destruct(Yctc s u _ hp _(builder_stride row)32 M H Low Lim Al Ne Ok E)as(G& (hi&Ptr&A&Room&Created) &Old).
destruct(IH u hi More(YI _ _ _ _ E M)Ptr ltac:(lia)ltac:(lia)A Tail)as(buf&stop&Stop&Align&Heap&BufAl&End&Buf&Layout&Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+exists hi;split;[rewrite(Yap _ _ Closed(builder_steps rs,u) (proj1(YI _ _ _ _ E M))Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(Ybn9 u t hi hi hp _ _ _ Created(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail))Frame).
+intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem Ycte {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(Yh guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(Yctd builder_rows s t hp ret builder_rows_checked). Qed.
End Qfw.
Module Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeV QaX Qfl QhF QiI Qfw QiM QbY Qar Qci Qai QBy Qtb.
Definition YaO:=YavF "process_unchecked_system_transaction" Yv1.
Definition YPl:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:Yv1=Seq YPl(Seq panLang.Skip YaO).
Proof. reflexivity. Qed.
Lemma Yctf {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yv1 s ->lower<=clock s ->YZ s.
Proof. intros M B Prior Saved At Cut;eapply(Yli(YkY "bal_init")start s Yv1 lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma Yctg {F}(s t:state 64 F)hdr bo:mapped s ->YZ s ->YJL s hdr bo ->evaluate(YPl,s)=(None,t) ->YJL t hdr bo.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Tab)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ycte en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YT6 _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(Yqh s(set_locals(locals s)mid)hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb8.
Module Qjd.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA QQ Qgy QbH QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QcH Qbp Qac Qhf QaJ QaA Qar QbY QeV QaY4 QaY5 Qcb Qci Qai QBy Qtb QTL QdF Qa5m QGg Qaa Qad QaXK QaL.
Import alignment.
Lemma Ycth {F} (s t:state 64 F)bo:code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(Yqv,s)=(None,t) ->Yl t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
destruct(Y7s s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)as(G&_).
unfold lookup_code in Look;rewrite C,YYE in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YavB 88 st mid bo ret ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl A Room Body)as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.
Theorem Ycti input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start YsO t/\reached YsO t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaI t hp fp sp/\YbA hp fp sp/\YcB t hdr/\Yao t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(YctW input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqv YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqv _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqv,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yl t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtK,s)=(None,?allocated),Clear:evaluate(Yqv,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(Ycth allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yao t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;lia).
apply Y5G;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End Qjd.
Module QaY9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qab QaM QJ QN QeF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QC3.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YnI opt).
Example account_heap_checked:YbWE(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi YbWE.
End QaY9.
Module Q46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QjC QmQ QMA.
Lemma Yctj {F}(s t:state 64 F)base bs tab:YF3 s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->YF3 t base bs tab.
Proof.
intros(Bs&Slot&B&Gap&TEnd&Shape)Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite Same;[exact(proj2 Slot)|rewrite Yo by(pose proof(w2n_lt base);lia);lia|rewrite Yo by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Ready&Count&Twice&Min&Ak&An&Ao&End)].
+left;apply(YPF s t base base tab _ _ _ Empty(N.le_refl _)Dom).
intros off O;unfold Yl;rewrite Same;[reflexivity|rewrite Yo by(pose proof(w2n_lt base);lia);lia|rewrite Yo by(pose proof(w2n_lt base);lia);lia].
+right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(YbmJ s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Ylj;lia)Dom Byte).
intros seg len a Member(Low&High).
pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
destruct Member as[(-> &_)|[(-> &_)|[(-> &_)|(-> &_)]]];lia.
Qed.
End Q46.
Module Q39.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qce QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QMA QmQ.
Lemma Yctk {F}(s:state 64 F)hp next bs tab:YF3 s hp bs tab ->w2n hp<=w2n next ->YF3 s next bs tab.
Proof.
intros(B&Slot&Low&Gap&Fit& [Empty|Live])H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(Ybn9 s s hp next tab 20 24 YBh Empty H eq_refl);auto.
- right;destruct Live as(ks&ns&ord&half&pos&n&Ready&Lim&Count&Min&Ak&An&Ao&Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Q39.
Module QaYA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qax Qad Qae QQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QC3 Qdc QbB QaD QaS Qag QtL QMA Q46 Qgr Qda.
Theorem Yctl {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall hp limit bs tab,Yn z hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YF3 z limit bs tab ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YF3 t limit bs tab.
Proof.
intros Map Run;rewrite YwS in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yro YgN panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yq9 _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Ypr _(YsV(w2n hp))_(YbWF(w2n hp))YgN eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(YF3 u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(Yctj b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(Ycau b u hp M Hp Hi Call);lia].
exact(Yap _ _(proj1 Qgr.block_pointer_after_init) (YgN,b)(proj1 M)eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End QaYA.
Module QaYB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qax Qad Qae QQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QC3 Qdc QbB QaD QaS Qag QtL Qda Qyo.
Theorem Yctm {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall hp,Yn z hp ->w2n hp<=w2n Yy ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z/\be t=be z/\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite YwS in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yro YgN panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yq9 _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Ypr _(YsV(w2n hp))_(YbWF(w2n hp))YgN eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yap _ _(proj1 message_transaction_pointer) (YgN,b)(proj1 M)eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(Ycau b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End QaYB.
Module QEi.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN QeF QaD QpK QjY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QaRK Qfq QhJ Qad QC3 QaS Qae.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YnI opt).
Import QaY9 QaYA QMA.
Local Opaque guestAst Yi YbWE.
Import QaYB.
Lemma Yctn {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yj mark=Yj ex/\ evaluate(Yec 8 "addr",mark)=(None,after) /\reached root start opttail after/\ evaluate(opttail,after)=(Some(panSem.Return val),result) /\ reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\ Ya lookup(strlit "addr")target/\Yj ef=Yj codefin/\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YF3 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YF3 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ytu result owner tab stop ->Ytu lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YLE _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YLE _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaE(Yec 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YLE _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(Ykd _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(YbWF low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(Yctl get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(Yctm get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(Ycaz get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QEi.
Module QaYC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN Qaf QeF QpK QjY QY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS Qfq Qad Qae Qj2 QwG QG QdV QaX QbL Qbk.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QMA.
Import QEi.
Theorem Ycto {F}(start wrapper:state 64 F):code start=Yi ->reached QG.entry_call start YhS wrapper ->exists sys mid ex ef target ev mark after,reached QG.entry_call start system_body sys/\follows_route(seq_second::binding_tail::YHt)system_body sys YhS wrapper/\evaluate(QpK.fresh_tx_call,sys)=(None,mid) /\ Yj ex=Yj mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\ Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yj mark=Yj mid/\evaluate(Yec 8 "addr",mark)=(None,after) /\ reached system_body sys(YnI(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\ exists lookup codefin cv,reached system_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ (exists ready,reached system_body sys Yl5 ready/\follows_route YHt Yl5 ready YhS wrapper/\Yj ready=Yj codefin) /\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YF3 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YF3 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ytu result owner tab stop ->Ytu lookup owner tab stop.
Proof.
intros C Site;destruct(YeW _ _ _ _ _ _ system_prefix_to_out C Site)as(sys&At&Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YHt) (Seq QpK.fresh_tx_call Y6R)sys YhS wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root system_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yl5)mid Yl5 z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YJ _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfD target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached system_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(Yctn _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YCu _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YOz _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Ydi sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYC.
Module QdW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdm Qgy QbH QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV.
Definition YjV:=match YaO with Seq p _=>p|_=>panLang.Skip end.
Definition Yon:=match YaO with Seq _ p=>p|_=>panLang.Skip end.
Definition Yk7:=match YjV with panLang.Call _ _ args=>args|_=>[]end.
Example beacon_call_shape:YaO=Seq YjV Yon/\YjV=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk7.
Proof. split;reflexivity. Qed.
Lemma Yctp {F}(s t:state 64 F):code s=Yi ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_&H)|(p&u&E&Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(YaU _ _(proj1 header_excludes_system)q st _ _(YfB _ _ _ _ C E)eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition Yctq {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\ memory t=memory mid/\globals t=globals mid/\reached Yon t sysbody sys.
Theorem Yctr {F}(b sys:state 64 F):mapped b ->reached YaO b sysbody sys ->exists en,reached YaO b sysbody en/\globals en=globals b/\memory en=memory b/\memaddrs en=memaddrs b/\(en=sys \/Yctq en sys).
Proof.
intros M R;destruct beacon_call_shape as(S&A);rewrite S in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(Yctp(set_locals ls(dec_clock t))sys(proj1 M)Body)]]].
- match goal with H:evaluate(YjV,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached YaO b YjV b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Run)]].
+split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End QdW.
Module QeW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ Qgy QaX.
Import SourceSemantics.
Import QaT Qbp.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp Qaj.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeV QaX QdW Qb8 Qaj QcZ.
Definition Yju:=YavF "process_unchecked_system_transaction" Yon.
Definition YCp:=match Yon with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Ycts:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:Yon=Dec(strlit "lasth")One Ycts(Seq YCp Yju) /\ excludes_site YIR YXe YCp=true/\Ymw no_reads YCp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yctt {F}(s sys:state 64 F):mapped s ->reached Yon s sysbody sys ->exists at_history,reached Yon s Yju at_history/\reached Yju at_history sysbody sys/\ memory at_history=memory s/\globals at_history=globals s/\memaddrs at_history=memaddrs s/\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S&No&Read);rewrite S in R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(q&t&E2&Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YCp(set_var(strlit "lasth")val s)_ _(proj1 M)No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(YCp,_)=(None,_) |- _=>pose proof(Ygp _(@YhH F)_ Read(set_var(strlit "lasth")val s)_ _(proj1 M)H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom&_&Byte&_)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End QeW.
Module QdG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdm Qgy QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab.
Definition Y28 {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\Yj t=Yj mid/\clock t=clock mid/\reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t/\reached tail t sysbody sys.
Theorem Yctu {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yj en=Yj b/\(en=sys \/Y28 args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(Yctp(set_locals ls(dec_clock t))sys(proj1 M)Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Run)]].
+split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition YgI:=match Yju with Seq p _=>p|_=>panLang.Skip end.
Definition YhV:=match Yju with Seq _ q=>q|_=>panLang.Skip end.
Definition Yctv:=match YgI with panLang.Call _ _ args=>args|_=>[]end.
End QdG.
Module QaYD.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbp Qac Qhf QaJ QbY QeV QiI QhF Qjk Qb8.
Theorem Yctw input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b hdr bo,reached QG.entry_call start YaO b/\reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\YJL b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctY input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YJL s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(YctV _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctf start b lower M(Yac _ _ _ D)Prior Saved Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPl _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPl,_)=(None,_) |- _=>pose proof(Yctg _ _ hdr bo Mb A Kept H)as Layout end.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End QaYD.
Module QaYE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbp Qt1 QJ Qaf QT QN QY QaCe QuP QaCf Qav QG QQ Qak Qbk Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgy Qfc QtR.
Local Abbreviation site:=YQj.
Example block_before_fork_check:forallb(YaF YI4 YRE)(functions guestAst)=true/\ init_spine YI4 YRE 13 Yqc=true/\ snd(split_sequence 13 Yqc)=Seq Y7P YD8/\YI4 site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yctx {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start site s ->exists u v ret last,reached QG.entry_call start YBF u/\evaluate(YBF,u)=(Some(panSem.Return ret),v) /\ globals last=globals v/\reached YD8 last site s/\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(YbdV _ _ 13 Yqc main site s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRt 13 Yqc main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y7P YD8)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed Y7P _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y7P,x)=(None,_) |- _=>destruct(Ydi x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YBF,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qag Qch Qgy QtR QuP QT QN QG QQ QJ Qav Qfe Qpa Qc7 QbI Qaq ProtectedGlobal QaS.
Example block_target_heap_checks:forallb(YaF YI4 Qc7.writer_family)(functions guestAst)=true/\ excludes_site YmH YFg YD8=true/\check_marks[]YD8=true/\Yg5 YD8=true/\ forallb(fun k=>keeps_key k YFg YD8)YuR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycty {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->List.In key YuR ->YcRd key s.
Proof.
intros M B At Member;destruct(Yctx start s(proj1 M)At)as(en&mid&ret&last&Reach&Run&Globals&Post&C).
destruct(YcRe start en mid key ret Member M B Reach Run)as(ptr&Ptr&Low&Floor).
destruct block_target_heap_checks as(Table&NoInit&Marks&Pure&All).
destruct output_floor_checks as(_&Closed&_).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4V in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Stable) &_) &_) &_) &_).
exists ptr;split.
- rewrite(proj2(Yai _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(YnQ YD8 last(w2n ptr+24)C _ YI4 Table Marks Pure _ _ _ Post(proj2(proj2(proj2 block_before_fork_check)))).
+intros p u args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+change(YaK(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QaYE.
Module QzP.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QeK Qag Qfl QxW Qdi QGC Qbl QGP QGQ QGV QaM.
Import Qfc Qa7 Qdn QtR QuP.
Definition Yctz key:=forallb(Qag.entry_ok key YFg)(functions guestAst).
Example target_functions_all:forallb Yctz YuR=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycu0 key:=keeps_key key YFg YCo.
Example target_fields_all:forallb Ycu0 YuR=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycu1 key:=keeps_key key YFg YeH.
Example target_attempt_all:forallb Ycu1 YuR=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycu2 key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb Ycu2 YuR=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycu3 key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb Ycu3 YuR=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycu4 a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qag.entry_ok functions keeps_key YFg YCo YeH YuR.
Lemma Ycu5 key:List.In key YuR ->forallb(Qag.entry_ok key YFg)(functions guestAst)=true/\ keeps_key key YFg YCo=true/\keeps_key key YFg YeH=true/\ key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall Yctz YuR))target_functions_all key Member)|split;[exact((proj1(forallb_forall Ycu0 YuR))target_fields_all key Member)|split;[exact((proj1(forallb_forall Ycu1 YuR))target_attempt_all key Member)|split;[exact(Ycu4 key(strlit "bs") ((proj1(forallb_forall Ycu2 YuR))target_not_bs_all key Member))|exact(Ycu4 key(strlit "heap_ptr") ((proj1(forallb_forall Ycu3 YuR))target_not_heap_all key Member))]]]].
Qed.
Lemma Ycu6(gs:fmap varname(v 64))key(hp bs:word 64):key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End QzP.
Module QAv.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG.
Import Qhl Qgv QY QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD QeK Qag Qfl QxW Qdi QGC Qbl QGP QGQ QGV QfA QaM Qcr.
Import Qdh Qfc Qac Qdn QaYE QtR QuP QzP.
Definition Ycu7 {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Theorem Ycu8 {F}(start s t:state 64 F)ret key:mapped start ->base_addr start=n2w sourceBase ->List.In key YuR ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Ycu7 t key.
Proof.
intros M Base Member Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Ycty start u key M Base Visit Member)as(ptr&W&Low&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Ymg(strlit "bs")80)YCo u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(Ycu5 key Member)as(Stable&Kept&_&NB&NH).
exists bs,ptr;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCo,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yap _ _ Stable(YCo,mid)(proj1(YI _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ycu6 _ _ _ _ NB NH);exact W.
Qed.
End QAv.
Module QaYF.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qpa Qc7 QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qak Qd1 QcY Qea Qdr Qjb Qfc QGt.
Lemma Ycu9 {F} a b(s u:state 64 F):List.forallb(YaF YI4 YHP)(functions guestAst)=true ->code s=Yi ->YI4(Seq a b)=false ->excludes_site YI4 YHP a=true ->reached(Seq a b)s YQj u ->exists t,evaluate(a,s)=(None,t) /\reached b t YQj u.
Proof.
intros Early C Off Clean Path;assert(Mark:YI4 YQj=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YcuA {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YQj u ->exists buf,FLOOKUP(globals u)YaG=Some(ValWord buf) /\YaK(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(YaF YI4 YHP)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry YQj u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ycu9 YgB _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(Ycu9 Ynl _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ycu9 YnR _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Ycu9 mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Ycu9 YD5 _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAd ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaG=Some(ValWord buf) /\YaK(w2n buf+64)(globals e)).
{ destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTR(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:Ykf(Ylf(w2n buf+64))u).
{ refine(YnQ YF2 e(w2n buf+64)Ce _ YI4(proj2 block_record_floor_checks)Marks Writes Floor YQj u T5 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yai _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QaYF.
Module QT9.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG.
Import Qhl Qgv QY QjA Qj7 Qab QaS.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD QeK Qag Qfl QxW Qdi QGC Qbl QGP QGQ QGV QfA QaM Qcr.
Import Qdh Qfc Qac QaS Qdn QzP QAv Qks QcY QaYF Qjb.
Definition YcuB {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem YcuC {F}(start s t:state 64 F)ret key bytes allow:mapped start ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) -> (forall u,reached QG.entry_call start YQj u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\YaK(w2n ptr+bytes)(globals u)) ->forallb(Qag.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow YCo=true ->key<>strlit "bs" ->key<>strlit "heap_ptr" ->YcuB t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr&W&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Ymg(strlit "bs")80)YCo u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCo,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yap _ _ Closed(YCo,mid)(proj1(YI _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ycu6 _ _ _ _ NB NH);exact W.
Qed.
Theorem YcuD {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YcuB t YaG 64.
Proof.
intros M B At Run;apply(YcuC start s t ret YaG 64 Ytq M At Run(fun u R=>YcuA start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QT9.
Module Qcg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QbP QbF QgN QaA Qak QQ QY QaW Qdm Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QcT QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdh QaW Qfi QbP QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import Qay.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTe _ _ _(path_mapped _ _ _ _ M E) (YbLU input ctxt s0 k D _ E)Run).
Qed.
Theorem Ym4 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qcg.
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
Import QN QT QJ QQ Qce QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdV QaX Qfq QPV.
Import QaRL QbH Qdy Qak.
Import QaRb.
Import Qhl QaS QaHH QrL QaN Qag.
Local Abbreviation row s owner tab stop:=(Ytu s owner tab stop \/Ycap s owner tab stop).
Import Qlo QnT.
Definition YcuE:=Eval vm_compute in grow_preparation 10[strlit "htab_new"].
Definition YcuF f:=existsb(fun g=>bool_decide(f=g))YcuE.
Example warm_constructor_checks:forallb(Qag.entry_ok(strlit "ts")YcuF)(functions guestAst)=true/\ keeps_key(strlit "ts")YcuF(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaRh QaN.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaK(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s YhS last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:Yzx(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybm _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(Ycb0 s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YN4(DecCall bind sh(strlit "htab_new")args tail)YhS ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yl0 _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4S(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ycb0(set_locals ls(dec_clock s))z msg owner tab stop);try assumption.
*exact(Yap _ _(proj1 warm_constructor_checks) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks)_ _ Run).
*intros a Low;eapply(Ybjo(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame YccE Ycbp.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YHS 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YHS 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip YhS)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last(_&_&_&Row) (q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End Warm.
End QaYG.
Module Qu6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 Qdo ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QQ QY QaW Qgy QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import Qfi QaW Qc4.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydx)(functions guestAst)=true/\keeps_key(strlit "bs")Ydx YeH=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YcuG {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists buf base,Yn sys base/\w2n buf+64<=w2n base/\ forall p en,reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ Reach)as Cs.
destruct(YcTO start st M B Reach)as(buf&Buf&Floor).
assert(At:reached YeH st Qc4.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(YpP fresh_tx_site YeH st sys Qc4.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yai _ _ Table _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End Qu6.
Module QaYH.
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
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import QaRc QaRh QaRL.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
End QaYH.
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
Import QN QT QJ QQ Qce QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdV QaX.
Import QbH Qdy Qak.
Import QaRb.
Import Qhl QaS QaHH QrL Qag QnT QaRh QaN Qu6 QMA Q46.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaK(w2n msg)(globals s) /\YF3 s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s YhS last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yzx(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybm _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(Yctj s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YN4(DecCall bind sh(strlit "htab_new")args tail)YhS ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Yl0 _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4S(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yctj(set_locals ls(dec_clock s))z limit bs tab R);[|exact D|exact Byte|].
*exact(Yap _ _(proj1 Qu6.block_pointer_after_init) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M)eq_refl _ _ Run).
*intros a Above Low;eapply(Ybjo(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame YccE Ycbp.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YHS 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YHS 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip YhS)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End BlockWarm.
End QaYI.
Module QaYJ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qac Qhf QbY QaYD QdW Qay Qcg.
Theorem YcuH input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists first buf,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\YcB first buf/\ (first=sys \/Yctq first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(Yctw input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b&hdr&bo&Visit&Next&Bo&Low& (hp&Ptr&End&Hi) &Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yctr b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&G&Mem&Dom&Which).
assert(T:YcB first hp)by(apply(Yqh b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first)by exact(reached_trans _ _ _ _ _ _ Visit At).
destruct(Ym4 input ctxt s0 k first _ first D R(reached_root _ _))as(owner&B&K).
destruct T as(bs&tab&Bs&Slot&Lo&Gap&Fit&_&Tight&Empty);rewrite Bs in B;injection B as<-.
exists first,(YD bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.
End QaYJ.
Module Q7r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qmu.
Definition YcuI(buf b:word 64)(len:N):=b=buf/\len=64.
Definition YcuJ {F}(s:state 64 F)(owner buf:word 64):=88<=w2n buf/\exists bs tab,Yzd s owner bs tab(YcuI buf).
End Q7r.
Module QaYK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Q7r.
Definition YcuK {F}(s:state 64 F):=exists hp buf,Yn s hp/\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\YcuJ s hp buf.
End QaYK.
Module QaYL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat Qhr Qan QMA Q80.
Theorem YcuL {F}(s t:state 64 F)buf bs block hp ret:mapped s ->YF3 s buf bs block ->Yn s hp ->w2n hp<=w2n Yy ->w2n buf+24<=w2n hp ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) -> (forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(Bs&Slot&Low&Gap&Fit& [Empty|Live])H Hi Len Run.
- destruct(YcQ4 s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_&_&Keep);split;intros;apply Keep;lia.
- destruct(YpV s t bs block ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Addr&T&K&V&Call).
change(YIB(Yj s)buf block 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n YG)by(vm_compute;discriminate).
split;intros;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
+refine(YbmB en fin block ks ns ord pos 20 24(2*half)next hp key(n2w 1)rv buf(w2n hp-w2n buf)Me He ltac:(lia)Hi ltac:(lia)T K V _ ltac:(lia)ltac:(lia)ltac:(lia)_ Call a _).
*right;split;[unfold Ylj;lia|split;[exact Ready|repeat split;intros;lia]].
*unfold YoM,YU;repeat split;lia.
*unfold YC;lia.
+eapply(YcPs en fin block hp ks ns ord pos 20 24(2*half)next _ key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)He ltac:(lia)Hi Me T V K(or_introl(or_introl eq_refl))Call);assumption.
Qed.
End QaYL.
Module QO3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qc8 Qae Qad Qab Qat Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import QqS Qgl.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat Qhr QMA Q9U Qmu QaNl QaYL.
Lemma YcuM {F}(s:state 64 F)cap hp bs tab owns:Yzd s cap bs tab owns ->w2n cap<=w2n hp ->Yzd s hp bs tab owns.
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows)More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k&n&o&h&L&H&E&Min&Ak&An&Ao&End&Sep)|(k&n&o&h&pos&next&Sep&R&Range&Count&Min&Ak&An&Ao&End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem YcuN {F}(s t:state 64 F)cap bs tab hp ret owns:mapped s ->Yzd s cap bs tab owns ->w2n cap<=w2n hp ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,YC b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs&Slot&Low&Gap&Fit&Apart&Rows).
destruct(YpV s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&rv&actual&Entry&Exit&_&T&K&V&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
change((YAM(Yj s)cap tab 20 24 owns \/YH3(Yj s)cap tab 20 24(Ywl owns tab 24)))in Rows;rewrite<-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks&ns&ord&half&L&Hd&E&Half&_&_&_&_&Sep)|(ks&ns&ord&half&pos&next&Sep&R&Range&Count&Half&_)].
- refine(YbmB en fin tab ks ns ord(n2w 0)20 24(2*half)(n2w 1)hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(YbmB en fin tab ks ns ord pos 20 24(2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
right;split;[unfold Ylj;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QO3.
Module QaYM.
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
Import QN QT QJ QaT Qc4 QpK Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qag Qav QiP.
Example fresh_call_visible:forallb(YaF fresh_tx_site YmW)(functions guestAst)=true/\ keeps_key(strlit "bs")Ydx Qc4.fresh_tx_call=true/\ forallb(Qag.entry_ok(strlit "bs")Ydx)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaYM.
Module QaYN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF Qce QaT Qc8 Qfu Qae Qad Qab QaL QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeS Qhr Qd4.
Theorem YcuO {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->YBP s owner src frontier(Build_record_table 8 20 24 32) ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit(Slot&Sh&First)Key Mark.
destruct(Yl4 s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YAM(Yj s)frontier src(record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))YBh)in First;rewrite<-Entry in First.
destruct First as(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YbXD en fin src(n2w 1) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&_).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YC base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmB en fin src ks ns ord(n2w 0) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))cap(n2w 1)hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold YoM,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YC;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem YcuP {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->Yao s owner 8 src ->YIB s frontier src 20 24 ->w2n src+88<=w2n frontier ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(Yl4 s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YIB(Yj s)frontier src 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YC base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmB en fin src ks ns ord pos 20 24 cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[unfold Ylj;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold YoM,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YC;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End QaYN.
Module QAz.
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
Import QN QT QU QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhJ QaL QpS Qdj QJ QaM Q0c QwA QeF QaD Qab.
Local Abbreviation optional_tail:=(YnI(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma YcuQ {F} root(start s t:state 64 F)owner tab target ret:reached root start optional_tail s ->code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner 16 tab ->Yep s tab ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->exists m z f v,Ya m(strlit "addr")target/\Yj m=Yj s/\evaluate(Yec 8 "addr",m)=(None,z) /\reached root start(YnI pre)z/\evaluate(YnI pre,z)=(Some(panSem.Return v),f) /\Yj t=Yj f.
Proof.
intros At C G Field Empty K Run.
destruct(YLE _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
change(extra.OPT_MMAP(eval s)[YcQ1(strlit "ts")16;Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;rewrite(Y4x s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ywu st mid val C Get)as Frame;pose proof(Ybmg st mid tab target val C eq_refl eq_refl Empty Get)as ->end.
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
destruct(YcV2 root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaE(Yec 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QAz.
Module Qj9.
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
Import QN QT QU Qax QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC QZG QZg Q5q.
Import QmQ Qc8.
Import QpS Qbk QeF QaD QpK QwA.
Local Abbreviation optional_tail:=(YnI(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qak QcX QaM.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem Yqm {F} root(start s t:state 64 F)addr val:reached root start block_lookup_tail s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start after_block_read before/\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ywu st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaE record_call _ _ _ _ eq_refl Tail)as(before&Mark&End).
assert(SeqVisit:reached root start(Seq record_call after_block_read)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydi after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End Qj9.
Module QaYO.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeF QT Qbr Qda QaS Qfx Qjq.
Definition YcuR:=Ybkd++[strlit "htab_set"].
Definition YcuS:=fold_left YqW YcuR YNk.
Example mark_heap_checks:arena_check YcuS(Yec 8 "addr")=true/\ arena_check YcuS(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcuT {F} low p:arena_check YcuS p=true -> @Y7D(YaK low)F p.
Proof.
intros Check;refine(Ypr _(YsV low)_ _ _ Check).
exact(Ypm YqW(@YsZ(YaK low)F) (@YDq(YaK low)(YsV low)F)YcuR YNk(YbJi low)).
Qed.
End QaYO.
Module QaYP.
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
Import QG QN QT QJ QQ Qac Qad Qae QeK QaT Qa0 Qc4 QpK QeF Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 QxE.
Lemma YcuU {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPI start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QxE.Ycan mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
End QaYP.
Module Q6t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaj Qbc QJ QhJ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None|_=>None end.
Theorem YPW {F} (Env:@read_env F allow)mark p target:find_read_prefix mark p=Some target ->forall(s t:state 64 F)val,code s=Yi ->evaluate(p,s)=(Some(panSem.Return val),t) ->Yx t=Yx s \/exists en last,reached p s target en/\evaluate(target,en)=(Some(panSem.Return val),last) /\ Yx en=Yx s/\Yx t=Yx last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;try(lazymatch type of Found with Some _=Some _=>injection Found as<-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]]end);try(lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+injection Run as -> <-;left;exact(YdD _ Env p1 Check _ _ _ C One).
+pose proof(YdD _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val(eq_trans(evaluate_code_invariant _ _ _ _ One)C)Run)as[Same|(en&last&At&Tail&Before&After)].
*left;exact(eq_trans Same Data).
*right;exists en,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(YLE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&rv&z&u&Args&Lookup&_&Call&Post&Tail&Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in*end.
assert(B:Yx bound=Yx s)by exact Data.
assert(E:Yx t=Yx u)by exact(f_equal(@Yx F)Exit).
assert(Cb:code bound=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en&last&At&Ev&Before&After)].
+left;now rewrite E,Same,B.
+right;exists en,last;split;[exact(reached_trans _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition YcuV(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition YcuW:=match find_read_prefix(arithmetic_reader 8)YcuV(Yh guestFn_get_code)with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix(arithmetic_reader 8)YcuV(Yh guestFn_get_code)=Some YcuW/\YcuV YcuW=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q6t.
Module QQu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QxE QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Definition YI0:=match YcuW with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:YcuW=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(Yec 40 "k")YI0) /\ arithmetic_read_only(arithmetic_reader 8)YI0=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YcuX {F}(s t:state 64 F)hp owner tab stop buf ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ytu s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yn t hp/\(Ytu t owner tab stop \/Ycap t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[unfold Yn;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(Ycar _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(Ycar _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(Ycat entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Ytu u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QxE.Ycan u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Om:Ycap mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
split;[unfold Yn;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(Ycas _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Write)as(_&_&Bm&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QQu.
Module QjO.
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
Import QG QN QT QJ QQ Qac Qad Qae QeK QaT Qa0 QaKQ Qc4 QaA QpK QeF Qab QU Qan QeS QlZ Qar Qag Qai Qci QiP Qee.
Import words.
Import QN QT QJ QG QQ QeF QaT Qae Qad Qab QU Qh7 QeS QaYN QDL Qyk Qag QaYM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcH Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->YcB s limit ->YcB t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yqh s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ytx {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->exists base,Yn s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:YZ s).
{ refine(Yli fresh_tx_site start s Qc4.fresh_tx_call lower(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base&fp&sp&Ptr&Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qc4.fresh_tx_call M B eq_refl Site)as(other&H&Low&Fit&Al).
change(Yn s base)in Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof Run as Whole.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YcF2 en z base v Ms Hp(conj Low Fit)Exec)as(Ts&_)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(Yap _ _(proj2(proj2 fresh_call_visible)) (Qc4.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible))_ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDq en z v a Ms Exec base fp sp Ptr Ord End)as(h&_&_&_&Keep);exact Keep end.
Qed.
Lemma YcuY {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPI start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yap(strlit "bs")setter_member(proj1(YcRS _(or_intror eq_refl))) (Yec 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(YcuO mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End QjO.
Module Q6u.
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
Import QG QN QT QJ QQ Qae QaT Qa0 Qc4 QaL QpK QeF Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr QxE QaX QDL Qag Qyk Qai QaYN QaYP.
Import QjO Qan Qmu QaNo.
Lemma YcuZ {F}(s t u:state 64 F)hp:block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G&D&B&M)(G' &D' &B' &M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma Ycua {F}(s t:state 64 F)owner cap bs tab owns:block_prefix_frame s t owner ->w2n cap<=w2n owner ->Yzd s cap bs tab owns ->Yzd t cap bs tab owns.
Proof.
intros(G&D&B&M)Bound Rows;pose proof Rows as(_&_&Floor&_).
apply(YcTv s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ycub {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yec 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->Yn sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ytx start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(YcuU start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(YcuY start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yj mark)(Yj after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(YcuZ sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
apply(YcuZ sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yap(strlit "bs")setter_member(proj1(YcRS _(or_intror eq_refl))) (Yec 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(YcuP second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yao(Yj second)base 8 src);rewrite Frame;exact Slot|change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Q6u.
Module Qs8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3.
Lemma Ycuc {F}(s t:state 64 F)hp bs tab owns:Yzd s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yzd t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YPF s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTt s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qs8.
Module QPB.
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
Import QT Qaa QaI QaN QaZ QaD QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ycud(off:N):exp 64:=Op Add[Var Global(strlit "bs");panLang.Const(n2w off)].
Definition Ycue(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma Ycuf off e:off<72 -> (forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->Ycue(panLang.Store(Ycud off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ycud off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycud eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybm _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yo in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma Ycug g p q:Ycue p ->Ycue q ->Ycue(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Ycuh p q:Ycue p ->Ycue q ->Ycue(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya2 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Definition Ycui:=match Yh guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma Ycuj:Ycue Ycui.
Proof.
apply Ycug;[apply Ycuh|apply Ycug].
- apply(Ycuf 56);[reflexivity|intros;eexists;reflexivity].
- apply(Ycuf 64);[reflexivity|intros;eexists;eassumption].
- apply(Ycuf 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma Ycuk {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+72<=w2n a ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaE Ycui(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(Ycuj _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
End QPB.
Module QaYQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN Qaf QeF QpK QjY QY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS Qfq Qad Qae Qj2 QwG QG QaX QbL Qbk.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QMA.
Import QEi QaNR.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition Ycul:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition YNt:=match Ycul with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition Y9E:=[seq_second;binding_tail].
Theorem Ycum {F}(start sys wrapper:state 64 F):code start=Yi ->reached QG.entry_call start checked_body sys ->follows_route YcRj checked_body sys YVr wrapper ->exists mid ex ef target ev mark after,reached QG.entry_call start checked_body sys/\follows_route(seq_second::binding_tail::Y9E)checked_body sys YVr wrapper/\evaluate(QpK.fresh_tx_call,sys)=(None,mid) /\ Yj ex=Yj mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\ Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yj mark=Yj mid/\evaluate(Yec 8 "addr",mark)=(None,after) /\ reached checked_body sys(YnI(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\ exists lookup codefin cv,reached checked_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ (exists ready,reached checked_body sys YNt ready/\follows_route Y9E YNt ready YVr wrapper/\Yj ready=Yj codefin) /\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YF3 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YF3 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ytu result owner tab stop ->Ytu lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::Y9E) (Seq QpK.fresh_tx_call Ycul)sys YVr wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YNt)mid YNt z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YJ _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfD target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached checked_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(Yctn _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YCu _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YOz _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Ydi sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYQ.
Module QTG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qhr QjC QmQ QMA QaNm.
Definition YR8 {F}(s:state 64 F)(owner tab stop ct ce:word 64):=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yao s owner 8 tab/\ w2n owner+72<=w2n tab/\w2n tab+88<=w2n ct/\w2n ct+88<=w2n ce/\w2n ce<=w2n stop/\ YH3 s stop tab 20 24(YcTr ct ce).
Lemma Ycun {F}(s t:state 64 F)owner tab stop ct ce:YR8 s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->YR8 t owner tab stop ct ce.
Proof.
intros(Ts&Slot&O&T&C&H&ks&ns&ord&half&pos&next&Ex&Ready&Count&Twice&Min&Ak&An&Ao&End)G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite Same;[exact(proj2 Slot)| | |left];rewrite Yo by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(YbmJ s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Ylj;lia)Dom Byte).
intros seg len a Member(Lo&Hi).
pose proof Ready as((Lay&_) &_);pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)stop Lay End seg len Member)as Fits.
pose proof Lay as((NF&NE&_) &KF&KE&_).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QTG.
Module QHK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QbP QbF QgN QaA Qak QQ QaW Qdm Qgy QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QaW Qfi QbP QAv QzP QsR QtR QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Theorem Ycuo input ctxt s0 k st key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->List.In key YuR ->Ycu7 st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycu8 start _ _ _ key M(Yac _ _ _ D)Member E Run).
Qed.
Theorem Ycup input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRs start sys ptr C Root Ptr)as(key&Member&Target).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycuo input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YJ _ _ C _ _ Visit)as Cs;destruct(Ycu5 key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yai _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
End QHK.
Module QwL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import Qa7 QbP QbF QgN QaA Qak QQ Qdm QaX QG.
Import SourceSemantics.
Import Qac Qah QcT Qce QaT QG Qc8.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdn QcH QaNf Qay Qby.
Theorem YFv input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YcB st buf.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcTV _ _ _(path_mapped _ _ _ _ M E) (YbLU input ctxt s0 k D _ E)Run)as(owner&lo&buf&G&Buf&Low&tab&stop&First& (Slot&Foot&Empty) &High&_).
destruct(YcTS start _ _ _ M(Yac _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(YcTe _ _ _(path_mapped _ _ _ _ M E) (YbLU input ctxt s0 k D _ E)Run)as(bs&Bg&K);rewrite G in Bg;injection Bg as<-;rewrite Buf in K;injection K as Eq.
assert(T:YAM last buf tab 20 24 YBh)by(apply(YPF _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite<-Eq;split;[lia|exact T]].
Qed.
Import QbP.
End QwL.
Module QaYR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QbP QbF QgN QaA Qak QQ QaW Qdm Qgy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QcT QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QaW Qfi QbP QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import Qay.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTe _ _ _(path_mapped _ _ _ _ M E) (YbLU input ctxt s0 k D _ E)Run).
Qed.
Import QHK QwL Qu6.
Theorem Ycuq input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")key ->Yn sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YFv input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Ycup input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(YcuG start sys M(Yac _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYR.
Module QaYS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgQ Qhr Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import Qag Qyk.
Import Parameters.
Import alignment.
Import QaX QDL.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS Qhr QoK QaNl QeF.
Theorem Ycur {F}(s t:state 64 F)owner tab hp key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner 8 tab ->88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YIB s hp tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(Yec 8 "addr",s)=(None,t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\Yao t owner 8 tab/\YIB t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(Yl4 s t _ _ owner tab key(proj1 M)Bs Slot Key Run)as(en&fin&v&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Hp).
change(YIB(Yj s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YwF en tab ks ns ord 20 24 cap pos next ->YpU tab hp ks ns ord cap 24 key 20).
{ apply(YcTj en hp tab key Older ltac:(lia)). }
destruct(Ybm9 en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold Ylj;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yn(Yj t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yap(strlit "ts")setter_member(proj1(YcRS _(or_introl eq_refl))) (Yec 8 "addr",s)(proj1 M)eq_refl _ _ Run);exact Bs.
- split;[|change(YIB(Yj t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yl in*;rewrite<-Cell;change(memory(Yj t)(owner+n2w 8)%w=memory(Yj s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmB en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v owner 72 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold Ylj;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YoM,YU;repeat split;lia.
+unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaYS.
Module QaYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS QaNk QMA QaNl Qmu Q9U QaNn QaNo.
Definition Ycus(prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=prior b n \/YcTu owner hp b n.
Lemma Ycut {F}(s:state 64 F)owner hp bs tab prior:Yzd s owner bs tab prior ->Yzd s owner bs tab(Ycus prior owner hp).
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n[P|(_&_&Above&_)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
+left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Lay as((_&NE&_) &_&KE&_);unfold YoM;repeat split;right;lia.
+right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Ready as((Lay&_) &_);pose proof Lay as((_&NE&_) &_&KE&_);unfold YoM;repeat split;right;lia.
Qed.
End QaYT.
Module QaYU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF Qce QaT Qc8 Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx Qu1.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QxE QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb.
Lemma Ycuu {F}(s t:state 64 F)row name owner tab stop key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->YBP s owner tab stop row ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->YdV s t(w2n tab) (w2n stop-w2n tab).
Proof.
intros M G(Slot&Fit&Empty)Key Run.
destruct(Yl4 s t _ _ owner tab key(proj1 M)G Slot Key Run)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YAM(Yj s)stop tab(record_key_size row)(record_stride row)YBh)in Empty;rewrite<-Entry in Empty.
destruct Empty as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
intros a Where;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
refine(Ybcs en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half)_ rv Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma Ycuv {F}(s t:state 64 F)hp bs bt owns buf:Yzd s hp bs bt owns ->owns buf 64 ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yzd t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(YcTm s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem Ycuw {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ytu s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->Yzd s limit bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yzd t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Ycuv s t limit bs bt owns buf Layout OwnBuf Data Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Ycuv s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(Ycar _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcTn entry z limit bs bt owns buf(ValWord key)Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia)Make)as Lz;pose proof(Ycat entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Ytu u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QxE.Ycan u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(Yzd u limit bs bt owns)in Lz.
assert(Fr:=Ycuu u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:Yzd mid limit bs bt owns)by(apply(YcTm u mid limit bs bt owns tab(w2n stop-w2n tab)Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:Ycap mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(Ycuv mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem Ycux {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ytu s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->Yzd s hp bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yzd t hp bs bt owns.
Proof. exact(Ycuw s t hp owner tab stop buf ret bs bt owns hp). Qed.
End QaYU.
Module QaYV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QxE QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG.
Theorem Ycuy {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ytu s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YR8 s owner addr limit tab stop ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YR8 t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply(Ycun s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:YR8 en owner addr limit tab stop)by(apply(Ycun s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(Ycar _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(Ycat entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Around);assert(Lz:YR8 z owner addr limit tab stop)by(apply(Ycun entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Ytu u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QxE.Ycan u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YR8 u owner addr limit tab stop)in Lz.
assert(Fr:=Ycuu u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YR8 mid owner addr limit tab stop).
{ apply(Ycun u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:Ycap mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(Ycun mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QaYV.
Module QaYW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QWM QTE QJ QT.
Definition Ycuz f:=bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "key_to_nibbles").
Definition Ycv0 f:=account_writer f&&negb(Ycuz f).
End QaYW.
Module Qhp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX QcX QfZ QcZ Qbc Qfq QWM Qcs Qdu QbD Qaq Qaf Qag Qlo.
Definition Ycv1 f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition Ycv2 f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:Ye8 Yme(call_frame_check Ycv1 Ycv2 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycv3:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yrx f:=existsb(fun g=>bool_decide(f=g))Ycv3.
Example witness_ts_check:forallb(Qag.entry_ok(strlit "ts")Yrx)(functions guestAst)=true/\keeps_key(strlit "ts")Yrx after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ycv4 {F}(s:state 64 F)(a:word 64):= (forall p f args,Ycv1 f=true ->YN p f args ->YcR after_block_read s(Ynp a(memory s a))p f args) /\ (forall p st f args b ls rt,reached after_block_read s p st ->YN p f args ->Ycv2 f=true ->QJ.entry_call st f args b ls rt ->Yft b(set_locals ls(dec_clock st))a).
Lemma YkF {F}(s t:state 64 F)a rv:code s=Yi ->Ycv4 s a ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yej after_block_read s(Ynp a(memory s a))after_block_read).
{ apply(YzA after_block_read s(Ynp a(memory s a)) (Yx2 a(memory s a))Yme(call_frame_check Ycv1 Ycv2 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(Yx2 a(memory s a)u z);[|exact In].
exact(YdD _(@YhH F)q Pure u z o(YJ _ _ C _ _ Site)E).
- intros p f args Good Here;exact(Ybpt Ycv1 Ycv2 16 after_block_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
Theorem Ycv5 {F}(s t:state 64 F)owner tab stop rv:mapped s ->Ytu s owner tab stop -> (forall a,(a=(owner+n2w 40)%w \/exists off,off<=80/\a=(tab+n2w off)%w) ->Ycv4 s a) ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->Ytu t owner tab stop.
Proof.
intros M(Ts& (D&Handle) &Fit&Empty)Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(Yap(strlit "ts")Yrx(proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check)_ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t(owner+n2w 40)%w=panSem.Word tab);rewrite(YkF s t _ rv(proj1 M)(Sites _(or_introl eq_refl))Run);exact Handle]|split;[exact Fit|]].
apply(YPF s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Bound;exact(YkF s t _ rv(proj1 M)(Sites _(or_intror(ex_intro _ off(conj Bound eq_refl))))Run).
Qed.
End Qhp.
Module QF8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qc7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ycv6 name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QF8.
Module Qyn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaP Qav Qlo Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QjA Qhx.
Local Abbreviation deploy:= (Yh guestFn_account_deployable).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Ycv7 args:=YcO0 Ytp args||YcO0 block_reads args.
Definition Ycv8(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YJr f&&negb(Ycv7 args) |_=>false end.
Definition Ycv9:=Eval vm_compute in grow_preparation 14[strlit "account_deployable"].
Definition YcvA f:=existsb(fun g=>bool_decide(f=g))Ycv9.
Example deploy_set_sites_checked:forallb(YaF Ycv8 YcvA)(functions guestAst)=true/\ excludes_site Ycv8 YcvA deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qyn.
Module QGl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QhQ Qav QT QkC QfT.
Open Scope N_scope.
Local Opaque evaluate.
Import QiP QBI QBa Qc7.
Example decoder_call_writers:forallb(YaF YIr YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(YaF YIr YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(YaF YIr Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QGl.
Module QaYX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QG QhQ QT QkC.
Open Scope N_scope.
Local Opaque evaluate.
Import QaP QtJ Qa1C Q6g QaU QaMi Qar QBr QUz QaMj QaMk Qbn QCp.
Theorem YcvB {F}(s t:state 64 F)f args b ls sh r hp fp sp:List.In f YcOb ->mapped s ->YaI s hp fp sp ->YbA hp fp sp ->QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ YRe s t(w2n hp).
Proof.
intros In M Ptr Ord(vs&Args&L&Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YcOa 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QtJ.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaHV vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbA in Ord;lia]].
- destruct(YYv vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbA in Ord;lia]].
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qak.Yak s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YbBj en t hp fp sp v M Ptr Ord Run)as(count&_&_&Inc&P&O&Low&Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma YcvC {F}(s t:state 64 F)hp fp sp r:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(YcOU,s)=(r,t) ->YaZ r ->exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ YRe s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YcOU,YagO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
exact(YcvB s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcOd;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcOa 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End QaYX.
Module QaYY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QG QhQ Qav Qaq Qaf QT QU QkC.
Open Scope N_scope.
Local Opaque evaluate.
Import QDK Qbp Qak QaO QaP.
Import asm.
Import lemmas.
Import panLang.
Import Qaa QDK QCp QaMl.
Import asm.
Import panLang.
Import QaMr QaMq QaMp Qaa QaMs.
Theorem YcvD {F}(start s u:state 64 F)p xs b ls rt q out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->Ya(set_locals ls(dec_clock s))YKA out ->reached b(set_locals ls(dec_clock s))q u ->YcP1 q=true ->exists x len,code x=Yi/\reached YcPC x q u/\Ya x YKA out/\w2n out+56<=scratchStart/\ eval x YcP3=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcP9 en u q C Visit Mark)as(st&z&Region&Guard&Tail).
pose proof(YJ _ en C _ _ Region)as Cs;destruct(YcPA st z Cs Guard)as(-> &len&Len&Fit).
destruct scan_prefix_shape as(Shape&Clear&Reset&End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YcOR st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YcOf start s st p xs decoder_body ls rt YcOR M Base At Here Enter ClearAt eq_refl)as(out' &Out&Ext).
assert(EntryOut:Ya st YKA out)by(unfold Ya;rewrite(YcOX en st YcOR C ClearAt eq_refl);exact Output).
unfold Ya in EntryOut,Out;rewrite EntryOut in Out;injection Out as<-.
destruct(YcPE _ _ _ _ _ Cs Clear Tail Mark)as(mid&Z&After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YcPE _ _ _ _ _ Cm Reset After Mark)as(x&Init&Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached YcPC x q u).
{ destruct(Ya5 _ _ _ _ Last)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(YcPC,_)=_|- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaU _ _ no_nested_lane YcPD y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YKA \/k=strlit "f1" ->FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k YcPB=true/\framed k YcOR=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybf k YcPB(proj1 Bind)mid x None Init Logic.I);exact(Ybf k YcOR(proj2 Bind)st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(YcPF st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma YcvE {F}(s t:state 64 F)e out len i dst:code s=Yi ->Ya s YKA out ->w2n out+56<=scratchStart ->eval s YcP3=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_&Body&_&_&End).
rewrite Body in At.
destruct(YcPP _ _ _ _ _ _ _ At eq_refl)as(pos&Pos&Mid).
rewrite(YcPM s len i Len I)in Pos;injection Pos as<-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in*.
assert(O:Ya mid YKA out)by(unfold mid,YKA,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcPP _ _ _ _ _ _ _ Mid eq_refl)as(lp&Lp&Seq).
change(eval mid YcPI=Some lp)in Lp;rewrite(YcPO mid out pos O P)in Lp;injection Lp as<-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in*.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,YcPJ=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya5 _ _ _ _ Seq)as[(Bad&_)|(a&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ More)as[(_&Eq)|(a&z&Bad&_)];[symmetry;exact Eq|].
destruct Put as(rhs&Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(YcPJ,_)=_|- _=>assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaU _ _ no_nested_lane YcPK z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as<-.
assert(Small:w2n pos<32)by exact(YcPN len i Active Bound).
unfold ptr;rewrite Yo by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem YcvF {F}(start s:state 64 F)p args b ls rt out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))YKA out ->forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(YcvD _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)as(x&len&Cx&Scan&Out&Ext&Len&Bound).
destruct(YcPL x u _ out len Cx Out Len Scan eq_refl)as(entry&i&Ce&In&V&L&I&Active).
exact(YcvE entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End QaYY.
Module QGq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QQ QJ QG QhQ Qaq Qaf Qcs QT QU QkC.
Open Scope N_scope.
Local Opaque evaluate.
Import QDK QdF Qak QaP.
Import asm.
Import lemmas.
Import panLang.
Import Qaa QCp QDK QaMk QaMl Qdu QcZ Qac QWM QaU QbD Qbn QrL Qbc Qaj Qar.
Import panLang.
Import QbJ QaMm QaYX QaYY QyI Qa9y QpZ Qbb QlW.
Definition YcvG {F}(s:state 64 F)(a:word 64):=exists hp fp sp,YaI s hp fp sp/\ YbA hp fp sp/\w2n a+8<=w2n hp.
Lemma YcvH {F}(u z:state 64 F)a:globals z=globals u ->YcvG u a ->YcvG z a.
Proof. intros G(hp&fp&sp&P&O&B);exists hp,fp,sp;split;[unfold YaI in*;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcvI {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YAY ->Yiq start key) ->let en:=set_locals ls(dec_clock s)in Ya en YKA out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->YcvG en addr ->evaluate(b,en)=(r,t) ->Yah r ->YcvG t addr/\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(YJ _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>YcvG u addr/\ Ynp addr(memory s addr)u).
assert(Same:forall u z,Yx z=Yx u ->P u ->P z).
{ intros u z E(Room&Cell);split;[exact(YcvH u z addr(f_equal snd E)Room)|exact(Yx2 addr(memory s addr)u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->YcOS q=true ->Ya u YKA out).
{ intros q u V G;unfold Ya;rewrite(YcOX en u q C V G);exact Out. }
assert(Caught:Yej decoder_body en P YcOU).
{ intros u o z Visit[(hp&fp&sp&Ptr&Ord&Hi)Cell]E Good.
destruct(YcvC u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Ynp in*;rewrite Low by lia;exact Cell]. }
assert(Keep:Yej decoder_body en P decoder_body).
{ refine(YzA decoder_body en P Same YcOl YcOm _ _ decoder_body decoder_plan).
- intros q Check;unfold YcOl in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(YdD _(@YhH F)_ Pure _ _ _(YJ _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YcOk in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i&In&Eq);apply bool_decide_spec in Eq;subst e.
destruct(YcOy start s u p args decoder_body ls rt i e0 val(proj1 M)Constants At Here Enter Visit V)as(w& ->).
rewrite(YcOg u out i(KeepOut _ _ Visit eq_refl))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite Yo in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(Yaej e0 u val Scalar V)as(w& ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(YcvF _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,Ynp in*;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as<- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as<- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YDz _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
*apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcOd u z _ o(YJ _ en C _ _ Visit)E Good).
*apply bool_decide_spec in Clear;rewrite Clear.
refine(YbNA _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E Good;pose proof(YJ _ en C _ _ Visit)as Cu.
destruct Call as(vals&Values&Lookup&T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite YYE in Lookup.
cbn[YcOQ extra.OPT_MMAP]in Values;rewrite(YcOg u out 8(KeepOut _ _ Visit eq_refl))in Values;injection Values as<-.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(Yn2 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(YcvH u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(YbSW st z _ Cu E)end|exact(proj1 Prior)]|].
unfold Ynp;lazymatch type of E with evaluate(_,?st)=_=>pose proof(YbSV st z(out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)ltac:(rewrite Yo by lia;lia)E)as K end.
rewrite(K addr)by(left;rewrite Yo by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YcOm in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(YcvB u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Ynp in*;rewrite Low by lia;exact Cell]. }
assert(Flow:YaZ r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow||contradiction).
exact(Keep en _ t(reached_root _ _) (conj Arenas eq_refl)Run Flow).
Qed.
Theorem YcvJ {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YAY ->Yiq start key) ->let en:=set_locals ls(dec_clock s)in Ya en YKA out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->YcvG en addr ->evaluate(b,en)=(r,t) ->Yah r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(YcvI start s t p args b ls rt r addr out M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.
Theorem YcvK {F}(start s t:state 64 F)p args b ls rt ret addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YAY ->Yiq start key) ->let en:=set_locals ls(dec_clock s)in Ya en YKA out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->YcvG en addr ->evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(YcvJ start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End QGq.
Module QaYZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhQ Qf0 QbL Qdc QaM.
Definition after_open_site:=Seq preparation prepared.
Import QbP QaEr Q4r Qx1 Qyf Qai QQ.
Import Parameters.
Theorem YcvL {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists msg,Ya s(strlit "msg")msg/\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(YkS _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(YkS _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YP0 in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(YkS _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YJ _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(YfD msg(eq_sym Sh))as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _(dec_clock x))=(Some(panSem.Return _),?z) |- _=>pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _|- _=>destruct H as(_&_&_&Tick);lia end. }
destruct(Ybe4 start x m C Open Vmsg)as(proc&Eq&Visit&Ptr&_).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(YcSr start proc m(lower+1)M(YLX start(lower+1)M Base Prior Saved)ltac:(lia)Visit Ptr).
Qed.
End QaYZ.
Module QaYa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QbP QaW QcC Qav QDl QBI Qax Qae Qad QU Qc7 QbF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QF8 QcX Qdo Qe8.
Lemma YcvM {F} mark parent(wrapper u:state 64 F)q:YqB mark parent ->excludes_site(Yip mark(Yjw mark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->collect_sites(Yjw mark)after_block_read=[] ->code wrapper=Yi ->reached after_block_read wrapper q u ->mark q=true ->exists x,reached after_block_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygi mark _ _ D P after_block_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Visit Here)as I.
unfold YeM in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbNX(Yjw mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YcvN {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycv6 name n seq in YqB mark seq ->YqB seqmark bind ->excludes_site(Yip mark(Yjw mark))(fun _=>true)after_block_read=true ->excludes_site(Yip seqmark(Yjw seqmark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaF allocmark Qc7.writer_family)(functions guestAst)=true) ->collect_sites(Yjw mark)after_block_read=[] ->collect_sites(Yjw seqmark)after_block_read=[] ->YD7 after_block_read=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(YcvM mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YcvM seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(YpP allocmark after_block_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycv6 in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yez in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdX st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem YcvO {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper YLz caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(YcvN wrapper caller base YLz hash_tail(strlit "h")32 hash_site Ybpl Ybpm);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem YcvP {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper Yws caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yy.
Proof.
apply(YcvN wrapper caller base Yws decode_tail(strlit "a")56 YIr YcOC YcOD);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaYa.
Module QaYb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qan QG QkC Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import Qan QhA.
Import panLang.
Import Qye QhQ QDl QCX QeZ Qgc QaP QaY QlW.
Import list.
Import extra.
Import QaEm QWM QbD.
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
Import QT QN QJ Qaf Qaq QhQ Qav Qae QG QY QQ Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad Qgv Qye QbD QWM QaH QhA Qae.
Import SourceSemantics.
Import QWM QbD QY QlW Qaq.
Import QaYa QcX.
Example only_witness_hash:forallb(YaF Ybpn Ype)(functions guestAst)=true/\excludes_site Ybpn Ype after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_witness_hash)_ _ _ _ C(proj2 only_witness_hash)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with Ybpn ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YcvQ {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->YcR after_block_read en(Ynp addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yja addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YJ _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(YbpP _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn2 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YcvO en s base(YJ _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(Ybpr start s YLz M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybpj=Some vs)in A;cbn[Ybpj extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(YbnG entry t Yc1 Yc0 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yy6,YiA,YnO;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End QaYb.
Module QaYc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qar QvB QG Qah Qaw QkC Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq QY Qae Qad.
Import alignment.
Import panLang.
Import Qye QhQ QaP.
Import list.
Import extra.
Import QWM QbD.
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
Import QT QN QJ Qaf Qaq QhQ Qae QG QY QQ QU Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad QGl QBI Qai QyI Qgv Qye QGq QbD QWM QaH Qah Qar Qae Qaw.
Import SourceSemantics.
Import QWM QbD Qar QY Qaq.
Import QcX QaYa Qdo Qci Qgv.
Theorem YcvR {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yi ->reached QG.entry_call start after_block_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YIr p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YbpP _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(YcvP wrapper s base(YJ _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YJ _ _ C _ _ At),Fn in Lookup.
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
Theorem YcvS {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start after_block_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper Yws s ->lower<=clock s ->exists hp fp sp,YaI s hp fp sp/\ YbA hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:YZ s).
{ refine(Yli YIr start s Yws lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YpP YIr after_block_read wrapper s Yws(w2n base)decoder_call_allocations(YJ _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem YcvT input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YN site(strlit "decode_account_from_leaf")args ->YcR after_block_read en(Ynp a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(YcvR start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YIr site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YbpP _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Yxf _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YcvS start en u base lower M(Yac _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(YcvJ start u t Yws args b ls rt r a out M(Yac _ _ _ D)All Here Enter(YYt input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Ynp in*;rewrite Cell;exact Prior.
Qed.
End QaYc.
Module QlU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QbP QbF QgN QaA Qak QQ QY QaW Qdm Qgy QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh QaW Qfi QbP QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QT9 QcY Qks Qjb.
Theorem YcvU input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->YcuB st YaG 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcuD start _ _ _ M(Yac _ _ _ D)E Run).
Qed.
Theorem YcvV input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->YcuB u YaG 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcvU input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End QlU.
Module QhG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qan QG Qah Qaw QkC Qaq.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import Qan QhA.
Import panLang.
Import QaCn QhQ QbL QaEk.
Import SourceSemantics.
Import Qc7 QaH QcY Qxq Qac Qai.
Import QcX Qhp Qfq QaYb QaYc Qag.
Lemma YcvW {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YN p(strlit "key_to_nibbles")args ->args=Ybou.
Proof.
intros C At Here;pose proof(YaU Ybov Ype(proj1 dispatch_key_arguments)after_block_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Ybov]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQM)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma YcvX {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yi ->reached after_block_read en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaG=Some(ValWord buf) ->w2n buf+64<=w2n addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(YcvW en s site args C At Here)as ->.
change(FLOOKUP(globals s)YQM=Some(ValWord buf))in Buf.
cbn[Ybou extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Ybot _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qag.entry_ok YaG Yrx)(functions guestAst)=true/\keeps_key YaG Yrx after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Ycv4 en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold Ycv1 in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(YcvQ start en base a p args(memory en a)M(Yac _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(YcvT input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yai YaG Yrx(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as K.
apply(YcvX en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem YcvY input ctxt s0 k en last base nib owner tab stop lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Ytu en owner tab stop ->Yn en base ->w2n base<=w2n Yy ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->w2n YG<=w2n owner ->w2n YG<=w2n tab ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Ytu last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Ycv5 en last owner tab stop result(path_mapped _ _ _ _ M Root)Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;destruct Where as[->|(off&B& ->)];rewrite Yo by(pose proof(w2n_lt base);lia);lia.
Qed.
End QhG.
Module QaYd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QQ QY QaW Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qdh QaW Qfi QzP QsR QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB QG Qah QkC.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import QY Qae Qad.
Import alignment.
Import QaW.
Import panLang.
Import QaCn QhQ QbL.
Import SourceSemantics.
Import Qc7 QaH Qfi Qa7 QcY Qjb Qai.
Import QcX Qhp Qag.
Local Opaque guestAst Yi.
Import QMA Q46 Q39 QhG Qcv Qdh Qyo QlU QHK QsR Qfi Qa7 Qgy.
Theorem YcvZ input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRq true start sys ptr C Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcRr true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe(eq_refl:Yfu Yea YIR YOV(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycuo input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YJ _ _ C _ _ Visit)as Cs;destruct(Ycu5 key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yai _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Import QT9 QcY Qks Qjb.
Theorem Ycva input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->reached(Yh guestFn_process_checked_system_transaction)sys p u ->YcuB u YaG 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe(eq_refl:Yfu Yea YIR YOV(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcvU input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem Ycvb input ctxt s0 k sys en t base bs tab lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->reached(Yh guestFn_process_checked_system_transaction)sys after_block_read en ->Yn en base ->w2n base<=w2n Yy ->YF3 en base bs tab ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop,Yn t stop/\w2n base<=w2n stop<=w2n Yy/\YF3 t stop bs tab/\ FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Ce.
destruct(Ycva input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YkF en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yh2 after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(Yctk t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yctj en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yap _ _(proj1 Qdh.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaYd.
Module QaYe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 Qdo QU ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QQ QY QaW Qgy QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import Qfi QaW Qc4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 Qdo QU ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QQ QY QaW Qgy QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QaW Qfi QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QwL QaYd Qu6.
Theorem Ycvc {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->exists buf base,Yn sys base/\w2n buf+64<=w2n base/\ forall p en,reached(Yh guestFn_process_checked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init(eq_refl:Yfu Yea YIR YOV(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ Reach)as Cs.
destruct(YcTO start st M B Reach)as(buf&Buf&Floor).
assert(At:reached YeH st Qc4.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(YpP fresh_tx_site YeH st sys Qc4.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yai _ _ Table _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem Ycvd input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")key ->Yn sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Yfu Yea YIR YOV(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YFv input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(YcvZ input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(Ycvc start sys M(Yac _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYe.
Module QaYf.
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
Import QG QN QT QJ QQ Qac Qad Qae QeK QaT Qa0 Qc4 QaN5 QaL QpK QeF Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qhr QaX QDL Qag Qyk Qai QaYN.
Import Q6u QxE QjO.
Lemma Ycve {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yy/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yn after hp/\ Yao after owner 8 src/\YIB after frontier src 20 24/\ forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YBP after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YPI start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QxE.Ycan mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YI _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcRP _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcQC mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
Lemma Ycvf {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YPI start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QxE.Ycan mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
Lemma Ycvg {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
pose proof Root as At.
destruct(YPI start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yap(strlit "bs")setter_member(proj1(YcRS _(or_intror eq_refl))) (Yec 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(YcuO mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem Ycvh {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yec 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->Yn sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(Ytx start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycvf start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(Ycvg start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yj mark)(Yj after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(YcuZ sys mid second base FreshKeep F1)).
destruct(Ycve start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
apply(YcuZ sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yap(strlit "bs")setter_member(proj1(YcRS _(or_intror eq_refl))) (Yec 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(YcuP second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yao(Yj second)base 8 src);rewrite Frame;exact Slot|change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QaYf.
Module QaYg.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qa0 Qc4 QaL Qbk QpK Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qd4 Qaf QY QaRI QcX QaX QwG Qai QAz Qfq Qj2 QMA Qah Qaw QTG QaNm QaYS.
Import SourceSemantics.
Local Opaque guestAst.
Import QjO QaYe QaYQ QaYf QaNR.
Theorem Ycvi input ctxt s0 k sys wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcRj(Yh guestFn_process_checked_system_transaction)sys YVr wrapper ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock wrapper ->exists st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys/\ reached(Yh guestFn_process_checked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_checked_system_transaction)sys YNt ready/\follows_route Y9E YNt ready YVr wrapper/\Yj ready=Yj codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Ytu st owner ct ce/\YR8 st owner tab cur ct ce/\ (forall h,Yn fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\ forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\ (112<=w2n owner ->block_prefix_frame sys st owner) /\ (Ytu fin owner ct ce ->Ytu lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YF3 fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YF3 lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YR8 fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YR8 lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Ycum start sys wrapper(proj1 M)AtSys Route)as(mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ycve start sys mid mark after target M B FreshAt New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yj mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YJ _ _(proj1 M)_ _ Root). }
destruct(YcuQ _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yn second hp)by(change(Yn(Yj second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YOz _ _ _ _ _ Path).
destruct(Ycvh start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YBP done_ owner ct ce cr).
{ apply(Ycam second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold Ylj;lia|cbv[cr record_offset];lia|change(Yao(Yj second)owner 8 src);rewrite Frame;exact Slot|change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live|change(YBP(Yj second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcQ6 start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(Ycvf start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold Yn in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yn in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(Ycvd input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yao second base 8 src)by(change(Yao(Yj second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YIB second h src 20 24).
{ change(YIB(Yj second)h src 20 24);rewrite Frame;change(YIB after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(Ycur second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YIB second frontier src 20 24)by(change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTs second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yn in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YCu _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Ydi second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yn fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result f)by(change(Yn(Yj result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yj fin) /\be lookup=be(Yj fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yj fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yn(Yj ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Ytu(Yj result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yn(Yj result)f);rewrite FinalFrame;exact Hf.
++change(YF3(Yj result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result floorp)by(change(Yn(Yj result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YR8 result base src cur ct ce)by(change(YR8(Yj result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(Ycun result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End QaYg.
Module QaYh.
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
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import Qmu.
Lemma Ycvj {F}(s:state 64 F)hp bs tab(old small:word 64->N->Prop): (forall b n,small b n ->old b n) ->Yzd s hp bs tab old ->Yzd s hp bs tab small.
Proof.
intros Sub(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n(Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n(Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaYh.
Module QaYi.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG QaYQ QaNR.
Definition Ycvk:=match YNt with Seq p _=>p|_=>Skip end.
Definition Ycvl:=match YNt with Seq _ p=>p|_=>Skip end.
Definition YPv:=match Ycvl with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:YVr=YPv.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycvm {F}(s t:state 64 F):evaluate(Ycvk,s)=(None,t) ->t=s.
Proof.
change Ycvk with(If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];discriminate|congruence].
Qed.
End QaYi.
Module Qme.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy QaX.
Import SourceSemantics.
Import QaT Qbp.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG.
Definition YrC:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition YwK:=match YhV with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Lemma Ycvn {F}(s sys:state 64 F)p q:Seq p q<>sysbody ->excludes_site YIR YXe p=true ->mapped s ->reached(Seq p q)s sysbody sys ->exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys/\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[congruence|].
inversion E;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(proj1 M)No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End Qme.
Module QaYj.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG QbY QaR.
Lemma Ycvo {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(YdI,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QaYj.
Module Qrg.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG QaYK.
Import Qme QaYj QbY QaX.
Definition YiM:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition YvU:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition YHO:=match YfC with Seq p _=>p|_=>Skip end.
Definition Yu6:=match YfC with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq YvU Yu6.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,reached QG.entry_call start YiM s ->evaluate(YiM,s)=(None,t) ->lower<=clock t ->YcuK s ->YcuK t.
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
End Qrg.
Module QaYk.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG QaYQ QaYi Qme.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrg.
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Definition request_loop:=match Qdc.declaration_named(strlit "i")Yg9 with|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.
Hypothesis M:mapped start.
End RequestPath.
End QaYk.
Module QeB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaX QG.
Import SourceSemantics.
Import QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qam Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaY3 QhF Qiq QiI QaN QaI Qaa Qdz QZ QaL QaYk.
Definition Yph {F}(s:state 64 F)bo limit(fields:list(N*word 64)):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit/\YaK limit(globals s) /\ forall off v,List.In(off,v)fields ->off+8<=88/\Yao s bo off v.
Lemma Ycvp {F}(s t:state 64 F)bo limit fields:globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->Yph s bo limit fields ->Yph t bo limit fields.
Proof.
intros G W D(B&Gap&Floor&Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[now rewrite D|unfold Yl;rewrite W;exact Val]].
Qed.
Lemma Ycvq {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:mapped s ->Yph s bo limit fields ->QJ.entry_call s(YPn k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yph t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Ent Run.
destruct(YctM k s t args pc ls sh ret limit(YctN limit(memory s))M Ent Floor ltac:(auto)ltac:(intros a L;reflexivity)Run)as(New&W).
split;[rewrite(YctO k _ _ _ _ _ _ _(proj1 M)Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yl;rewrite W;[exact Val|destruct Floor as(h&Ptr&Lo&Hi);rewrite Yo by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma Ycvr {F}(s t:state 64 F)bo limit fields off e v:Yph s bo limit fields ->eval s e=Some(ValWord v) ->off<88 -> (forall k x,List.In(k,x)fields ->k<>off) ->evaluate(Store(YfH(strlit "bo")off)e,s)=(None,t) ->Yph t bo limit fields/\Yao t bo off v.
Proof.
intros(Bo&Gap&Floor&Fields)V Bound Away Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(YbQ _ _ _ _ _ _(YdJ _ _ _ _ Bo)V Run)as(Dom&At&W).
destruct(Ybm _ _ _ _ Run)as(_&G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[now rewrite D|]].
unfold Yl;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma Ycvs {F}(s t:state 64 F)bo limit fields off e:mapped s ->Yph s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->evaluate(Store(YfH(strlit "bo")off)e,s)=(None,t) ->Yph t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Bound Above Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(Ybm _ _ _ _ Run)as(_&G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold Yl;rewrite(Ys6 s t(YfH(strlit "bo")off)e(bo+n2w off)%w(w2n bo+off)M(YdJ _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite Yo by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End QeB.
Module Qid.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac QaT QaL Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qam Qbp Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaY3 Qcb Qiq Qbe Qam QbL QeB QiI Qme Qac.
Lemma Ycvt {F} k key args q(s sys:state 64 F):mapped s ->YXe(YPn k)=true ->let p:=DecCall key One(YPn k)args q in reached p s sysbody sys ->exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin)in QJ.entry_call s(YPn k)args pc ls sh/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\ reached p s q mid/\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in*;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One|- _=>destruct(YfD v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition Ycvu key off(q:prog 64):=Seq(Store(YfH(strlit "bo")off)(Var Local key))q.
Lemma Ycvv {F}k key args off q(s sys:state 64 F)bo limit fields:mapped s ->YXe(YPn k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->Yph s bo limit fields ->let body:=DecCall key One(YPn k)args(Ycvu key off q)in reached body s sysbody sys ->exists mid value,reached body s q mid/\reached q mid sysbody sys/\Yph mid bo limit fields/\Yao mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(Ycvt k key args(Ycvu key off q)s sys M Allow R)as(pc&ls&sh&value&fin&Ent&Call&At&Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yph st bo limit fields)by(exact(Ycvq k s fin args pc ls sh(ValWord value)bo limit fields M L Ent Call)).
destruct(Ycvn st sys(Store(YfH(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(mid&StoreRun&Next&Visit).
destruct(Ycvr st mid bo limit fields off(Var Local key)value Ls ltac:(apply YaT)Bound Apart StoreRun)as(Kept&Slot).
exists mid,value;split;[eapply reached_trans;[exact At|exact Visit]|auto].
Qed.
Definition Ycvw:=match YsO with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))))=>q|_=>Skip end.
Lemma Ycvx {F}(s sys:state 64 F)bo:mapped s ->Yph s bo(w2n bo+88)[(64,n2w 0)] ->reached YsO s sysbody sys ->exists q,reached YsO s Ycvw q/\reached Ycvw q sysbody sys/\Yph q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(Ycvv BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Init R)as(a&_&A&Ar&La&_).
destruct(Ycvv BlockAllocate(strlit "rcs")_ 32 _ a sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M A)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Ar)as(b&_&B&Br&Lb&_).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(Ycvv BlockList(strlit "logs")_ 40 Ycvw b sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&_&C&Cr&Lc&_).
exists c;split;[eapply reached_trans;[exact AB|exact C]|auto].
Qed.
End Qid.
Module Qjg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgy QaX Qad.
Import SourceSemantics.
Import Qac QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qax Qam Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaY3 Qiq QiI Qme Qac Qid Qb8 QeB QaT Qam Qad Qbe.
Definition req_args:list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition Ycvy:=match Ycvw with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma Ycvz {F}(s sys:state 64 F)bo:mapped s ->Yph s bo(w2n bo+88)[(64,n2w 0)] ->reached Ycvw s sysbody sys ->exists u arr,reached Ycvw s Ycvy u/\reached Ycvy u sysbody sys/\ w2n bo+88<=w2n arr/\Yph u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(Ycvt BlockAllocate(strlit "reqs")req_args(Ycvu(strlit "reqs")56 Ycvy)s sys M eq_refl R)as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(Ycvq BlockAllocate s fin req_args pc ls sh(ValWord value)bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs&Args&Look&NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YPn BlockAllocate)with(strlit "alloc")in Look;rewrite Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en fin(n2w 128) (ValWord value)(proj1 M)eq_refl Run)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
assert(End:w2n bo+88<=w2n value/\w2n value<=w2n Yy).
{ destruct L as(_&_& (base&Ptr&Bound) &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as<-;exact Bound. }
set(next:=Yab value(n2w 128))in*;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yph st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(Ycvn st sys(Store(YfH(strlit "bo")56)(Var Local(strlit "reqs")))Ycvy ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(u&Write&Next&Visit).
destruct(Ycvr st u bo _ _ 56(Var Local(strlit "reqs"))value Ls ltac:(apply YaT)ltac:(lia)ltac:(intros j x[E|[]];apply(f_equal fst)in E;cbn in E;lia)Write)as((Bo&Bound&Floor&Fields) &New).
exists u,value;split;[eapply reached_trans;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x[Pair|Old];[injection Pair as<- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma Ycw0 {F}(s sys:state 64 F)bo arr:mapped s ->Yph s bo(w2n arr+128)(req_fields arr) ->reached Ycvy s sysbody sys ->exists t,reached Ycvy s Yv1 t/\reached Yv1 t sysbody sys/\Yph t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(YfH(strlit "bo")80)(Var Local(strlit "ntx")))Yv1).
destruct(Ycvv BlockList(strlit "rls")_ 72 tail s sys bo _(req_fields arr)M eq_refl ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)L R)as(u&_&A&Rest&Lu&_).
destruct(Ycvn u sys(Store(YfH(strlit "bo")80)(Var Local(strlit "ntx")))Yv1 ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t&StoreRun&Next&Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(Ycvs u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)StoreRun).
Qed.
End Qjg.
Module Qix.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QbY QiI Qhf QaD Qcb.
Definition Ycw1 f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(YaF(YkY "bal_init")Ycw1)(functions guestAst)=true/\ checked_spine(YkY "bal_init")Ycw1 YsO=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycw2 {F}(s a b:state 64 F):code s=Yi ->reached YsO s Yv1 a ->reached YsO s Yv1 b ->a=b.
Proof. intros C A B;exact(Ycch _ _(proj1 builder_spine_checked)YsO s a b Yv1(proj2 builder_spine_checked)C eq_refl A B). Qed.
End Qix.
Module Qjj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX Qfl QiI Qfw QiM QbY Qar QBy Qtb Qb8 QeB.
Lemma Ycw3 {F}(s t:state 64 F)bo limit fields:mapped s ->YZ s ->Yph s bo limit fields ->evaluate(YPl,s)=(None,t) ->Yph t bo limit fields.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Fields)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ycte en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YT6 _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz&Dom&Word);split;[exact Sz|split;[change(memaddrs mid(bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qjj.
Module QaYl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM Qgn QaN Qdc QaI Qbe Qam QaGP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QaJ4 QaLC QaIO.
Import lemmas.
Lemma Ycw4 {F}(s t:state 64 F)pl payload off n out:Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "o_wd")off ->Ya s(strlit "nwd")n ->w2n pl+136<dimword 64 ->evaluate(Ybys,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(YcV _ _ _ _ _ _ Run)as(u&Write&Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(YbQ s u _ _ _ _(Ybg _ _ _ _ P)V Write)as(_&Word&_).
pose proof(proj1(Ybm _ _ _ _ Write))as L.
assert(Keep:Yc3Q 56(match Ybys with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply Yc3V;[lia|first[apply Yc3T|apply Yc3U]|]|apply Yc3R]. }
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_&_&Frame);rewrite Frame;[exact Word|left;rewrite Yo by lia;lia].
Qed.
Theorem Ycw5 {F}(s t:state 64 F)pl payload len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->evaluate(Yc9V,s)=(Some(panSem.Return out),t) ->exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows/\memory t(pl+n2w 56)%w=panSem.Word count/\ w2n payload<=w2n rows/\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(YcIz s t pl len bal wd out C P L B W Fit Run)as(_&_&Cnt&_).
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Next& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as<-.
rewrite C in Look;destruct(YcIy _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yc6j st z(bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia)Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall k x,k<>strlit "nwd" ->Ya s k x ->Ya b k x)by(intros k x Ne H;unfold b;apply Yat;[congruence|exact H]).
exists(payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(Ycw4 b last pl payload wd(n2w(w2n(bal-wd)%w/44))out(K(strlit "pl")_ ltac:(discriminate)P)(K(strlit "p")_ ltac:(discriminate)Buf)(K(strlit "o_wd")_ ltac:(discriminate)W)ltac:(unfold b;apply YaT)Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound(w2n bal-w2n wd)44(w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le(w2n bal-w2n wd)44 ltac:(lia));lia.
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
Import QN QT QU QaM Qgn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJ4 QaJ3.
Import lemmas.
Import QaGQ QJ Qae Qad QQ QaYl.
Definition Ycw6(mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\w2n base<=w2n rows/\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem Ycw7 {F}(s t:state 64 F)pl hp base lo wd bal len out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(Ybyv,s)=(Some(panSem.Return out),t) ->Ycw6(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(Yc9U s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Yc9W b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
unfold Ycw6;rewrite<-Mem;apply(Ycw5 u last pl base len bal wd out C).
all:first[exact(Inherit(strlit "pl")pl ltac:(discriminate)P)|exact(Inherit(strlit "p")base ltac:(discriminate)Base)|exact(Inherit(strlit "len")len ltac:(discriminate)L)|exact(Inherit(strlit "o_bal")bal ltac:(discriminate)B)|exact(Inherit(strlit "o_wd")wd ltac:(discriminate)W)|assumption].
Qed.
End QaYm.
Module QaYn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qax QaM Qgn QaN Qbe Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1 QJ QaJ6 QaD QQ QaLA Qae Qad Q0F QG.
Import lemmas.
Import QaLF QaLG QaLH QaYm.
Lemma Ycw8 {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Yc9e s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(Yc9e,s)=(Some(panSem.Return out),t) ->Ycw6(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(YaE YcJ4 _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YOM s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcV _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcV _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybm _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybm _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
apply(Ycw7 z t pl hp base lo wd bal len out(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap NoWrap Run).
Qed.
Definition Ycw9 keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->YcJ6 s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->Ycw6(memory t)pl base len.
Lemma YcwA:Ycw9 Yc9c Yc9d.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(YcJ7 s Yc9c Vars)as Ready.
destruct(YcIu start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Ycw8 start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap NoWrap Run);apply T,Ready;cbn;auto.
Qed.
Lemma YcwB keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->Ycw9(key::keys)p ->Ycw9 keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yxx _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcJ6 b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaT|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaT|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap NoWrap New Tail).
Qed.
Theorem YcwC:Ycw9[]YcJB.
Proof.
do 4(apply YcwB;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(YcwA F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn[Yc9c List.In]in*;tauto.
Qed.
Import QaLF QaLG QeA.
Lemma YcwD a e p:Ycw9[]p ->Ycw9[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(YcV _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybm _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap NoWrap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma YcwE:Ycw9[]YcJH.
Proof. apply YcwD,YcwD,YcwC. Qed.
Theorem YcwF {F}(start s t:state 64 F)hp scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcJE s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YcJE,s)=(Some(panSem.Return out),t) ->Ycw6(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(YaE YcJF YcJG _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YOM s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcJG s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybc _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(Yaod _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yab hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcJH b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(YcwE F start b last top scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaT|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End QaYn.
Module QaYo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaM Qgn QaN Qdc QaI Qbe Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLH QaLI QaGX QJP Qac Qa2 ProtectedGlobal.
Import GasLimit.
Import QaLJ QaGr QgV QaYn QaYm.
Theorem YcwG {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YQD s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->extra.OPT_MMAP(eval s)Y8A=Some[ValWord raw;ValWord n] ->evaluate(YQD,s)=(Some(panSem.Return ret),t) ->Ycw6(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YrI _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJM _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y3b pl)+32=w2n pl)by(apply YcJL;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(YcwF start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(YcJJ start entry z pl(Y3b pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcV _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybg inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbQ inst u _(loc "pl")si pl Dest(YaT _ _ _)Put)as(_&W&Rest).
destruct(Ybm _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbN(strlit "ssz_offs")_(YbK(strlit "ssz_offs")6)YcJE eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start YbzD u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply Yo;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(Yc0O F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows&count&X&Y&Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows/\memory last(pl+n2w 56)%w=panSem.Word count/\w2n raw<=w2n rows/\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End QaYo.
Module QaYp.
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
Import QN QT QU Qaa QaM Qdc Qbe QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn QaHA Qac Qad Qae QaGY Qaa QgV QsC.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qah Qke QTX Qad QaJ9 QaVu QaGX QaM Qcx QaGZ Qgn QaHA Qac.
Local Opaque guestAst evaluate_decls.
Import QaYo.
Definition YcwH(mem:word 64->word_lab 64) (pl:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\ sourceBase<=w2n rows/\w2n rows+44*w2n count<=w2n pl.
Theorem YcwI input start final base scratch:mapped start ->Yc9k input start final base scratch ->sourceBase<=w2n base<=w2n Yy ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in YcwH(memory final)(Yab si(n2w 96)).
Proof.
intros M(s&t&len&ret&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)BaseLo si.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yab si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Yc1P _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yxx _ _ _ _ V0)as(lo& ->).
destruct(Yc1P _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yxx _ _ _ _ V1)as(vh& ->).
destruct(Yc1P _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yxx _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(Yckr start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaT)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(Yhc _ _ _ _ YbzL _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&_).
destruct(YbzK b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaT)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Y8A=Some[ValWord raw;ValWord n]).
{ cbn[Y8A extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yo;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yn c pl)by(unfold Yn;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(YcwG start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(pose proof(w2n_lt pl);lia)Args Ec)as(rows&count&Ptr&Num&Low&End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yo;change(w2n Yy)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QaUm Qaw.
Theorem YcwJ input ctxt s0 k s t base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga s ->evaluate(Yga,s)=(None,t) ->Yn s base ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in YcwH(memory t)(Yab si(n2w 96)).
Proof.
intros D At Run H;destruct(Yc1a input ctxt s0 k s t D At Run)as(b&scratch&Hb&Bytes).
unfold Yn in H,Hb;rewrite H in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycgz(set_clock k s0)s M(Yac _ _ _ D)At)as(hp&fp&sp& (Hp&_) &Low&High&_).
rewrite H in Hp;injection Hp as<-.
exact(YcwI input(set_clock k s0)t base scratch M(proj2(Yc9l input(set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End QaYp.
Module Qgu.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac QaD Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qke QaHb Qah Qaw QaHg Qag QaZ QaUj QaUk QaHx QaS.
Local Opaque guestAst evaluate_decls.
Import QaUl QaHe QaUo Qcr Qan Qar QaUt Qks Qag QaD QaVF QaV9 QaVG QaVH Qbg Qd1 QaHE QaYp.
Lemma YcwK m1 m2 pl:YcwH m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->YcwH m2 pl.
Proof. intros(rows&count&Ptr&Num&Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QaVk QlG.
Definition Yif {F}(start:state 64 F)(si:word 64) :=forall ws,Yn(YcJ start)ws ->w2n ws+640<=w2n si.
Theorem YcwL input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yga d ->evaluate(Yga,d)=(None,c) ->reached YnX c p u ->Yea p=true ->exists si pl fin key b,Yif start si/\reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwH(memory b)pl/\Yci2 b pl fin/\YZ b/\Yb6 b Yc1 Yc0 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciL input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(YciS c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ycgp h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3n input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Ych5 start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc3Z input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyH _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(Ycii _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(Yckk start d Yga M Base(YHh _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yn in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwJ input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwK(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yo by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yci3 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaI in*;rewrite Gb;exact AtArena|split;[unfold Yb6 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFN start d Yga M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Yga,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yai _ _(proj1 mpt_scratch_checks)YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(YchI input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(YchI input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
Qed.
End Qgu.
Module QaYq.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qdo QmM.
Import Qhl Qgv QjA Qj7 Qab QaS.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD QeK Qag Qfl QxW Qdi QGC Qbl QGP QGQ QGV QfA QaM Qcr.
Import Qdh Qfc Qa7 Qac QaS Qdn QzP QAv Qak QaA QaW5 Qhe Qdo Qe8 QGt QaW9 QgN.
Example state_init_checks_floor:YD7(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcwM {F}(s t:state 64 F)low rv:mapped s ->YaK low(globals s) ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return rv),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ block_factory_position root s s t rv(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YpP YI4 root s u YQj low(proj2 block_record_floor_checks) (proj1 M)state_init_checks_floor Floor At eq_refl)as(bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaE(Ymg(strlit "bs")80)YCo u last rv eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCo,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem YcwN {F}(s u:state 64 F)high:mapped s ->YaK high(globals s) ->reached YcQt s YeH u ->exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(YclJ(panLang.Call(Some(None,None))(strlit "state_init")YFR)YcRO s YeH u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(YclU z u(proj1(YI _ _ _ _ Init M))Rest)as<-.
destruct(YbM _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(YcwM(set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End QaYq.
Module QaYr.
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
Import QN QT QU Qaa QaM QJ QQ QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qah Qbp QaZ QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaV9 QaVG Qbg QaVp QaVo QaW7 QaW8 QaW9 Qa7 QaNG QaYp Qgu QaYq.
Theorem YcwO input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH u ->exists si pl(fin bs:word 64),Yif start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaK(w2n fin)(globals u) /\YcwH(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yea YeH=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(YciR HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YcwL input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(Yckn b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YrB v(w2n fin)Yc1 Yc0 out)by(unfold YrB;change(YrB b(w2n fin)Yc1 Yc0 out);unfold YrB;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Yckp v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(YclR h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
destruct(YclS db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(YcwN z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(YclT z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(YclU last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YcwK(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yo by lia;lia.
Qed.
End QaYr.
Module QaYs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbg QY QaW Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH QgD QaW Qbg Qfi Qhf QhO Qfm Qan QaX7 QaV9 QaX9 Qgr Qgu Qd1 QaYp QaYr.
Theorem YcwP input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr si pl key bs arr n,Yif start si/\reached QG.entry_call start Yyn h/\ reached Yyn h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcB h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YcwH(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yol h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTf input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(YcoO input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(YcwO input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycoa st sys pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqh st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(YcoW st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QaYs.
Module QaYt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP Qaa.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qt2 Qw6 QEs QaKr QaOb QaOa Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOl QaOZ QaKt QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTl QaTn Qfm QaOk QaOa QaOp QaTZ QfL QaTk QaUe.
Definition YcwQ(first second:word 64) :DescriptorPairCheck:= {|accept_pair:=fun _ p n=>p=first/\ n=second|}.
Definition YLe {F}(s:state 64 F)(slot first second:word 64):=memory s slot=Word first/\memory s(slot+n2w 8)%w=Word second.
Lemma YcwR {F}(s:state 64 F)slot h first second:YLe s slot first second<-> @Yhb(YcwQ first second)F s slot h 1.
Proof.
split.
- intros(P&N)j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first/\memory s(slot+n2w 8)%w=Word second/\first=first/\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p&n&P&N& -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma YcwS {F}(row st:state 64 F)key i slot first second:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->YLe row slot first second ->follows_route[binding_tail;seq_first]Yhm row indexed_set_call st ->YLe st slot first second.
Proof.
intros C Ix Key Low Room(P&N) (b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZd,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")key)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEI entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia)Run)as(width&Limit&_&G&Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite Yo by lia;lia);exact N.
Qed.
Theorem YcwT input ctxt s0 k hdr lower row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhm row ->YcWa row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yol row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YLe row slot first second ->evaluate(Yhm,row)=(None,t) ->lower<=clock t ->YLe t slot first second.
Proof.
intros D start Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcWG input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcWY input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb25 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykz;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(join_indexed_root_fields row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YLe st slot first second)by(apply(YcwS row st key(n2w i)slot first second(YJ _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
pose proof(tracked_positive_descriptor_setter(pair_check:=YcwQ first second)start lower M Base)as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h hdr slot 1 ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good(proj1(YcwR st slot h first second)Wst)ltac:(lia)Low Ord Order T Call Time)as(_&After).
exact(proj2(YcwR mid slot h first second)After).
Qed.
End QaYt.
Module QaYu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QQ QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QJP Qak Qae Qgv Qii QaSg QaSC.
Definition after_request_encoding:=match YLA with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YcwU {F}(s t:state 64 F) (hdr:word 64)ret:mapped s ->YaK(w2n hdr)(globals s) ->evaluate(YLA,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YLA s after_request_encoding u/\ evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\ FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\ Yn u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yy/\YcdA u base n(w2n top) /\ (forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ (forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(YrI _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yceg en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a B;apply Older;lia.
Qed.
End QaYu.
Module QaYv.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIk.
Import Parameters.
Import QaT9 QaTV QaTU QaSn Qcr QQc ProtectedGlobal Qac Qar QJ.
Import QaTX QaOP.
Definition YcwV {F}(s t:state 64 F) (hdr:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem YcwW {F}(s t:state 64 F)h hp hdr live kinds node ret:mapped s ->YZ s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->Yb6 s Yc1 Yc0 YG ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(YcfG s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)as(fr&head&post&next&At&Loop&Stack&Frames&Grow&PH&DH&AH&Older&Exit).
pose proof(Ycfd head post h next hdr fr[fr]live kinds(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(Ycfb s head _(proj1 M)At Lay)Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_&_&_&_&_&_&Room&_);lia.
Qed.
Theorem YcwX {F}root(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start(Yh guestFn_node_rlp)s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M Low(Runtime&Arena)At Pool Typed In Nd E.
destruct(YcVy root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
pose proof Pool as(_&_&_&Hp&_);destruct(Runtime s hp At Hp)as(Cap&Lay).
destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:YcwV en z hdr).
{ apply(YcwW en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End QaYv.
Module QaYw.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QCq QCB Qan Qdb QaY Qad QaIk.
Import list.
Import QaSO Qae QaA.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QCq QCB Qan Qdb QaY Qad QaIk.
Import Qcr QXo QaM ProtectedGlobal QUA QaA.
Definition header_keccak_args:list(exp 64):=[Yj8(strlit "pl")64;Yj8(strlit "pl")72;loc "bh"].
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QCq QCB Qan Qdb QaY Qad QaIk QaSh Qcr Qae QaYv QaXE QaSP.
Theorem YcwY {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YLm s YQ6 YTu ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcdA s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\YcwV s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by lia.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(YceF entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem YcwZ {F}(s t:state 64 F)hdr dst ret:mapped s ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit E.
destruct(YaE(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yig _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Yj8(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbM _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Yj8(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Yj8(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yg4 s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(YbnI s u(Yj8(strlit "pl")64)(Yj8(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem Ycwa {F}(s t:state 64 F)base hp n rh bh hdr ret:mapped s ->YLm s YQ6 YTu ->Yb6 s Yc1 Yc0 YG ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->YcdA s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(YaE(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(YcwY s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G&Tu).
pose proof(Yig _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb6 u Yc1 Yc0 YG)by(unfold Yb6;rewrite G;exact Layout).
pose proof(YcwZ u t hdr bh ret(YI _ _ _ _ Hash M)LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End QaYw.
Module QaYx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL QY Qw6 QaKr.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdO QaOp QaPG Qai.
Import QhO Qaw Qah QaM QaTZ Qfm QaRw Qzz QcW QaYt QaTo QaUe.
Theorem Ycwb input ctxt s0 k head t hdr mark lower arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ytk head ->YcWa head hdr mark ->indexed_root_fields head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->Yol head arr mark n ->n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->Yya start hdr arr) ->w2n hdr<=w2n mark ->YLe head slot first second ->w2n slot+16<=w2n mark ->Yya start hdr slot ->evaluate(Ytk,head)=(None,t) ->lower<=clock t ->YLe t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YccY start mark hdr lower M(Yac _ _ _ D)Low Prior Saved)as Writes.
pose proof(descriptor_rows_via_setter input ctxt s0 k hdr lower D(positive_descriptor_setter start lower M(Yac _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached Ytk head Ytk s ->YcWa s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yol s arr mark n ->YLe s slot first second ->evaluate(Ytk,s)=(None,t) ->YLe t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhm,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfF Yhm eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(Ycej input ctxt s0 k(dec_clock s)hdr arr D M(Yac _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct(Ycej input ctxt s0 k(dec_clock s)hdr arr D M(Yac _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))as(key&K&Safe).
destruct(Ycej input ctxt s0 k(dec_clock s)hdr slot D M(Yac _ _ _ D)Row(proj1(proj2 Tree))SlotOrder)as(key' &K' &Safe');rewrite K in K';injection K' as<-.
pose proof(YcwT input ctxt s0 k hdr lower(dec_clock s)u mark arr n(w2n ix)key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph&Tab&Hm);pose proof(YcXG input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhm eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhm eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv Typed0 Arr Count V Initial Loop).
Qed.
End QaYx.
Module QaYy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qam.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qan Qcr QaP Qaa Qnj QaI Qgb.
Import QaX QAn QaN Qax QcH Qan Qam QQ QbL QaY QfL QaT.
Import SourceSemantics.
Import QfL QaD.
Local Opaque guestAst Yi evaluate.
Import QaOL QQc Qzz.
Import QXo QaM ProtectedGlobal QaY QaI.
Definition publish_root_digest:=match YcVs with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Import Qbw Qae Qax QaOM QaN QaOO QJP Qoa Q1e.
Import QaSn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Definition allocate_root_digest:=match YcVs with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import QaYv QaTX.
Theorem Ycwc {F}(s t:state 64 F)hdr node dst len ret:code s=Yi ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(Yig _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbQ u v _(Var Local(strlit "h"))_ dst(Ybg u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybm _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yml v t _ _ _ Dv Done)as[-> ->].
intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(YbnI s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
Theorem Ycwd {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yi ->Yb6 s Yc1 Yc0 YG ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdX(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yn s p)in Gp;unfold Yn in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb6 en Yc1 Yc0 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc1));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc0));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ycwc en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite(K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.
Theorem Ycwe {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start YcVs s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->YcB s hdr ->evaluate(YcVs,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(YrI _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YcwX root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(Ycfg root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yo;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(Ycwd after last hdr node next ptr len ret(YJ _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
End QaYy.
Module QaYz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj Qan QaP QeZ QHO.
Import Parameters.
Import Qnj QgE Qgb.
Import QaX QAn QcH Qan QQ QbL QfL QaT.
Import SourceSemantics.
Import QeZ QHO QfL QaD.
Local Opaque guestAst Yi evaluate.
Import QaOB QQc QBz Qdm Qom QaA QaOR Qak.
Import QJP QaTX QaOL QaSn QaYy QaYv QaTY.
Theorem Ycwf {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start(Yh guestFn_node_hash)s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->YcB s hdr ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yxc s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVs en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(YcwV en last hdr);apply(Ycwe root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Definition Ycwg {F}(s t:state 64 F)(hdr dst:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr -> (w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem Ycwh {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start nonempty_root_hash s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->YcB s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycwg s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(YrI _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:YcwV en z hdr).
{ exact(Ycwf root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaE copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Yml u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
pose proof(QeZ.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem Ycwi {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->Ycff origin start ->reached origin start(Yh guestFn_mpt_root)s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->YcB s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycwg s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit T E.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFu s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ym8 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(Ycwh origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.
Theorem Ycwj {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->Ycff origin start ->reached origin start index_root_tail s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->YcB s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycwg s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
destruct(YaE(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YbM _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(Ykz _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(Ycwi origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(YaE(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVq(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Yml released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QaYz.
Module QaZ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj Qan QaP QuI Qaa QaS.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QY QuI QaS QaKp QaKr QcH Qan QQ QbL Qaw QfL QaT Qah Qac.
Import SourceSemantics.
Import QfL.
Local Opaque guestAst Yi evaluate.
Import QBz Qzz Qoa Q1e QaOR QaKr QJP Qak QaRw QaOp QUt QaKp Qae QuI Qeb.
Import QaTZ Qai Qgv QaYt QaYx QaYz QaTa QhW QhO QaTj QaUf.
Theorem Ycwk input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y5I s initial arr n ->(0<n ->Yya start hdr arr) ->Yya start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n initial ->YLe s slot first second ->YaK(w2n hdr)(globals s) ->YcB s hdr ->Ya s(strlit "out")dst -> (w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YLe t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YrI _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOv Look)as ->.
destruct(Yml(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YrI _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcI6 start u M B(reached_trans _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcB u hdr).
{ apply(Yqh s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Ytk index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytk,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfF Ytk eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcWa head hdr mark).
{ split;[exact(YcKA u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s Ytk head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YccZ input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi&Arr0&N0&Bound&Size&V0).
unfold Yn in Hi;rewrite Hp in Hi;injection Hi as<-.
assert(Call:Y5I s mark arr n)by(unfold Y5I;auto 8).
destruct(Ycg4 s head mark arr n Call Keys Old)as(Ah&Nh&Vh).
assert(Phead:YLe head slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yo by(pose proof(w2n_lt mark);lia));lia. }
pose proof(Ycwb input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv(empty_index_root_fields head mark Owned)Ah Nh Vh Bound Size Order Low Phead ltac:(lia)SlotOrder Loop Clk)as Ppost.
pose proof(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:YcB post mark)by(apply(Yqh post post hdr mark Tpost Low);auto).
assert(EndFrame:Ycwg post final mark dst).
{ apply(Ycwj index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Ycfn start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybf(strlit "out")Ytk eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybf(strlit "mark")Ytk eq_refl head post None Loop Logic.I);exact Mark. }
change(YLe final slot first second);destruct Ppost as(P1&P2);split;rewrite EndFrame;try assumption;try(rewrite Yo by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem Ycwl input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y5I s initial arr n ->(0<n ->Yya start hdr arr) ->Yya start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YLe s slot first second ->YaK(w2n hdr)(globals s) ->YcB s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YLe t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark&Hp&Low&Cap).
destruct Call as(Initial&Rest);unfold Yn in Initial,Hp;rewrite Hp in Initial;injection Initial as<-.
eapply(Ycwk input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End QaZ0.
Module QaZ1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QcH Qan QQ QbL QaY QaT Qah.
Import SourceSemantics.
Import QUA QaD.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qdm QaA Qai Qak Qae QaRx Qib QhL Qgv QhO QaTa QhW Qfm QaZ0 QaYt QaUf.
Theorem Ycwm input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaK(w2n hdr)(globals pre) ->YcB pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->Yn pre mark ->eval pre(Yj8(strlit "pl")32)=Some(ValWord arr) ->eval pre(Yj8(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->Yya start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yol pre arr mark n ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yya start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YLe pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre YxK b/\ evaluate(YxK,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaK(w2n hdr)(globals b) /\locals b=locals pre/\YcB b hdr/\YLe b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")YcV5)YxK pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre YxK b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yig _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Yccb pre b YcV5(w2n hdr)C Floor Call)|]]]].
split;[exact(Yig _ _ _ _ Call)|].
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Yj8(strlit "pl")32;Yj8(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y5I entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Ycfo input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(Ycwl input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QaZ1.
Module QaZ2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan QaP Qaa QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QY QaS QcH Qan QQ QbL QaT Qah Qac.
Import SourceSemantics.
Import QUA QaD.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qdm QaA Qai Qak QaRx QhL Qgv Qii QhO QhW QaTg QaYt QaZ0.
Theorem Ycwn input ctxt s0 k s t hdr wd(n:N)ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YxK s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->YcB s hdr ->eval s(Yj8(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yya start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YLe s slot first second ->evaluate(YxK,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached YxK s YLA u/\evaluate(YLA,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\YLe u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycg5 s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)as(base&top&b&last&Hit&Phase&Arr&Nn&Wb&Hp&Before&Range&Limit&Prefix&Old&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")args)YLA b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached YxK s YLA u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Yxf _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaK(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Yccb b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y5I entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(Ycg3 b base top n Prefix);[destruct Tab as(bs&tab&_&_&L&Lo&Hi&_);lia|exact Limit]. }
assert(Pb:YLe b slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yo by(pose proof(w2n_lt hdr);lia));lia. }
eapply(Ycwl input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields(fun _=>or_introl Before)SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaZ2.
Module QaZ3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QcH Qan QQ QbL QaT Qah Qac.
Import SourceSemantics.
Import QaD.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QaA Qai QhL Qgv Qii QaSd QhO QaTa QhW.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y5I entry mark arr n ->(0<n ->Yya start hdr arr) ->matched_builder_result entry hdr lower.
Import QaUh QaSd QaZ2 QaYt QhO.
Theorem Ycwo input ctxt s0 k s t hdr wd ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YxK s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->YcB s hdr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yya start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YLe s slot first second ->evaluate(YxK,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached YxK s YLA u/\evaluate(YLA,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\YLe u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yced s t hdr wd ret Ms Floor W E)as(base&top&count&b&last&Hit&Phase&Read&Arr&Nn&Wb&Hp&Range&Limit&_).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")args)YLA b last ret eq_refl Phase)as(u&Call&Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "slice_arr")base/\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(Ycgi entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(Ycwn input ctxt s0 k s t hdr wd(w2n count)ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QaZ3.
Module QaZ4.
Import QaV Qai Qaa Qii.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qaa QcH Qef Qac QhB Qip Qhf QiG Qie QiJ QiB Qij QiK QhO QhW Qfm QgX Qib Qan QaZ1 QaYt QaM QU QaZ3.
Theorem Ycwp input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcB en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yol en arr hdr n ->YLe en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->Yya start hdr slot ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists pre b last,reached Ygo en indexed_transactions pre/\reached indexed_transactions pre YLA b/\evaluate(YLA,b)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals b) /\YLe b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V(Row0&Num0)SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcUc start en M(Yac _ _ _ D)Site)as Layout.
destruct(Ycdz en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcUZ en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(Yce0 p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(Yccj en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(Ycdy en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&B).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(Ycei en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
destruct(Ycg8 pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:Yol pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YmO in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yo;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg1 hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaP _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:YLe pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite Yo by(pose proof(w2n_lt hdr);lia));lia. }
destruct(Ycwm input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(Ycwo input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))as(u&last' &More&Finish&Fl&Pu).
exists pre,u,last';split;[exact To|split;[exact(reached_trans _ _ _ _ _ _ Path More)|auto]].
Qed.
End QaZ4.
Module QaZ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa QcH Qef Qac Qaj Qan Qie Qai QaSh QaXB QaXC QaXD QaXG Qhf QfA QaM QhO Qfm QaYt QaYu QaYw QaZ4.
Theorem Ycwq input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcB en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yol en arr hdr n ->YLe en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->Yya start hdr slot ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->YLe fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Ycwp input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)as(pre&b&lastb&To&Hit&Phase&Fb&After).
pose proof(reached_trans _ _ _ _ _ _ To Hit)as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(YcwU b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)as(base&hp&m&u&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&_&Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ Hit HitU)as PU.
pose proof(Ycoj pre u(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(Ycor true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(Ycor false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
pose proof(Ycwa u lastu base hp m rh bh hdr ret(path_mapped _ _ _ _ M Us) (Ycof start u M(Yac _ _ _ D)Us)(Ycog start u M(Yac _ _ _ D)Us)Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix ltac:(lia)U)as Out.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YWj Ycoh Ycci Closed Ygo Spine en u after_request_encoding(proj1 Me) (reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(Ysl _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yx in Data;injection Data as Mem G.
destruct After as(P&N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite Yo by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End QaZ5.
Module QaZ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qaj QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QgD Qac Qaj Qhf QaV9 Qa7 QcZ Qay Qgt QaX QeE Qbo Qcx.
Definition Ycwr:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition Ycws(p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:unique_route Ycwr Ycws YeH Yyn/\ spine_check Ycwr Ycws Ycws YeH=true/\ Qaj.Ymw no_reads(before_mark Ycws YeH)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycwt input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyn h ->exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yn h hp/\ w2n(YD bs)+64<=w2n hp/\YsG h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct header_scan_checked as(U&Check&Read).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Yclh input ctxt s0 k st D Origin)as(bs&hp&G&H&Bound&Layout).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Ygp _(@YhH _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact Bound|]]].
apply(Yclg st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaZ6.
Module QaZ7.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ Qgy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qdh QcH QgD Qg5 Qef Qbp Qac Qak QeV Qhf QhO Qan QaJ QiL Qcv Qgu QaYs QaZ5 QaYp QaZ6 Qgt Qay.
Theorem Ycwu input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists h hdr ret fin si pl bs,Yif start si/\reached QG.entry_call start Yyn h/\ let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\ YaK(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\YcB out hdr/\memory out si=Word pl/\YcwH(memory out)pl/\w2n(YD bs)+64<=w2n hdr/\YsG out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcwP input ctxt s0 k sys D Root)as(h&hp&si&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(Ycwt input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yn in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 header_excludes_system)Ygo(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Ygo,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start Ygo entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(Yay _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:Yya start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(Ycwq input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(Ycou entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(Ygo,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs|].
split;[exact(Ycot input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(YcwK(memory h)(memory fin)pl Slice);intros off[->| ->];apply Keep;rewrite Yo;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(Yclg h _ bs Layout).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros a Lo Top;apply Keep;lia.
Qed.
End QaZ7.
Module QaZ8.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qdh QcH Qg5 Qac Qhf Qan Qar QiT QiU Qho QaD Qgr QaZ7 Qgu QaYp.
Definition Ycwv {F}(s:state 64 F)(si pl:word 64) :=memory s si=Word pl/\YcwH(memory s)pl.
Lemma Ycww {F}(s t:state 64 F)si pl(hi:word 64):Ycwv s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi -> (forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->Ycwv t si pl.
Proof.
intros(Obj&Slice)Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(YcwK(memory s)(memory t)pl Slice);intros off[->| ->];apply Keep;rewrite Yo;pose proof(w2n_lt hi);lia.
Qed.
Import Qgt Qay.
Theorem Ycwx input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists s hdr si pl bs,reached QG.entry_call start Yny s/\reached Yny s(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ s/\YaK(w2n hdr)(globals s) /\YcB s hdr/\Ya s(strlit "si")si/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yif start si/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\Ycwv s si pl/\w2n(YD bs)+64<=w2n hdr/\YsG s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycwu input ctxt s0 k sys lower D Sys Cut Prior Saved)as(h&hdr&ret&fin&si&pl&bs&Digit&Bind&At&End&Si&Front&Gap&PlHi&BsHi&Floor&Bs&Tab&Obj&Slice&KeyEnd&Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yp6)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(YcoY panLang.Skip Yp6 out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ycr1 start out sys hdr lower M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(Ycr4 start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yai _ _(proj1 block_pointer_after_init)Yny last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(Ycww out last si pl hdr(conj Obj Slice)Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(Yclg out last bs Group).
+rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QaZ8.
Module QaZ9.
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
Import QT QN Qae QaD QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QlY Qav Qc7 ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbp QG Qd1 QlG Qeq Qa7.
Example validation_before_workspace_exclusion:List.forallb(YaF(YkY "validate_header")Ydx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycwy {F} a b(s u:state 64 F)p:code s=Yi ->YkY "validate_header" (Seq a b)=false ->excludes_site(YkY "validate_header")Ydx a=true ->YkY "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem Ycwz {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->YkY "validate_header" p=true ->reached QG.entry_call start p u ->exists ws,Yn(YcJ start)ws/\FLOOKUP(globals u)Yib=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ycwy YgB _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(Ycwy Ynl _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ycwy YnR _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Ycwy mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Ycwy YD5 _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybf7 after_workspace)e p u)in T5.
destruct(Ycwy Ybf7 _ e u p(proj1 Me)eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y05,a)=(None,e))by(unfold Y05;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbfB _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yib=Some(ValWord(n2w 0))).
{ rewrite(YbfC Y05 _ _(proj1 Ma)eq_refl Before),(YbfC YgB entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybf9 e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QaZ9.
Module QaZA.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdm Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcH Qbp Qac Qak QeV Qhf Qan QaD Qgr QiR Qim QaA QlG QaZ8 QaZ9 QaY2 Qgt Qay.
Theorem Ycx0 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists out hdr si pl bs,reached QG.entry_call start YoD out/\reached YoD out(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals out) /\YcB out hdr/\Ya out(strlit "si")si/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\Ycwv out si pl/\w2n(YD bs)+64<=w2n hdr/\YsG out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycwx input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T&Si&B&Digit&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycwz start s Yny M(Yac _ _ _ D) (YHh _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrH start s M(Yac _ _ _ D)Visit)as Sc.
change(reached(Seq YIV YoD)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YIV _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIV,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxR,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxR en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Normal)]]. }
assert(Writes:YcrC en ws)by(exact(YctE start en ws M At W)).
destruct(YcrD en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(YcrE en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(YxR,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
*apply(Ycww s(set_locals(locals s)mid)si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
*apply(Yclg s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End QaZA.
Module QaZB.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbx Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcH Qac Qhf Qan QaJ QaD QiM Qh9 Qia Qbo Qcx QeE Qbx Qag Qda Qdb QaZ8 QaZA Qgr Qgt Qay.
Theorem Ycx1 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists t hdr si pl bs,reached QG.entry_call start Yzw t/\reached Yzw t(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals t) /\YcB t hdr/\Ya t(strlit "si")si/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\Ycwv t si pl/\w2n(YD bs)+64<=w2n hdr/\YsG t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycx0 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Site&Next& (floor&Ptr&Low&High) &Table&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctI start s lower M(Yac _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YctG _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdH _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y45)YoD s Yzw t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavH,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y45(YkY "execute_block")YavG Yzw)by(exact(proj2(proj2 U))).
rewrite(Ym5 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(YavE _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(YkY "execute_block")YoD,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(YcpW s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Ypr _(YsV _)_(YbJj _) (before_mark(YkY "execute_block")YoD)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqh s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold Ya;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+apply(Ycww s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+apply(Yclg s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End QaZB.
Module Qfz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QZ.
Open Scope N_scope.
Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=Ya s(strlit "pl")pl/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl/\w2n pl+64<=w2n bs/\ sourceBase<=w2n rows/\w2n rows+44*w2n n<=w2n bs/\Yl s pl 48=panSem.Word rows/\Yl s pl 56=panSem.Word n.
End Qfz.
Module QaZC.
Import Qab Qbe Qdc Qai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QY Qgy QbH QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH Qbp Qak Qhf QaD QbY QeV QaZB QaZ8 Qdb Qef Qfz Qcb QaM QZ.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:Ya entry(strlit "si")si ->Ycwv entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached Yi8 entry(Yh guestFn_process_unchecked_system_transaction)sys ->exists s rows n,reached Yi8 entry Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\ Yj s=Yj entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YMJ _ _ _ _ Read)as(x&X&W);unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaT]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qgt Qay.
Theorem Ycx2 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists s hdr pl rows n bs,reached QG.entry_call start Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals s) /\YcB s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YD bs)+64<=w2n hdr/\YsG s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycx1 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq Yo6 YavJ)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yi8 entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(YsG(Yj out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaK(w2n hdr)(globals(Yj out)));rewrite Eq;exact Floor.
+change(YcB(Yj out)hdr);rewrite Eq;exact T.
- pose proof(YaU _ _(proj1 header_excludes_system)YavJ _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaZC.
Module Qi9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import QaT Qaa Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qam Qaa Qbp.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX Qcb Qiq QiI Qfz QaY3 QaP QhF QaN Qdz.
Lemma Ycx3 {F}(s t:state 64 F)pl rows n bs:withdrawal_inputs s pl rows n bs ->FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,w2n a+8<=w2n bs ->memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros(P&B&Lo&Hi&R&N&X&Y)L G W;split;[unfold Ya;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold Yl in*;rewrite !W by(rewrite Yo;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition Ycx4 {F}(s t:state 64 F)(hdr:word 64):=FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\ FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma Ycx5 {F}(s u t:state 64 F)hdr:Ycx4 s u hdr ->Ycx4 u t hdr ->Ycx4 s t hdr.
Proof. intros(P&B&M)(Q&C&N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition Ycx6(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YJL s hdr bo ->reached p s sysbody sys ->exists t,reached p s Yv1 t/\reached Yv1 t sysbody sys/\YJL t hdr bo/\Ycx4 s t hdr.
Lemma Ycx7:Ycx6 Yv1.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma Ycx8 off value q:off<88 ->Ycx6 q ->Ycx6(Seq(Store(YfH(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system) (Store(YfH(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(YctQ _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(YI _ _ _ _ E M)as Map;set(after:=st)in*end.
assert(Wt:Ycx4 s after hdr).
{ destruct Layout as(Bo&Low& (hp&H&End&Cap) &Tab);destruct(Ybm _ _ _ _ Run)as(L&G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(Ys6 s after(YfH(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdJ _ _ _ _ Bo));[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Ycx5 _ _ _ _ Wt Last)))].
Qed.
Lemma Ycx9 k key sh args q:YXe(YPn k)=true ->key<>strlit "pl" ->Ycx6 q ->Ycx6(DecCall key sh(YPn k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaU _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(YctP k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YI _ _ _ _ E M)as Map;pose proof(YctO k _ _ _ _ _ _ _(proj1 M)C E)as G;destruct(YctM k _ _ _ _ _ _ _(w2n bo+88)(YctN(w2n bo+88)(memory s))M C(proj1(proj2(proj2 Layout)))ltac:(auto)ltac:(intros a A;reflexivity)E)as(_&Mem)end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in*end.
assert(Wt:Ycx4 s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Ycx5 _ _ _ _ Wt Last)))].
Qed.
Theorem YcxA:Ycx6 YsO.
Proof. repeat first[apply Ycx7|apply Ycx8;[vm_compute;reflexivity|]|apply(Ycx9 BlockAllocate);[reflexivity|discriminate|]|apply(Ycx9 BlockList);[reflexivity|discriminate|]]. Qed.
End Qi9.
Module QaZD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qcb QaXK QTL QaRW Qar Qcr Qfz Qab Qdb Qi9.
Lemma YcxB {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->evaluate(YtK,s)=(None,a) ->evaluate(Yqv,a)=(None,t) ->Ycx4 s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YI _ _ _ _ Alloc M)as Ma.
destruct(Ytr s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(Ycba s a(strlit "bo")88(proj1 M)Alloc)as Mem.
assert(La:locals a=locals s)by exact(YavE _ _ _ _ _ Alloc).
destruct(YbM _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y7s a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body)as(Globals&Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma YcxC {F}(s a t:state 64 F)pl rows n bs hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n bs<=w2n hp ->withdrawal_inputs s pl rows n bs ->evaluate(YtK,s)=(None,a) ->evaluate(Yqv,a)=(None,t) ->withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(YcxB s a t bs hp fp sp M P O Low Alloc Clear)as(Pl&Bs&Keep).
exact(Ycx3 s t pl rows n bs W Pl Bs Keep).
Qed.
End QaZD.
Module Qjn.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy QbH QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QcH Qbp Qac Qhf QaJ Qar QbY QeV QaY5 Qcb Qci Qai QBy Qtb QaZC QaZD Qfz QGg Qaa Qad QaXK QaL.
Import alignment.
Import Qjd.
Import Qgt Qay.
Theorem YcxD input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists t hdr bo hp fp sp pl rows n bs,reached QG.entry_call start YsO t/\reached YsO t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaI t hp fp sp/\YbA hp fp sp/\YcB t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yao t bo 64(n2w 0) /\w2n(YD bs)+64<=w2n hdr/\YsG t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycx2 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&pl&rows&n&bs&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqv YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqv _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqv,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(YcxC _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(YcxB _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yl t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtK,s)=(None,?allocated),Clear:evaluate(Yqv,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(Ycth allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yao t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;lia).
apply Y5G;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:YsG t bs).
{ apply(Yclg s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qjn.
Module Qgd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX Qfl QiI Qfw QiM QbY Qar QBy Qtb Qb8 Qi9.
Import alignment.
Definition YUh {F}(s:state 64 F)(floor:N):=exists lo buf stop,floor<=w2n lo/\Yn s stop/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf builder_rows.
Lemma YcxE {F}(s t:state 64 F)floor:mapped s ->YZ s ->YaK floor(globals s) ->evaluate(YPl,s)=(None,t) ->YUh t floor/\exists lo,floor<=w2n lo/\Ycx4 s t lo.
Proof.
intros M(hp&fp&sp&P&O) (old&Ptr&End&Hi)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ycte en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&BufAl&Space&Buf&Tables&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YT6 _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End Qgd.
Module QaZE.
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
Import QN QT QU QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QGH QaY QaDD Qec Qlp QaA QeZ.
Definition YcxF source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem YcxG {F}(s t:state 64 F)blob len source length:mapped s ->Ya s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->evaluate((YcxF source length),s)=(None,t) ->w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdV s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yo;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YB0(YcxF source length)eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(Yig _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(Ybj3 _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ybhq en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(QeZ.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (source)length(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaZE.
Module QaZF.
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
Import QN QT QU QaD QQ Qbb Qax Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad Qae QaA QaZE QaD Qaa QJ QU.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition YcxH:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition YcxI:=match append_body with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition YcxJ:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(YcxF(loc "data")(loc "n"))YcxI).
Lemma YcxK {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem YcxL {F}(s t:state 64 F)hp len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->evaluate(append_body,s)=(Some(panSem.Return ret),t) ->exists(pub fin:state 64 F)(next:word 64),evaluate(YcxI,pub)=(Some(panSem.Return ret),fin) /\ memory t=memory fin/\globals t=globals fin/\globals pub=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs pub=memaddrs s/\be pub=be s/\ Ya pub(strlit "blob")hp/\Ya pub(strlit "n")len/\ w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yy/\ forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s YcxH=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(Ybg s _ _(n2w 8)Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[YcxH]YcxJ,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z size val(proj1 M)eq_refl Call)as(p&Ptr&Bound&Limit& -> &Mem&Gb)end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(Lb:locals b=locals s|+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp size)))in Gb.
destruct(YdA(StoreByte(loc "blob")(loc "type_byte"))_ _ _ _(fun a b w=>YcxK a b _ _ w)Payload)as(u&Tag&More).
destruct(YaE(YcxF(loc "data")(loc "n"))_ _ _ _ eq_refl More)as(pub&Copy&End).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YF4(loc "blob")(loc "type_byte")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&TagFrame).
assert(Bu:Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(YcxG u pub hp len(loc "data")(loc "n")(YI _ _ _ _ Tag Mb)Bu Nu Hi Copy)as(Small&Lp&Gp&CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply Yo;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(Yab hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(YI _ _ _ _ Copy(YI _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold Ya;rewrite Lp;exact Bu|split;[unfold Ya;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaZF.
Module QaZG.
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
Import Qam QN QT QU Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QaI QaZ Qa1 Qbe QaZF QaL QaT Qam Qab QZ.
Lemma YcxM {F}(s:state 64 F)bo off w:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo off w ->eval s(Ybb(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D&W);unfold Ybb;cbn[eval];rewrite(YdJ _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(Yl s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition YcxN(extra:bool):exp 64:=Op asm.Add([Ybb(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then[Const(n2w 8)]else[]).
Lemma YcxO {F}(s:state 64 F)bo base idx extra:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 56 base ->Ya s(strlit "k")idx ->let slot:=(base+idx*n2w 16)%w in eval s(YcxN extra)=Some(ValWord(if extra then(slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(YcxM _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc YcxN List.app eval extra.OPT_MMAP];rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YcxP {F}(s t:state 64 F)bo base idx blob bytes rv:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 56 base ->Yao s bo 64 idx ->Ya s(strlit "blob")blob ->Ya s(strlit "n")bytes ->let slot:=(base+idx*n2w 16)%w in(bo+n2w 56)%w<>slot ->evaluate(YcxI,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Writes& ->).
change(eval s(Ybb(strlit "bo")64)=Some v)in Read;rewrite(YcxM _ _ _ _ B Count)in Read;injection Read as<-.
set(b:=set_var(strlit "k")(ValWord idx)s)in*.
assert(Id:Ya b(strlit "k")idx)by apply YaT.
destruct(YcV _ _ _ _ _ _ Writes)as(u&S0&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(z&S8&More).
destruct(YcV _ _ _ _ _ _ More)as(last&SN&End).
destruct(Ybm _ _ _ _ S0)as(Lu&Gu);destruct(Ybm _ _ _ _ S8)as(Lz&Gz);destruct(Ybm _ _ _ _ SN)as(Lw&Gw).
assert(BlobB:Ya b(strlit "blob")blob)by(apply Yat;[discriminate|exact Blob]).
destruct(YbQ _ _ _(loc "blob")_ _(YcxO b bo base idx false B Array Id)BlobB S0)as(_&W0&F0).
assert(Au:Yao u bo 56 base).
{ destruct Array as(D&W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold Yl;rewrite F0 by exact Apart;exact W]. }
assert(Nu:Ya u(strlit "n")bytes)by(unfold Ya;rewrite Lu;apply Yat;[discriminate|exact Nn]).
destruct(YbQ _ _ _ _ _ _(YcxO u bo base idx true ltac:(rewrite Gu;exact B)Au ltac:(unfold Ya;rewrite Lu;exact Id)) (Ybg u _ _(n2w 1)Nu)S8)as(_&W8&F8).
destruct(YbQ _ _ _ _ _ _(YdJ z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (Ybg z _ _(n2w 1)ltac:(unfold Ya;rewrite Lz,Lu;exact Id))SN)as(_&Wn&Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End QaZG.
