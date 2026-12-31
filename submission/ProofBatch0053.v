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
Module QiL.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG QgU QaD QaXo QaY6.
Theorem Ycsr input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hdr,reached QG.entry_call start Yox out/\reached Yox out(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals out) /\Ycz out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycqu input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&out&hdr&ws&Root&W&Visit&Next&Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(Ycsq start en ws M Root W))]].
Qed.
End QiL.
Module Qiy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeS QaX Qas Qid QhV Qcj Qai QBf Qsu.
Theorem Ycss:YcqC YcpE Yox Yzg.
Proof. unfold YcpE;repeat first[apply YcqF|apply YcqD;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition Ycst(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f[panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem Ycsu {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yox s ->lower<=clock s ->Y7 s.
Proof. intros M B Prior Saved At Cut;eapply(Yld Ycst start s Yox lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qiy.
Module QiO.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qby Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh QcG Qac QgU QaJ QaD QiL Qiy QhV QhW Qbp Qcz QeA Qby Qgb Qag Qdd.
Theorem Ycsv input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr,reached QG.entry_call start Yzg t/\reached Yzg t(Yh guestFn_process_unchecked_system_transaction)sys/\YaK(w2n hdr)(globals t) /\Ycz t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycsr input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Site&Next& (floor&Ptr&Low&High) &Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycsu start s lower M(Yab _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycss _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdG _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&_);destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yql _(Ytj _)_(YbJE _) (before_mark(YkW "execute_block")Yox)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
apply(Yqe s t hdr hdr Table(N.le_refl _)).
- rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 Qgb.block_pointer_after_init) (before_mark(YkW "execute_block")Yox,s)(proj1 Ms)eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycp8 s last hp fp sp Ms P O Run);lia.
Qed.
End QiO.
Module QaY7.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ Qf1.
Import QhS QaEe Qms QaP QaDW QaDY QaS Qdd QnF.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition YO0 k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition Ycsw:=YqS Ybce(strlit "lst_new").
Lemma Ycsx {F} low:@Yta(YaK low)F Ycsw.
Proof. exact(@YDk _(Ytj low)F Ybce(strlit "lst_new") (Ybcf low)). Qed.
Lemma Ycsy {F}k(s t:state 64 F)args pc ls sh ret low frame:mapped s ->QJ.entry_call s(YO0 k)args pc ls sh ->YaK low(globals s) -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaK low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs&Args&L&Tick);rewrite(proj1 M)in L.
split.
- apply(Ycsx low(YO0 k)ltac:(destruct k;vm_compute;reflexivity)vs pc ls sh L(dec_clock s)t ret M Floor Run).
- destruct Floor as(hp&Heap&Lo&Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+rewrite(Ybn5 _ _ _ _(dec_clock s)t ret L(proj1 M)Run);exact Held.
+destruct(Ybj4 ListHeader s args pc ls sh(proj1 M)Call)as(-> &cap&Cap).
exact(Ybig(set_locals ls(dec_clock s))t hp cap ret frame(proj1 M)Heap Hi Cap Run Below Held).
+destruct(Ybj4 HashTableHeader s args pc ls sh(proj1 M)Call)as(-> &key&cap&Key&Cap).
exact(Ybiu(set_locals ls(dec_clock s))t hp key cap ret frame(proj1 M)Heap Hi Key Cap Run Below Held).
Qed.
End QaY7.
Module Qhw.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Q7U QWH Qa6 QaM Qgv QfC QtE QbJ Qdx Qf1.
Import QhS.
Import QaY7 QcG QaP QaS ProtectedGlobal Qa2.
Definition Ycsz(low:N) (m:Yxe):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low;holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition YJA {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaK(w2n bo+88)(globals s) /\Ycz s hdr.
Lemma Yct0 {F}k(s t:state 64 F)args pc ls sh ret:code s=Yi ->QJ.entry_call s(YO0 k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C(vs&_&L&_)Run key K;rewrite C in L.
refine(YbL key 4(YO0 k)_ vs pc ls sh L(set_locals ls(dec_clock s))t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma Yct1 {F} k(s t:state 64 F)args pc ls sh ret hdr bo:mapped s ->YJA s hdr bo ->QJ.entry_call s(YO0 k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YJA t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Call Run.
destruct(Ycsy k s t args pc ls sh ret(w2n bo+88) (Ycsz(w2n bo+88)(memory s))M Call Floor ltac:(auto)ltac:(intros a A;reflexivity)Run)as(Ft&Mem).
pose proof(Yct0 k s t args pc ls sh ret(proj1 M)Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(Yqe s t hdr hdr Tab(N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma Yct2 {F}(s t:state 64 F)hdr bo off value:mapped s ->YJA s hdr bo ->off<88 ->evaluate(Store(YfK(strlit "bo")off)value,s)=(None,t) ->YJA t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Off Run;destruct Floor as(hp&H&End&Cap).
pose proof(proj2(Ybl _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold YaK;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(Yqe s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(YsW s t(YfK(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdJ _ _ _ _ Bo));[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qhw.
Module Qiu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgj QbE QaX QG.
Import SourceSemantics.
Import QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qam Qbo.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeS QaX QaY7 Qhw Qb7 Qid.
Definition YvR:=Yauk "bal_init" YsF.
Definition Yct3(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YJA s hdr bo ->reached p s sysbody sys ->exists t,reached p s YvR t/\reached YvR t sysbody sys/\YJA t hdr bo.
Lemma Yct4:Yct3 YvR.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma Yct5 off value q:off<88 ->Yct3 q ->Yct3(Seq(Store(YfK(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaS _ _(proj1 header_excludes_system) (Store(YfK(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo(YI _ _ _ _ E M)(Yct2 _ _ _ _ _ _ M Layout Small E)Tail)as(t&At&Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma Yct6 k key sh args q:YWV(YO0 k)=true ->Yct3 q ->Yct3(DecCall key sh(YO0 k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaS _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Yct1 k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YI _ _ _ _ E M)as Map;lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t&At&Rest)end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem Yct7:Yct3 YsF.
Proof. repeat first[apply Yct4|apply Yct5;[vm_compute;reflexivity|]|apply(Yct6 BlockAllocate);[reflexivity|]|apply(Yct6 BlockList);[reflexivity|]]. Qed.
End Qiu.
Module QaY8.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak Qgj QbE QaX QG.
Import SourceSemantics.
Import QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG Qbo Qak QgU QaD QiO QbX QeS.
Theorem Yct8 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en hdr,reached QG.entry_call start Yi5 en/\reached Yi5 en(Yh guestFn_process_unchecked_system_transaction)sys/\YaK(w2n hdr)(globals en) /\Ycz en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycsv input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next&T).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq YoY Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi5,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(YaS _ _(proj1 header_excludes_system)Yauo _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaY8.
Module QaY9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG Qb7 QaXO QTx QaRa Qas Qcm.
Theorem Yct9 {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->Ycz s hdr ->evaluate(YtA,s)=(None,a) ->evaluate(Yqt,a)=(None,t) ->let next:=Yac hp(n2w 88)in FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next/\YaH t next fp sp/\YbA next fp sp/\Ycz t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YI _ _ _ _ Alloc M)as Ma.
destruct(Ytl s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(YcbC s a(strlit "bo")88(proj1 M)Alloc)as Mem.
destruct(YbM _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y65 a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac hp(n2w 88)));lia)Body)as(Globals&Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold YaH;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(Yqe s(set_locals(locals a)mid)hdr hdr T(N.le_refl _)).
+change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+rewrite(proj2(YI _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QaY9.
Module Qi3.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QbE QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcG Qbo Qac QgU QaJ Qas QbX QeS QaY8 QaY9 Qb7 Qcj Qai QBf Qsu.
Theorem YctA input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start YsF t/\reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbA hp fp sp/\Ycz t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Yct8 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya4 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(Yld Yig start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yab _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtA(Seq Yqt YsF))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya4 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YtA _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)Yqt _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtA,_)=(None,_),B:evaluate(Yqt,_)=(None,_) |- _=>destruct(Yct9 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End Qi3.
Module QaYA.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qp2 Qr1 QyK Qyw Qmp Qca.
Import QxC Qde QaT QeE Qc5.
Record field_allocation:= { field_spec:record_table;field_start:word 64;field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F)base(lo hi:word 64)plan:Prop:=match plan with|[]=>w2n lo<=w2n hi|f::more=>w2n lo<=w2n(field_start f) /\YBE s base(field_start f)(field_limit f)(field_spec f) /\ w2n(field_limit f)<=w2n hi/\allocated_fields s base(field_limit f)hi more end.
End QaYA.
Module QaYB.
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
Import QaD Qbk QT Qax QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YctB:prog 64:=Seq(Ybnh "bal_key_buf"(panLang.Const(n2w 64))) (Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma YctC {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YctB,s)=(Some(panSem.Return ret),t) ->let stop:=Yac hp(n2w 64)in Yn t stop/\w2n hp+64<=w2n stop<=w2n Yy/\ aligned 3 stop/\memory t=memory s/\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold YctB in Run;destruct(YaE(Ybnh "bal_key_buf" _)_ s t ret eq_refl Run)as(u&A&Tail).
destruct(YaE(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))_ u t ret eq_refl Tail)as(z&Assign&End).
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as<-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Ybnh in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock s=?0)eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]fin]eqn:Body;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdU en fin(n2w 64)v C eq_refl Body)as(h&Hp&Room&Bound& -> &Mem&Gl).
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(HP:Yn fin(Yac hp(n2w 64)))by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim)Bound)|split;[unfold Yac;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaYB.
Module QaYC.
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
Import QN QT QQ QaP Qad QhS Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Q0a QZO Q5o.
Import Qc5.
Import QaYA QaT QeE Qa0 Qca Qmp.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Definition YctD name size half:prog 64:=Call(Some(Some(Global,name),None))(strlit "htab_new")(YHL size half).
Lemma YctE {F}(s t:state 64 F)name hp size stride half:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->name<>strlit "heap_ptr" ->YbnM size stride half=true ->evaluate(YctD name size half,s)=(None,t) ->FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,Yys t hp stop size stride) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold YctD in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YHL extra.OPT_MMAP eval]in Run.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn[length map combine option.OPTION_BIND]in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st)in Run end.
destruct(evaluate(builder_new_body,en))as[[r|]fin]eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-.
destruct(Y4l en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body)as(-> &stop&Ptr&A&Bounds&Tab).
split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+unfold Yn;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+split;[exact A|split;[exact Bounds|]].
eapply Ybmh;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(YbjK en fin hp _ a M H Lim B Body).
Qed.
End QaYC.
Module Qfq.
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
Import QN QT QQ QaP Qad QhS Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Q0a QZO Q5o.
Import Qc5.
Import QaYA QaT QeE Qa0 Qca Qmp.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbk QaD QaYB QaYC Qag Qfw.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with[]=>YctB|r::rs=>Seq(YctD(builder_name r)(builder_size r)32)(builder_steps rs)end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].
Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with[]=>true|r::rs=>negb(bool_decide(builder_name r=strlit "heap_ptr")) &&YbnM(builder_size r)(builder_stride r)32&&forallb(entry_ok(builder_name r)YTR)(functions guestAst) &&keeps_key(builder_name r)YTR(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=match rows with[]=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\ w2n lo+88<=w2n stop/\YAD s stop lo(builder_size r)(builder_stride r)YA5/\ initialized_builder_tables s stop buf rs end.
Theorem YctF {F} rows(s t:state 64 F)hp ret:check_builder_rows rows=true ->mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(YctC s t hp ret(proj1 M)H Lim Run)as(P&End&A&Mem&Buf).
exists hp,(Yac hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn[check_builder_rows]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok]Closed]Keeps] &More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr")by(intro Bad;apply(proj2(bool_decide_spec _))in Bad;congruence).
destruct(YaE(YctD(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run)as(u&E&Tail).
destruct(YctE s u _ hp _(builder_stride row)32 M H Low Lim Al Ne Ok E)as(G& (hi&Ptr&A&Room&Created) &Old).
destruct(IH u hi More(YI _ _ _ _ E M)Ptr ltac:(lia)ltac:(lia)A Tail)as(buf&stop&Stop&Align&Heap&BufAl&End&Buf&Layout&Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+exists hi;split;[rewrite(Yap _ _ Closed(builder_steps rs,u) (proj1(YI _ _ _ _ E M))Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(Ybmh u t hi hi hp _ _ _ Created(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail))Frame).
+intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem YctG {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(Yh guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(YctF builder_rows s t hp ret builder_rows_checked). Qed.
End Qfq.
Module Qb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeS QaX Qfw Qhw Qiu Qfq Qiy QbX Qas Qcj Qai QBf Qsu.
Definition YaO:=Yauk "process_unchecked_system_transaction" YvR.
Definition YOZ:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:YvR=Seq YOZ(Seq panLang.Skip YaO).
Proof. reflexivity. Qed.
Lemma YctH {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YvR s ->lower<=clock s ->Y7 s.
Proof. intros M B Prior Saved At Cut;eapply(Yld(YkW "bal_init")start s YvR lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma YctI {F}(s t:state 64 F)hdr bo:mapped s ->Y7 s ->YJA s hdr bo ->evaluate(YOZ,s)=(None,t) ->YJA t hdr bo.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Tab)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YctG en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YTR _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(Yqe s(set_locals(locals s)mid)hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb2.
Module QiU.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaz QQ Qgj QbE QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QcG Qbo Qac QgU QaJ Qaz Qas QbX QeS QaY8 QaY9 Qb7 Qcj Qai QBf Qsu QTx QdA Qa5m QFQ Qaa Qad QaXO QaK.
Import alignment.
Lemma YctJ {F} (s t:state 64 F)bo:code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(Yqt,s)=(None,t) ->Yj t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
destruct(Y65 s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)as(G&_).
unfold lookup_code in Look;rewrite C,YYs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(Yaug 88 st mid bo ret ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl A Room Body)as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.
Theorem YctK input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start YsF t/\reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbA hp fp sp/\Ycz t hdr/\Yao t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(Yct8 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya4 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(Yld Yig start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yab _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtA(Seq Yqt YsF))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya4 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YtA _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)Yqt _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtA,_)=(None,_),B:evaluate(Yqt,_)=(None,_) |- _=>destruct(Yct9 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yac bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtA,s)=(None,?allocated),Clear:evaluate(Yqt,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(YctJ allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yao t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;lia).
apply Y5l;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End QiU.
Module QaYD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qab QaN QJ QN Qez.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QDe.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YnA opt).
Example account_heap_checked:YbVk(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi YbVk.
End QaYD.
Module Q44.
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
Import Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qjj Qmp QMd.
Lemma YctL {F}(s t:state 64 F)base bs tab:YFP s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->YFP t base bs tab.
Proof.
intros(Bs&Slot&B&Gap&TEnd&Shape)Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)|rewrite Yo by(pose proof(w2n_lt base);lia);lia|rewrite Yo by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Ready&Count&Twice&Min&Ak&An&Ao&End)].
+left;apply(YPh s t base base tab _ _ _ Empty(N.le_refl _)Dom).
intros off O;unfold Yj;rewrite Same;[reflexivity|rewrite Yo by(pose proof(w2n_lt base);lia);lia|rewrite Yo by(pose proof(w2n_lt base);lia);lia].
+right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblp s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Ylf;lia)Dom Byte).
intros seg len a Member(Low&High).
pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
destruct Member as[(-> &_)|[(-> &_)|[(-> &_)|(-> &_)]]];lia.
Qed.
End Q44.
Module Q3K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qca QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QMd Qmp.
Lemma YctM {F}(s:state 64 F)hp next bs tab:YFP s hp bs tab ->w2n hp<=w2n next ->YFP s next bs tab.
Proof.
intros(B&Slot&Low&Gap&Fit& [Empty|Live])H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(Ybmh s s hp next tab 20 24 YA5 Empty H eq_refl);auto.
- right;destruct Live as(ks&ns&ord&half&pos&n&Ready&Lim&Count&Min&Ak&An&Ao&Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Q3K.
Module QaYE.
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
Import QDe Qdc QbB QaD QaS Qag Qte QMd Q44 Qgb Qdd.
Theorem YctN {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall hp limit bs tab,Yn z hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YFP z limit bs tab ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YFP t limit bs tab.
Proof.
intros Map Run;rewrite YwG in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yri YgK panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yq3 _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Yql _(Ytj(w2n hp))_(YbVl(w2n hp))YgK eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(YFP u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(YctL b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(YcaW b u hp M Hp Hi Call);lia].
exact(Yap _ _(proj1 Qgb.block_pointer_after_init) (YgK,b)(proj1 M)eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End QaYE.
Module QaYF.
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
Import QDe Qdc QbB QaD QaS Qag Qte Qdd Qyj.
Theorem YctO {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall hp,Yn z hp ->w2n hp<=w2n Yy ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z/\be t=be z/\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite YwG in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yri YgK panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yq3 _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Yql _(Ytj(w2n hp))_(YbVl(w2n hp))YgK eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yap _ _(proj1 message_transaction_pointer) (YgK,b)(proj1 M)eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(YcaW b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End QaYF.
Module QD5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaN QJ QN Qez QaD Qo4 QjD QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QaRO Qfl QhD Qad QDe QaS Qae.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(YnA opt).
Import QaYD QaYE QMd.
Local Opaque guestAst Yi YbVk.
Import QaYF.
Lemma YctP {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\ evaluate(Yd5 8 "addr",mark)=(None,after) /\reached root start opttail after/\ evaluate(opttail,after)=(Some(panSem.Return val),result) /\ reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\ Ya lookup(strlit "addr")target/\Yl ef=Yl codefin/\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YFP result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YFP lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yto result owner tab stop ->Yto lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YLm _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaE(Yd5 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YLm _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(Yj6 _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(YbVl low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YctN get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YctO get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(Ycab get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QD5.
Module QaYG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaN QJ QN Qaf Qez Qo4 QjD QY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS Qfl Qad Qae QjJ Qwo QG QdR QaX QbJ Qbl.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QMd.
Import QD5.
Theorem YctQ {F}(start wrapper:state 64 F):code start=Yi ->reached QG.entry_call start YhN wrapper ->exists sys mid ex ef target ev mark after,reached QG.entry_call start system_body sys/\follows_route(seq_second::binding_tail::YHh)system_body sys YhN wrapper/\evaluate(Qo4.fresh_tx_call,sys)=(None,mid) /\ Yl ex=Yl mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\ Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(Yd5 8 "addr",mark)=(None,after) /\ reached system_body sys(YnA(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(YnA(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\ exists lookup codefin cv,reached system_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ (exists ready,reached system_body sys YlY ready/\follows_route YHh YlY ready YhN wrapper/\Yl ready=Yl codefin) /\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YFP result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YFP lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yto result owner tab stop ->Yto lookup owner tab stop.
Proof.
intros C Site;destruct(YeO _ _ _ _ _ _ system_prefix_to_out C Site)as(sys&At&Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YHh) (Seq Qo4.fresh_tx_call Y6x)sys YhN wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root system_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YlY)mid YlY z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YJ _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfC target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached system_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(YctP _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YCk _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YOg _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Ydi sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYG.
Module QdT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ Qdk Qgj QbE QaX QG.
Import SourceSemantics.
Import QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbo Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS.
Definition YjN:=match YaO with Seq p _=>p|_=>panLang.Skip end.
Definition Yoh:=match YaO with Seq _ p=>p|_=>panLang.Skip end.
Definition Yk3:=match YjN with panLang.Call _ _ args=>args|_=>[]end.
Example beacon_call_shape:YaO=Seq YjN Yoh/\YjN=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk3.
Proof. split;reflexivity. Qed.
Lemma YctR {F}(s t:state 64 F):code s=Yi ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&H)|(p&u&E&Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(YaS _ _(proj1 header_excludes_system)q st _ _(YfB _ _ _ _ C E)eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition YctS {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\ memory t=memory mid/\globals t=globals mid/\reached Yoh t sysbody sys.
Theorem YctT {F}(b sys:state 64 F):mapped b ->reached YaO b sysbody sys ->exists en,reached YaO b sysbody en/\globals en=globals b/\memory en=memory b/\memaddrs en=memaddrs b/\(en=sys \/YctS en sys).
Proof.
intros M R;destruct beacon_call_shape as(S&A);rewrite S in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(YctR(set_locals ls(dec_clock t))sys(proj1 M)Body)]]].
- match goal with H:evaluate(YjN,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached YaO b YjN b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Run)]].
+split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End QdT.
Module QeO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ Qgj QaX.
Import SourceSemantics.
Import QaT Qbo.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbo Qaj.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeS QaX QdT Qb2 Qaj QcY.
Definition Yjo:=Yauk "process_unchecked_system_transaction" Yoh.
Definition YCd:=match Yoh with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition YctU:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:Yoh=Dec(strlit "lasth")One YctU(Seq YCd Yjo) /\ excludes_site YII YWV YCd=true/\Ymo no_reads YCd=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YctV {F}(s sys:state 64 F):mapped s ->reached Yoh s sysbody sys ->exists at_history,reached Yoh s Yjo at_history/\reached Yjo at_history sysbody sys/\ memory at_history=memory s/\globals at_history=globals s/\memaddrs at_history=memaddrs s/\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S&No&Read);rewrite S in R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(q&t&E2&Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(YaS _ _(proj1 header_excludes_system)YCd(set_var(strlit "lasth")val s)_ _(proj1 M)No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(YCd,_)=(None,_) |- _=>pose proof(Ygj _(@YhD F)_ Read(set_var(strlit "lasth")val s)_ _(proj1 M)H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom&_&Byte&_)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End QeO.
Module Qdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ Qdk Qgj QaX QG.
Import SourceSemantics.
Import QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbo Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab.
Definition Y2N {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\Yl t=Yl mid/\clock t=clock mid/\reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t/\reached tail t sysbody sys.
Theorem YctW {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yl en=Yl b/\(en=sys \/Y2N args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(YctR(set_locals ls(dec_clock t))sys(proj1 M)Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Run)]].
+split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition YgE:=match Yjo with Seq p _=>p|_=>panLang.Skip end.
Definition YhP:=match Yjo with Seq _ q=>q|_=>panLang.Skip end.
Definition YctX:=match YgE with panLang.Call _ _ args=>args|_=>[]end.
End Qdz.
Module QaYH.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QbE QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbo Qac QgU QaJ QbX QeS Qiu Qhw Qi3 Qb2.
Theorem YctY input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hdr bo,reached QG.entry_call start YaO b/\reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\YJA b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctA input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YJA s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(Yct7 _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YctH start b lower M(Yab _ _ _ D)Prior Saved Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(p&u&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YOZ _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YOZ,_)=(None,_) |- _=>pose proof(YctI _ _ hdr bo Mb A Kept H)as Layout end.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End QaYH.
Module QaYI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbo QtD QJ Qaf QT QN QY QaCc Qut QaCd Qav QG QQ Qak Qbl Qab QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgj Qe2 Qtv.
Local Abbreviation site:=YP2.
Example block_before_fork_check:forallb(YaG YIV YRo)(functions guestAst)=true/\ init_spine YIV YRo 13 Yp4=true/\ snd(split_sequence 13 Yp4)=Seq Y7t YD0/\YIV site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YctZ {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start site s ->exists u v ret last,reached QG.entry_call start YBu u/\evaluate(YBu,u)=(Some(panSem.Return ret),v) /\ globals last=globals v/\reached YD0 last site s/\code last=Yi.
Proof.
intros C Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybd1 _ _ 13 Yp4 main site s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRV 13 Yp4 main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y7t YD0)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ From).
destruct(Ya4 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaS _ _ Closed Y7t _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y7t,x)=(None,_) |- _=>destruct(Ydi x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YBu,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qag Qcg Qgj Qtv Qut QT QN QG QQ QJ Qav Qfa QoF Qc4 QbH Qaq ProtectedGlobal QaS.
Example block_target_heap_checks:forallb(YaG YIV Qc4.writer_family)(functions guestAst)=true/\ excludes_site YmN YE6 YD0=true/\check_marks[]YD0=true/\Yg2 YD0=true/\ forallb(fun k=>keeps_key k YE6 YD0)YuL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycta {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->List.In key YuL ->YcRF key s.
Proof.
intros M B At Member;destruct(YctZ start s(proj1 M)At)as(en&mid&ret&last&Reach&Run&Globals&Post&C).
destruct(YcRG start en mid key ret Member M B Reach Run)as(ptr&Ptr&Low&Floor).
destruct block_target_heap_checks as(Table&NoInit&Marks&Pure&All).
destruct output_floor_checks as(_&Closed&_).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4C in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Stable) &_) &_) &_) &_).
exists ptr;split.
- rewrite(proj2(Yaj _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(YnV YD0 last(w2n ptr+24)C _ YIV Table Marks Pure _ _ _ Post(proj2(proj2(proj2 block_before_fork_check)))).
+intros p u args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+change(YaK(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QaYI.
Module Qzu.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx QaN.
Import Qe2 Qa8 Qdp Qtv Qut.
Definition Yctb key:=forallb(Qag.entry_ok key YE6)(functions guestAst).
Example target_functions_all:forallb Yctb YuL=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yctc key:=keeps_key key YE6 YCc.
Example target_fields_all:forallb Yctc YuL=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yctd key:=keeps_key key YE6 YeB.
Example target_attempt_all:forallb Yctd YuL=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycte key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb Ycte YuL=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yctf key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb Yctf YuL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yctg a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qag.entry_ok functions keeps_key YE6 YCc YeB YuL.
Lemma Ycth key:List.In key YuL ->forallb(Qag.entry_ok key YE6)(functions guestAst)=true/\ keeps_key key YE6 YCc=true/\keeps_key key YE6 YeB=true/\ key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall Yctb YuL))target_functions_all key Member)|split;[exact((proj1(forallb_forall Yctc YuL))target_fields_all key Member)|split;[exact((proj1(forallb_forall Yctd YuL))target_attempt_all key Member)|split;[exact(Yctg key(strlit "bs") ((proj1(forallb_forall Ycte YuL))target_not_bs_all key Member))|exact(Yctg key(strlit "heap_ptr") ((proj1(forallb_forall Yctf YuL))target_not_heap_all key Member))]]]].
Qed.
Lemma Ycti(gs:fmap varname(v 64))key(hp bs:word 64):key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End Qzu.
Module QAe.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG.
Import Qhi Qgq QY Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx Qfv QaN Qcm.
Import Qdh Qe2 Qac Qdp QaYI Qtv Qut Qzu.
Definition Yctj {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Theorem Yctk {F}(start s t:state 64 F)ret key:mapped start ->base_addr start=n2w sourceBase ->List.In key YuL ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Yctj t key.
Proof.
intros M Base Member Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Ycta start u key M Base Visit Member)as(ptr&W&Low&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(Ycth key Member)as(Stable&Kept&_&NB&NH).
exists bs,ptr;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yap _ _ Stable(YCc,mid)(proj1(YI _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ycti _ _ _ _ NB NH);exact W.
Qed.
End QAe.
Module QaYJ.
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
Import QJ Qag QlJ Qav QoF Qc4 QaS Qaq Qak ProtectedGlobal QaN Qaz.
Import extra.
Import Parameters.
Import Qj3 Qlq Qbq Qas QxO Qbo QG Qak QdV QcR Qd4 Qdn QiT Qe2 QF5.
Lemma Yctl {F} a b(s u:state 64 F):List.forallb(YaG YIV YHG)(functions guestAst)=true ->code s=Yi ->YIV(Seq a b)=false ->excludes_site YIV YHG a=true ->reached(Seq a b)s YP2 u ->exists t,evaluate(a,s)=(None,t) /\reached b t YP2 u.
Proof.
intros Early C Off Clean Path;assert(Mark:YIV YP2=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem Yctm {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YP2 u ->exists buf,FLOOKUP(globals u)YaF=Some(ValWord buf) /\YaK(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(YaG YIV YHG)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry YP2 u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Yctl Ygu _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(Yctl Yne _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Yctl YnI _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Yctl mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Yctl YDX _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YzW ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvQ _ YJD ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaF=Some(ValWord buf) /\YaK(w2n buf+64)(globals e)).
{ destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:Yj9(Ylb(w2n buf+64))u).
{ refine(YnV YFO e(w2n buf+64)Ce _ YIV(proj2 block_record_floor_checks)Marks Writes Floor YP2 u T5 eq_refl).
intros q y args Visit Here;pose proof(YaS _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yaj _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QaYJ.
Module QTS.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG.
Import Qhi Qgq QY Qjs Qj0 Qab QaS.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx Qfv QaN Qcm.
Import Qdh Qe2 Qac QaS Qdp Qzu QAe Qj3 QcR QaYJ QiT.
Definition Yctn {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem Ycto {F}(start s t:state 64 F)ret key bytes allow:mapped start ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) -> (forall u,reached QG.entry_call start YP2 u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\YaK(w2n ptr+bytes)(globals u)) ->forallb(Qag.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow YCc=true ->key<>strlit "bs" ->key<>strlit "heap_ptr" ->Yctn t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr&W&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yap _ _ Closed(YCc,mid)(proj1(YI _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ycti _ _ _ _ NB NH);exact W.
Qed.
Theorem Yctp {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Yctn t YaF 64.
Proof.
intros M B At Run;apply(Ycto start s t ret YaF 64 Ytk M At Run(fun u R=>Yctm start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QTS.
Module Qce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QbN QbG Qgu Qaz Qak QQ QY QaV Qdk Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QcS QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdh QaV Qff QbN Qut Qgj Qbg QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import Qay.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTG _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run).
Qed.
Theorem YmX input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yaj _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qce.
Module QaYK.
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
Import QN QT QJ QQ Qca QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdR QaX Qfl QPP.
Import QaRP QbE Qdt Qak.
Import QaRf.
Import Qhi QaS QaHL Qrd QaM Qag.
Local Abbreviation row s owner tab stop:=(Yto s owner tab stop \/YcaR s owner tab stop).
Import Qk5 QnF.
Definition Yctq:=Eval vm_compute in grow_preparation 10[strlit "htab_new"].
Definition Yctr f:=existsb(fun g=>bool_decide(f=g))Yctq.
Example warm_constructor_checks:forallb(Qag.entry_ok(strlit "ts")Yctr)(functions guestAst)=true/\ keeps_key(strlit "ts")Yctr(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaRl QaM.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaK(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s YhN last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:Yzh(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(Ycac s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YNP(DecCall bind sh(strlit "htab_new")args tail)YhN ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(YlU _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4z(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ycac(set_locals ls(dec_clock s))z msg owner tab stop);try assumption.
*exact(Yap _ _(proj1 warm_constructor_checks) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks)_ _ Run).
*intros a Low;eapply(YbjK(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbq YcbR.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YHL 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YHL 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip YhN)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last(_&_&_&Row) (q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End Warm.
End QaYK.
Module QuJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 Qdl ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QQ QY QaV Qgj QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import Qff QaV Qc0.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydu)(functions guestAst)=true/\keeps_key(strlit "bs")Ydu YeB=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycts {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists buf base,Yn sys base/\w2n buf+64<=w2n base/\ forall p en,reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ Reach)as Cs.
destruct(YcT0 start st M B Reach)as(buf&Buf&Floor).
assert(At:reached YeB st Qc0.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(YpF fresh_tx_site YeB st sys Qc0.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yaj _ _ Table _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End QuJ.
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
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import QaRg QaRl QaRP.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
End QaYL.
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
Import QN QT QJ QQ Qca QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdR QaX.
Import QbE Qdt Qak.
Import QaRf.
Import Qhi QaS QaHL Qrd Qag QnF QaRl QaM QuJ QMd Q44.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaK(w2n msg)(globals s) /\YFP s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s YhN last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:Yzh(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(YctL s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YNP(DecCall bind sh(strlit "htab_new")args tail)YhN ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(YlU _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4z(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YctL(set_locals ls(dec_clock s))z limit bs tab R);[|exact D|exact Byte|].
*exact(Yap _ _(proj1 QuJ.block_pointer_after_init) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M)eq_refl _ _ Run).
*intros a Above Low;eapply(YbjK(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycbq YcbR.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YHL 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YHL 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip YhN)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End BlockWarm.
End QaYM.
Module QaYN.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG Qac QgU QbX QaYH QdT Qay Qce.
Theorem Yctt input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists first buf,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\Ycz first buf/\ (first=sys \/YctS first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(YctY input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b&hdr&bo&Visit&Next&Bo&Low& (hp&Ptr&End&Hi) &Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YctT b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&G&Mem&Dom&Which).
assert(T:Ycz first hp)by(apply(Yqe b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first)by exact(reached_trans _ _ _ _ _ _ Visit At).
destruct(YmX input ctxt s0 k first _ first D R(reached_root _ _))as(owner&B&K).
destruct T as(bs&tab&Bs&Slot&Lo&Gap&Fit&_&Tight&Empty);rewrite Bs in B;injection B as<-.
exists first,(YD bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.
End QaYN.
Module Q6Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qmc.
Definition Yctu(buf b:word 64)(len:N):=b=buf/\len=64.
Definition Yctv {F}(s:state 64 F)(owner buf:word 64):=88<=w2n buf/\exists bs tab,YyY s owner bs tab(Yctu buf).
End Q6Z.
Module QaYO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Q6Z.
Definition Yctw {F}(s:state 64 F):=exists hp buf,Yn s hp/\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\Yctv s hp buf.
End QaYO.
Module QaYP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qqa.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar Qg9 Qan QMd Q8D.
Theorem Yctx {F}(s t:state 64 F)buf bs block hp ret:mapped s ->YFP s buf bs block ->Yn s hp ->w2n hp<=w2n Yy ->w2n buf+24<=w2n hp ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) -> (forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(Bs&Slot&Low&Gap&Fit& [Empty|Live])H Hi Len Run.
- destruct(YcPg s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_&_&Keep);split;intros;apply Keep;lia.
- destruct(YpK s t bs block ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Addr&T&K&V&Call).
change(YIs(Yl s)buf block 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n YG)by(vm_compute;discriminate).
split;intros;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
+refine(Yblh en fin block ks ns ord pos 20 24(2*half)next hp key(n2w 1)rv buf(w2n hp-w2n buf)Me He ltac:(lia)Hi ltac:(lia)T K V _ ltac:(lia)ltac:(lia)ltac:(lia)_ Call a _).
*right;split;[unfold Ylf;lia|split;[exact Ready|repeat split;intros;lia]].
*unfold YoF,YU;repeat split;lia.
*unfold YA;lia.
+eapply(YcPU en fin block hp ks ns ord pos 20 24(2*half)next _ key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)He ltac:(lia)Hi Me T V K(or_introl(or_introl eq_refl))Call);assumption.
Qed.
End QaYP.
Module QOX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qc5 Qae Qad Qab Qar Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qqa Qf9.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar Qg9 QMd Q9r Qmc QaNp QaYP.
Lemma Ycty {F}(s:state 64 F)cap hp bs tab owns:YyY s cap bs tab owns ->w2n cap<=w2n hp ->YyY s hp bs tab owns.
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows)More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k&n&o&h&L&H&E&Min&Ak&An&Ao&End&Sep)|(k&n&o&h&pos&next&Sep&R&Range&Count&Min&Ak&An&Ao&End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem Yctz {F}(s t:state 64 F)cap bs tab hp ret owns:mapped s ->YyY s cap bs tab owns ->w2n cap<=w2n hp ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,YA b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs&Slot&Low&Gap&Fit&Apart&Rows).
destruct(YpK s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&rv&actual&Entry&Exit&_&T&K&V&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
change((YAD(Yl s)cap tab 20 24 owns \/YHX(Yl s)cap tab 20 24(Ywa owns tab 24)))in Rows;rewrite<-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks&ns&ord&half&L&Hd&E&Half&_&_&_&_&Sep)|(ks&ns&ord&half&pos&next&Sep&R&Range&Count&Half&_)].
- refine(Yblh en fin tab ks ns ord(n2w 0)20 24(2*half)(n2w 1)hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(Yblh en fin tab ks ns ord pos 20 24(2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
right;split;[unfold Ylf;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QOX.
Module QaYQ.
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
Import QN QT QJ QaT Qc0 Qo4 Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa8 Qag Qav QiY.
Example fresh_call_visible:forallb(YaG fresh_tx_site YmP)(functions guestAst)=true/\ keeps_key(strlit "bs")Ydu Qc0.fresh_tx_call=true/\ forallb(Qag.entry_ok(strlit "bs")Ydu)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaYQ.
Module QaYR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez Qca QaT Qc5 Qft Qae Qad Qab QaK QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeM Qg9 Qd0.
Theorem Ycu0 {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->YBE s owner src frontier(Build_record_table 8 20 24 32) ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit(Slot&Sh&First)Key Mark.
destruct(YlX s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YAD(Yl s)frontier src(record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))YA5)in First;rewrite<-Entry in First.
destruct First as(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
destruct(YbWj en fin src(n2w 1) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&_).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblh en fin src ks ns ord(n2w 0) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))cap(n2w 1)hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold YoF,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YA;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem Ycu1 {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->Yao s owner 8 src ->YIs s frontier src 20 24 ->w2n src+88<=w2n frontier ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(YlX s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YIs(Yl s)frontier src 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblh en fin src ks ns ord pos 20 24 cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[unfold Ylf;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold YoF,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YA;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End QaYR.
Module QAn.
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
Import QN QT QU QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhD QaK Qo9 Qdg QJ QaN Q0U QwM Qez QaD Qab.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma Ycu2 {F} root(start s t:state 64 F)owner tab target ret:reached root start optional_tail s ->code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner 16 tab ->Yej s tab ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->exists m z f v,Ya m(strlit "addr")target/\Yl m=Yl s/\evaluate(Yd5 8 "addr",m)=(None,z) /\reached root start(YnA pre)z/\evaluate(YnA pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C G Field Empty K Run.
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
change(extra.OPT_MMAP(eval s)[YcPd(strlit "ts")16;Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;rewrite(Y8r s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YwX st mid val C Get)as Frame;pose proof(YbmE st mid tab target val C eq_refl eq_refl Empty Get)as ->end.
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
destruct(YcUe root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaE(Yd5 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QAn.
Module QjH.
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
Import QN QT QU Qax QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Q0a QZO Q5o.
Import Qmp Qc5.
Import Qo9 Qbl Qez QaD Qo4 QwM.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qak QcQ QaN.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem Yqj {F} root(start s t:state 64 F)addr val:reached root start block_lookup_tail s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->Yl t=Yl s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl before=Yl fin/\Ya before(strlit "addr")addr/\ reached root start after_block_read before/\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YwX st mid v C Get)as Frame end.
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
End QjH.
Module QaYS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qez QT Qbq Qdd QaS Qfz Qjc.
Definition Ycu3:=Ybk9++[strlit "htab_set"].
Definition Ycu4:=fold_left YqS Ycu3 YM4.
Example mark_heap_checks:arena_check Ycu4(Yd5 8 "addr")=true/\ arena_check Ycu4(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycu5 {F} low p:arena_check Ycu4 p=true -> @Y7g(YaK low)F p.
Proof.
intros Check;refine(Yql _(Ytj low)_ _ _ Check).
exact(Ypf YqS(@Yta(YaK low)F) (@YDk(YaK low)(Ytj low)F)Ycu3 YM4(YbJD low)).
Qed.
End QaYS.
Module QaYT.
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
Import QG QN QT QJ QQ Qac Qad Qae QeE QaT Qa0 Qc0 Qo4 Qez Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qxq.
Lemma Ycu6 {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPm start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qxq.YcaP mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
End QaYT.
Module Q6h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaj Qbf QJ QhD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None|_=>None end.
Theorem YPE {F} (Env:@read_env F allow)mark p target:find_read_prefix mark p=Some target ->forall(s t:state 64 F)val,code s=Yi ->evaluate(p,s)=(Some(panSem.Return val),t) ->Yx t=Yx s \/exists en last,reached p s target en/\evaluate(target,en)=(Some(panSem.Return val),last) /\ Yx en=Yx s/\Yx t=Yx last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;try(lazymatch type of Found with Some _=Some _=>injection Found as<-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]]end);try(lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+injection Run as -> <-;left;exact(YdA _ Env p1 Check _ _ _ C One).
+pose proof(YdA _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val(eq_trans(evaluate_code_invariant _ _ _ _ One)C)Run)as[Same|(en&last&At&Tail&Before&After)].
*left;exact(eq_trans Same Data).
*right;exists en,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(YLm _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&rv&z&u&Args&Lookup&_&Call&Post&Tail&Exit).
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
Definition Ycu7(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition Ycu8:=match find_read_prefix(arithmetic_reader 8)Ycu7(Yh guestFn_get_code)with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix(arithmetic_reader 8)Ycu7(Yh guestFn_get_code)=Some Ycu8/\Ycu7 Ycu8=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q6h.
Module QQv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 Qxq QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Definition YIR:=match Ycu8 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:Ycu8=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(Yd5 40 "k")YIR) /\ arithmetic_read_only(arithmetic_reader 8)YIR=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycu9 {F}(s t:state 64 F)hp owner tab stop buf ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yto s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yn t hp/\(Yto t owner tab stop \/YcaR t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[unfold Yn;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(YcaT _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcaT _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcaV entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Yto u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qxq.YcaP u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Om:YcaR mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
split;[unfold Yn;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(YcaU _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Write)as(_&_&Bm&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QQv.
Module QjB.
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
Import QG QN QT QJ QQ Qac Qad Qae QeE QaT Qa0 QaKU Qc0 Qaz Qo4 Qez Qab QU Qan QeM QlM Qas Qag Qai Qcj QiY Qd9.
Import words.
Import QN QT QJ QG QQ Qez QaT Qae Qad Qab QU Qh8 QeM QaYR QDx Qyi Qag QaYQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcG Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->Ycz s limit ->Ycz t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yqe s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ytq {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->exists base,Yn s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y7 s).
{ refine(Yld fresh_tx_site start s Qc0.fresh_tx_call lower(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base&fp&sp&Ptr&Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qc0.fresh_tx_call M B eq_refl Site)as(other&H&Low&Fit&Al).
change(Yn s base)in Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof Run as Whole.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YcEd en z base v Ms Hp(conj Low Fit)Exec)as(Ts&_)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(Yap _ _(proj2(proj2 fresh_call_visible)) (Qc0.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible))_ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDK en z v a Ms Exec base fp sp Ptr Ord End)as(h&_&_&_&Keep);exact Keep end.
Qed.
Lemma YcuA {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
assert(At:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPm start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yap(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (Yd5 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycu0 mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End QjB.
Module Q6r.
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
Import QG QN QT QJ QQ Qae QaT Qa0 Qc0 QaK Qo4 Qez Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qxq QaX QDx Qag Qyi Qai QaYR QaYT.
Import QjB Qan Qmc QaNs.
Lemma YcuB {F}(s t u:state 64 F)hp:block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G&D&B&M)(G' &D' &B' &M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma YcuC {F}(s t:state 64 F)owner cap bs tab owns:block_prefix_frame s t owner ->w2n cap<=w2n owner ->YyY s cap bs tab owns ->YyY t cap bs tab owns.
Proof.
intros(G&D&B&M)Bound Rows;pose proof Rows as(_&_&Floor&_).
apply(YcTX s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem YcuD {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(Yd5 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->Yn sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ytq start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycu6 start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(YcuA start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(YcuB sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.Qxq.YcaQ start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yl second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(YcuB sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yap(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (Yd5 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycu1 second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yl second)hp);rewrite Frame;exact H|change(Yao(Yl second)base 8 src);rewrite Frame;exact Slot|change(YIs(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Q6r.
Module Qsq.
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
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QOX.
Lemma YcuE {F}(s t:state 64 F)hp bs tab owns:YyY s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YyY t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YPh s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTV s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qsq.
Module QPy.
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
Import QT Qaa QaH QaM QaZ QaD QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcuF(off:N):exp 64:=Op Add[Var Global(strlit "bs");panLang.Const(n2w off)].
Definition YcuG(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma YcuH off e:off<72 -> (forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->YcuG(panLang.Store(YcuF off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(YcuF off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[YcuF eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybl _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yo in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma YcuI g p q:YcuG p ->YcuG q ->YcuG(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YcuJ p q:YcuG p ->YcuG q ->YcuG(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya1 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Definition YcuK:=match Yh guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma YcuL:YcuG YcuK.
Proof.
apply YcuI;[apply YcuJ|apply YcuI].
- apply(YcuH 56);[reflexivity|intros;eexists;reflexivity].
- apply(YcuH 64);[reflexivity|intros;eexists;eassumption].
- apply(YcuH 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YcuM {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+72<=w2n a ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaE YcuK(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(YcuL _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
End QPy.
Module QaYU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaN QJ QN Qaf Qez Qo4 QjD QY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS Qfl Qad Qae QjJ Qwo QG QaX QbJ Qbl.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QMd.
Import QD5 QaNV.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YcuN:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition YNd:=match YcuN with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition Y9i:=[seq_second;binding_tail].
Theorem YcuO {F}(start sys wrapper:state 64 F):code start=Yi ->reached QG.entry_call start checked_body sys ->follows_route YcRL checked_body sys YU9 wrapper ->exists mid ex ef target ev mark after,reached QG.entry_call start checked_body sys/\follows_route(seq_second::binding_tail::Y9i)checked_body sys YU9 wrapper/\evaluate(Qo4.fresh_tx_call,sys)=(None,mid) /\ Yl ex=Yl mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\ Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(Yd5 8 "addr",mark)=(None,after) /\ reached checked_body sys(YnA(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(YnA(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\ exists lookup codefin cv,reached checked_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ (exists ready,reached checked_body sys YNd ready/\follows_route Y9i YNd ready YU9 wrapper/\Yl ready=Yl codefin) /\ (forall low,mapped ex ->YaK low(globals ex) ->YaK low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YFP result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YFP lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yto result owner tab stop ->Yto lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::Y9i) (Seq Qo4.fresh_tx_call YcuN)sys YU9 wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YNd)mid YNd z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YJ _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfC target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached checked_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(YctP _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YCk _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YOg _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Ydi sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYU.
Module QTy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QaK Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qg9 Qjj Qmp QMd QaNq.
Definition YRT {F}(s:state 64 F)(owner tab stop ct ce:word 64):=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yao s owner 8 tab/\ w2n owner+72<=w2n tab/\w2n tab+88<=w2n ct/\w2n ct+88<=w2n ce/\w2n ce<=w2n stop/\ YHX s stop tab 20 24(YcTT ct ce).
Lemma YcuP {F}(s t:state 64 F)owner tab stop ct ce:YRT s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->YRT t owner tab stop ct ce.
Proof.
intros(Ts&Slot&O&T&C&H&ks&ns&ord&half&pos&next&Ex&Ready&Count&Twice&Min&Ak&An&Ao&End)G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)| | |left];rewrite Yo by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(Yblp s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Ylf;lia)Dom Byte).
intros seg len a Member(Lo&Hi).
pose proof Ready as((Lay&_) &_);pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)stop Lay End seg len Member)as Fits.
pose proof Lay as((NF&NE&_) &KF&KE&_).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QTy.
Module QHz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QbN QbG Qgu Qaz Qak QQ QaV Qdk Qgj QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QaV Qff QbN QAe Qzu Qsa Qtv Qut Qgj Qbg QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Theorem YcuQ input ctxt s0 k st key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->List.In key YuL ->Yctj st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Yctk start _ _ _ key M(Yab _ _ _ D)Member E Run).
Qed.
Theorem Y9W input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRU start sys ptr C Root Ptr)as(key&Member&Target).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcuQ input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YJ _ _ C _ _ Visit)as Cs;destruct(Ycth key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yaj _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
End QHz.
Module Qxn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 QbN QbG Qgu Qaz Qak QQ Qdk QaX QG.
Import SourceSemantics.
Import Qac Qah QcS Qca QaT QG Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdp QcG QaNj Qay Qbx.
Theorem YGr input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\Ycz st buf.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcT7 _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(owner&lo&buf&G&Buf&Low&tab&stop&First& (Slot&Foot&Empty) &High&_).
destruct(YcT4 start _ _ _ M(Yab _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(YcTG _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(bs&Bg&K);rewrite G in Bg;injection Bg as<-;rewrite Buf in K;injection K as Eq.
assert(T:YAD last buf tab 20 24 YA5)by(apply(YPh _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite<-Eq;split;[lia|exact T]].
Qed.
Import QbN.
End Qxn.
Module QaYV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QbN QbG Qgu Qaz Qak QQ QaV Qdk Qgj QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QcS QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QaV Qff QbN Qut Qgj Qbg QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import Qay.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcTG _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run).
Qed.
Import QHz Qxn QuJ.
Theorem YcuR input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")key ->Yn sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YGr input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Y9W input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(Ycts start sys M(Yab _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yaj _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYV.
Module QaYW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgH Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qag Qyi.
Import Parameters.
Import alignment.
Import QaX QDx.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM Qg9 Qon QaNp Qez.
Theorem YcuS {F}(s t:state 64 F)owner tab hp key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner 8 tab ->88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YIs s hp tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(Yd5 8 "addr",s)=(None,t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\Yao t owner 8 tab/\YIs t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(YlX s t _ _ owner tab key(proj1 M)Bs Slot Key Run)as(en&fin&v&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Hp).
change(YIs(Yl s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,Yws en tab ks ns ord 20 24 cap pos next ->YpJ tab hp ks ns ord cap 24 key 20).
{ apply(YcTL en hp tab key Older ltac:(lia)). }
destruct(Yblf en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold Ylf;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yn(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yap(strlit "ts")setter_member(proj1(YcR4 _(or_introl eq_refl))) (Yd5 8 "addr",s)(proj1 M)eq_refl _ _ Run);exact Bs.
- split;[|change(YIs(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell;change(memory(Yl t)(owner+n2w 8)%w=memory(Yl s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblh en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v owner 72 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold Ylf;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YoF,YU;repeat split;lia.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaYW.
Module QaYX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM QaNo QMd QaNp Qmc Q9r QaNr QaNs.
Definition YcuT(prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=prior b n \/YcTW owner hp b n.
Lemma YcuU {F}(s:state 64 F)owner hp bs tab prior:YyY s owner bs tab prior ->YyY s owner bs tab(YcuT prior owner hp).
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n[P|(_&_&Above&_)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
+left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Lay as((_&NE&_) &_&KE&_);unfold YoF;repeat split;right;lia.
+right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Ready as((Lay&_) &_);pose proof Lay as((_&NE&_) &_&KE&_);unfold YoF;repeat split;right;lia.
Qed.
End QaYX.
Module QaYY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez Qca QaT Qc5 Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl QuW.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 Qxq QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb.
Lemma YcuV {F}(s t:state 64 F)row name owner tab stop key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->YBE s owner tab stop row ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->YdS s t(w2n tab) (w2n stop-w2n tab).
Proof.
intros M G(Slot&Fit&Empty)Key Run.
destruct(YlX s t _ _ owner tab key(proj1 M)G Slot Key Run)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YAD(Yl s)stop tab(record_key_size row)(record_stride row)YA5)in Empty;rewrite<-Entry in Empty.
destruct Empty as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
intros a Where;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
refine(YbcO en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half)_ rv Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma YcuW {F}(s t:state 64 F)hp bs bt owns buf:YyY s hp bs bt owns ->owns buf 64 ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YyY t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(YcTO s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem YcuX {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yto s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YyY s limit bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YyY t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(YcuW s t limit bs bt owns buf Layout OwnBuf Data Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YcuW s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(YcaT _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcTP entry z limit bs bt owns buf(ValWord key)Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia)Make)as Lz;pose proof(YcaV entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Yto u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qxq.YcaP u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YyY u limit bs bt owns)in Lz.
assert(Fr:=YcuV u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YyY mid limit bs bt owns)by(apply(YcTO u mid limit bs bt owns tab(w2n stop-w2n tab)Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:YcaR mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(YcuW mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem YcuY {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yto s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YyY s hp bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YyY t hp bs bt owns.
Proof. exact(YcuX s t hp owner tab stop buf ret bs bt owns hp). Qed.
End QaYY.
Module QaYZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 Qxq QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy.
Theorem YcuZ {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yto s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YRT s owner addr limit tab stop ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YRT t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply(YcuP s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:YRT en owner addr limit tab stop)by(apply(YcuP s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(YcaT _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcaV entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Around);assert(Lz:YRT z owner addr limit tab stop)by(apply(YcuP entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Yto u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qxq.YcaP u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YRT u owner addr limit tab stop)in Lz.
assert(Fr:=YcuV u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YRT mid owner addr limit tab stop).
{ apply(YcuP u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:YcaR mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(YcuP mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QaYZ.
Module QaYa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QWs QTl QJ QT.
Definition Ycua f:=bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "key_to_nibbles").
Definition Ycub f:=account_writer f&&negb(Ycua f).
End QaYa.
Module Qg5.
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
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX QcQ Qgk QcY Qbf Qfl QWs Qco Qdu QbD Qaq Qaf Qag Qk5.
Definition Ycuc f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition Ycud f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:Ye9 Yl5(call_frame_check Ycuc Ycud 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycue:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yrs f:=existsb(fun g=>bool_decide(f=g))Ycue.
Example witness_ts_check:forallb(Qag.entry_ok(strlit "ts")Yrs)(functions guestAst)=true/\keeps_key(strlit "ts")Yrs after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ycuf {F}(s:state 64 F)(a:word 64):= (forall p f args,Ycuc f=true ->YN p f args ->YcQ after_block_read s(Ynj a(memory s a))p f args) /\ (forall p st f args b ls rt,reached after_block_read s p st ->YN p f args ->Ycud f=true ->QJ.entry_call st f args b ls rt ->Yfs b(set_locals ls(dec_clock st))a).
Lemma YkD {F}(s t:state 64 F)a rv:code s=Yi ->Ycuf s a ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yea after_block_read s(Ynj a(memory s a))after_block_read).
{ apply(Yzj after_block_read s(Ynj a(memory s a)) (YxQ a(memory s a))Yl5(call_frame_check Ycuc Ycud 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(YxQ a(memory s a)u z);[|exact In].
exact(YdA _(@YhD F)q Pure u z o(YJ _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbpR Ycuc Ycud 16 after_block_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
Theorem Ycug {F}(s t:state 64 F)owner tab stop rv:mapped s ->Yto s owner tab stop -> (forall a,(a=(owner+n2w 40)%w \/exists off,off<=80/\a=(tab+n2w off)%w) ->Ycuf s a) ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->Yto t owner tab stop.
Proof.
intros M(Ts& (D&Handle) &Fit&Empty)Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(Yap(strlit "ts")Yrs(proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check)_ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t(owner+n2w 40)%w=panSem.Word tab);rewrite(YkD s t _ rv(proj1 M)(Sites _(or_introl eq_refl))Run);exact Handle]|split;[exact Fit|]].
apply(YPh s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Bound;exact(YkD s t _ rv(proj1 M)(Sites _(or_intror(ex_intro _ off(conj Bound eq_refl))))Run).
Qed.
End Qg5.
Module QFN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qc4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ycuh name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QFN.
Module Qyk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaP Qav Qk5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qjs Qhl.
Local Abbreviation deploy:= (Yh guestFn_account_deployable).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Ycui args:=YcNc Yti args||YcNc block_reads args.
Definition Ycuj(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YJj f&&negb(Ycui args) |_=>false end.
Definition Ycuk:=Eval vm_compute in grow_preparation 14[strlit "account_deployable"].
Definition Ycul f:=existsb(fun g=>bool_decide(f=g))Ycuk.
Example deploy_set_sites_checked:forallb(YaG Ycuj Ycul)(functions guestAst)=true/\ excludes_site Ycuj Ycul deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qyk.
Module QFY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QhK Qav QT Qke QfT.
Open Scope N_scope.
Local Opaque evaluate.
Import QiY QBp QBb Qc4.
Example decoder_call_writers:forallb(YaG YIj YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(YaG YIj YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(YaG YIj Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QFY.
Module QaYb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QG QhK QT Qke.
Open Scope N_scope.
Local Opaque evaluate.
Import QaP QtE Qa1C Q52 QaU QaMm Qas QBN QUn QaMn QaMo Qbm QB9.
Theorem Ycum {F}(s t:state 64 F)f args b ls sh r hp fp sp:List.In f YcOD ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ YQY s t(w2n hp).
Proof.
intros In M Ptr Ord(vs&Args&L&Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YcOC 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QtE.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaHW vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbA in Ord;lia]].
- destruct(YYk vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbA in Ord;lia]].
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qak.Yak s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YbBD en t hp fp sp v M Ptr Ord Run)as(count&_&_&Inc&P&O&Low&Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma Ycun {F}(s t:state 64 F)hp fp sp r:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YcO6,s)=(r,t) ->YaZ r ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ YQY s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YcO6,Yafs in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
exact(Ycum s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcOF;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcOC 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End QaYb.
Module QaYc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QG QhK Qav Qaq Qaf QT QU Qke.
Open Scope N_scope.
Local Opaque evaluate.
Import QDC Qbo Qak QaO QaP.
Import asm.
Import lemmas.
Import panLang.
Import Qaa QDC QB9 QaMp.
Import asm.
Import panLang.
Import QaMv QaMu QaMt Qaa QaMw.
Theorem Ycuo {F}(start s u:state 64 F)p xs b ls rt q out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->Ya(set_locals ls(dec_clock s))YKm out ->reached b(set_locals ls(dec_clock s))q u ->YcOd q=true ->exists x len,code x=Yi/\reached YcOo x q u/\Ya x YKm out/\w2n out+56<=scratchStart/\ eval x YcOf=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcOl en u q C Visit Mark)as(st&z&Region&Guard&Tail).
pose proof(YJ _ en C _ _ Region)as Cs;destruct(YcOm st z Cs Guard)as(-> &len&Len&Fit).
destruct scan_prefix_shape as(Shape&Clear&Reset&End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YcO3 st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YcOH start s st p xs decoder_body ls rt YcO3 M Base At Here Enter ClearAt eq_refl)as(out' &Out&Ext).
assert(EntryOut:Ya st YKm out)by(unfold Ya;rewrite(YcO9 en st YcO3 C ClearAt eq_refl);exact Output).
unfold Ya in EntryOut,Out;rewrite EntryOut in Out;injection Out as<-.
destruct(YcOq _ _ _ _ _ Cs Clear Tail Mark)as(mid&Z&After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YcOq _ _ _ _ _ Cm Reset After Mark)as(x&Init&Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached YcOo x q u).
{ destruct(Ya4 _ _ _ _ Last)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(YcOo,_)=_|- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaS _ _ no_nested_lane YcOp y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YKm \/k=strlit "f1" ->FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k YcOn=true/\framed k YcO3=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybf k YcOn(proj1 Bind)mid x None Init Logic.I);exact(Ybf k YcO3(proj2 Bind)st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(YcOr st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma Ycup {F}(s t:state 64 F)e out len i dst:code s=Yi ->Ya s YKm out ->w2n out+56<=scratchStart ->eval s YcOf=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_&Body&_&_&End).
rewrite Body in At.
destruct(YcP1 _ _ _ _ _ _ _ At eq_refl)as(pos&Pos&Mid).
rewrite(YcOy s len i Len I)in Pos;injection Pos as<-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in*.
assert(O:Ya mid YKm out)by(unfold mid,YKm,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcP1 _ _ _ _ _ _ _ Mid eq_refl)as(lp&Lp&Seq).
change(eval mid YcOu=Some lp)in Lp;rewrite(YcP0 mid out pos O P)in Lp;injection Lp as<-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in*.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,YcOv=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya4 _ _ _ _ Seq)as[(Bad&_)|(a&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ More)as[(_&Eq)|(a&z&Bad&_)];[symmetry;exact Eq|].
destruct Put as(rhs&Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(YcOv,_)=_|- _=>assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaS _ _ no_nested_lane YcOw z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as<-.
assert(Small:w2n pos<32)by exact(YcOz len i Active Bound).
unfold ptr;rewrite Yo by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem Ycuq {F}(start s:state 64 F)p args b ls rt out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))YKm out ->forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(Ycuo _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)as(x&len&Cx&Scan&Out&Ext&Len&Bound).
destruct(YcOx x u _ out len Cx Out Len Scan eq_refl)as(entry&i&Ce&In&V&L&I&Active).
exact(Ycup entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End QaYc.
Module QF4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QQ QJ QG QhK Qaq Qaf Qco QT QU Qke.
Open Scope N_scope.
Local Opaque evaluate.
Import QDC QdA Qak QaP.
Import asm.
Import lemmas.
Import panLang.
Import Qaa QB9 QDC QaMo QaMp Qdu QcY Qac QWs QaU QbD Qbm Qrd Qbf Qaj Qas.
Import panLang.
Import QbK QaMq QaYb QaYc Qyp Qa9y Qph Qbb QlN.
Definition Ycur {F}(s:state 64 F)(a:word 64):=exists hp fp sp,YaH s hp fp sp/\ YbA hp fp sp/\w2n a+8<=w2n hp.
Lemma Ycus {F}(u z:state 64 F)a:globals z=globals u ->Ycur u a ->Ycur z a.
Proof. intros G(hp&fp&sp&P&O&B);exists hp,fp,sp;split;[unfold YaH in*;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycut {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YAP ->Yil start key) ->let en:=set_locals ls(dec_clock s)in Ya en YKm out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycur en addr ->evaluate(b,en)=(r,t) ->Yah r ->Ycur t addr/\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(YJ _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>Ycur u addr/\ Ynj addr(memory s addr)u).
assert(Same:forall u z,Yx z=Yx u ->P u ->P z).
{ intros u z E(Room&Cell);split;[exact(Ycus u z addr(f_equal snd E)Room)|exact(YxQ addr(memory s addr)u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->YcO4 q=true ->Ya u YKm out).
{ intros q u V G;unfold Ya;rewrite(YcO9 en u q C V G);exact Out. }
assert(Caught:Yea decoder_body en P YcO6).
{ intros u o z Visit[(hp&fp&sp&Ptr&Ord&Hi)Cell]E Good.
destruct(Ycun u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Ynj in*;rewrite Low by lia;exact Cell]. }
assert(Keep:Yea decoder_body en P decoder_body).
{ refine(Yzj decoder_body en P Same YcON YcOO _ _ decoder_body decoder_plan).
- intros q Check;unfold YcON in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(YdA _(@YhD F)_ Pure _ _ _(YJ _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YcOM in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i&In&Eq);apply bool_decide_spec in Eq;subst e.
destruct(YcOa start s u p args decoder_body ls rt i e0 val(proj1 M)Constants At Here Enter Visit V)as(w& ->).
rewrite(YcOI u out i(KeepOut _ _ Visit eq_refl))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite Yo in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(YaeD e0 u val Scalar V)as(w& ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(Ycuq _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,Ynj in*;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as<- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as<- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YDs _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
*apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcOF u z _ o(YJ _ en C _ _ Visit)E Good).
*apply bool_decide_spec in Clear;rewrite Clear.
refine(YbMg _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E Good;pose proof(YJ _ en C _ _ Visit)as Cu.
destruct Call as(vals&Values&Lookup&T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite YYs in Lookup.
cbn[YcO2 extra.OPT_MMAP]in Values;rewrite(YcOI u out 8(KeepOut _ _ Visit eq_refl))in Values;injection Values as<-.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(YnQ 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(Ycus u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(YbS2 st z _ Cu E)end|exact(proj1 Prior)]|].
unfold Ynj;lazymatch type of E with evaluate(_,?st)=_=>pose proof(YbS1 st z(out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)ltac:(rewrite Yo by lia;lia)E)as K end.
rewrite(K addr)by(left;rewrite Yo by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YcOO in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(Ycum u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Ynj in*;rewrite Low by lia;exact Cell]. }
assert(Flow:YaZ r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow||contradiction).
exact(Keep en _ t(reached_root _ _) (conj Arenas eq_refl)Run Flow).
Qed.
Theorem Ycuu {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YAP ->Yil start key) ->let en:=set_locals ls(dec_clock s)in Ya en YKm out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycur en addr ->evaluate(b,en)=(r,t) ->Yah r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(Ycut start s t p args b ls rt r addr out M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.
Theorem Ycuv {F}(start s t:state 64 F)p args b ls rt ret addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YAP ->Yil start key) ->let en:=set_locals ls(dec_clock s)in Ya en YKm out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Ycur en addr ->evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(Ycuu start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End QF4.
Module QaYd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QfQ QbJ Qdc QaN.
Definition after_open_site:=Seq preparation prepared.
Import QbN QaEq Q4e QxX Qx5 Qai QQ.
Import Parameters.
Theorem Ycuw {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists msg,Ya s(strlit "msg")msg/\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(YkQ _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(YkQ _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YPI in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(YkQ _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YJ _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(YfC msg(eq_sym Sh))as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _(dec_clock x))=(Some(panSem.Return _),?z) |- _=>pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _|- _=>destruct H as(_&_&_&Tick);lia end. }
destruct(Ybda start x m C Open Vmsg)as(proc&Eq&Visit&Ptr&_).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(YcST start proc m(lower+1)M(YLI start(lower+1)M Base Prior Saved)ltac:(lia)Visit Ptr).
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
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QbN QaV QcB Qav QC4 QBp Qax Qae Qad QU Qc4 QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QFN QcQ Qdl QeZ.
Lemma Ycux {F} mark parent(wrapper u:state 64 F)q:YqB mark parent ->excludes_site(Yij mark(Yjr mark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->collect_sites(Yjr mark)after_block_read=[] ->code wrapper=Yi ->reached after_block_read wrapper q u ->mark q=true ->exists x,reached after_block_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygd mark _ _ D P after_block_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Visit Here)as I.
unfold YeI in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yjr mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Ycuy {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycuh name n seq in YqB mark seq ->YqB seqmark bind ->excludes_site(Yij mark(Yjr mark))(fun _=>true)after_block_read=true ->excludes_site(Yij seqmark(Yjr seqmark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark Qc4.writer_family)(functions guestAst)=true) ->collect_sites(Yjr mark)after_block_read=[] ->collect_sites(Yjr seqmark)after_block_read=[] ->YDZ after_block_read=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(Ycux mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Ycux seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(YpF allocmark after_block_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycuh in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yex in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem Ycuz {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper YLh caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(Ycuy wrapper caller base YLh hash_tail(strlit "h")32 hash_site YbpJ YbpK);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem Ycv0 {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper YwC caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yy.
Proof.
apply(Ycuy wrapper caller base YwC decode_tail(strlit "a")56 YIj YcNo YcNp);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaYe.
Module QaYf.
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
Import Qao Qbb QaY Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qan QG Qke Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import Qan Qhk.
Import panLang.
Import Qx4 QhK QC4 QCG QeT Qf7 QaP QaY QlN.
Import list.
Import extra.
Import QaEl QWs QbD.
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
Import QT QN QJ Qaf Qaq QhK Qav Qae QG QY QQ Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad Qgq Qx4 QbD QWs QaI Qhk Qae.
Import SourceSemantics.
Import QWs QbD QY QlN Qaq.
Import QaYe QcQ.
Example only_witness_hash:forallb(YaG YbpL Yo7)(functions guestAst)=true/\excludes_site YbpL Yo7 after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaS _ _(proj1 only_witness_hash)_ _ _ _ C(proj2 only_witness_hash)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpL ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Ycv1 {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->YcQ after_block_read en(Ynj addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yi6 addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YJ _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Ybox _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YnQ 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Ycuz en s base(YJ _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbpP start s YLh M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpH=Some vs)in A;cbn[YbpH extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmo entry t Yc2 Yc1 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YyR,Yiy,Yn5;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End QaYf.
Module QaYg.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qas Qva QG Qah Qaw Qke Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq QY Qae Qad.
Import alignment.
Import panLang.
Import Qx4 QhK QaP.
Import list.
Import extra.
Import QWs QbD.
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
Import QT QN QJ Qaf Qaq QhK Qae QG QY QQ QU Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad QFY QBp Qai Qyp Qgq Qx4 QF4 QbD QWs QaI Qah Qas Qae Qaw.
Import SourceSemantics.
Import QWs QbD Qas QY Qaq.
Import QcQ QaYe Qdl Qcj Qgq.
Theorem Ycv2 {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yi ->reached QG.entry_call start after_block_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YIj p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybox _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(Ycv0 wrapper s base(YJ _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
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
Theorem Ycv3 {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start after_block_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper YwC s ->lower<=clock s ->exists hp fp sp,YaH s hp fp sp/\ YbA hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y7 s).
{ refine(Yld YIj start s YwC lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YpF YIj after_block_read wrapper s YwC(w2n base)decoder_call_allocations(YJ _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem Ycv4 input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YN site(strlit "decode_account_from_leaf")args ->YcQ after_block_read en(Ynj a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(Ycv2 start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YIj site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybox _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Yw5 _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycv3 start en u base lower M(Yab _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(Ycuu start u t YwC args b ls rt r a out M(Yab _ _ _ D)All Here Enter(YZA input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Ynj in*;rewrite Cell;exact Prior.
Qed.
End QaYg.
Module QlB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QbN QbG Qgu Qaz Qak QQ QY QaV Qdk Qgj QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh QaV Qff QbN Qut Qgj Qbg QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import QTS QcR Qj3 QiT.
Theorem Ycv5 input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->Yctn st YaF 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Yctp start _ _ _ M(Yab _ _ _ D)E Run).
Qed.
Theorem Ycv6 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->Yctn u YaF 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycv5 input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End QlB.
Module Qhu.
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
Import Qao Qbb QaZ Qa6 Qaa Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qan QG Qah Qaw Qke Qaq.
Import QN QJ Qco Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import Qan Qhk.
Import panLang.
Import QaCl QhK QbJ QaEj.
Import SourceSemantics.
Import Qc4 QaI QcR Qw6 Qac Qai.
Import QcQ Qg5 Qfl QaYf QaYg Qag.
Lemma Ycv7 {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YN p(strlit "key_to_nibbles")args ->args=YboS.
Proof.
intros C At Here;pose proof(YaS YboT Yo7(proj1 dispatch_key_arguments)after_block_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboT]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQu)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma Ycv8 {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yi ->reached after_block_read en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaF=Some(ValWord buf) ->w2n buf+64<=w2n addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(Ycv7 en s site args C At Here)as ->.
change(FLOOKUP(globals s)YQu=Some(ValWord buf))in Buf.
cbn[YboS extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboR _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qag.entry_ok YaF Yrs)(functions guestAst)=true/\keeps_key YaF Yrs after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Ycuf en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold Ycuc in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(Ycv1 start en base a p args(memory en a)M(Yab _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(Ycv4 input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaj YaF Yrs(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as K.
apply(Ycv8 en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem Ycv9 input ctxt s0 k en last base nib owner tab stop lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yto en owner tab stop ->Yn en base ->w2n base<=w2n Yy ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->w2n YG<=w2n owner ->w2n YG<=w2n tab ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Yto last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Ycug en last owner tab stop result(path_mapped _ _ _ _ M Root)Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;destruct Where as[->|(off&B& ->)];rewrite Yo by(pose proof(w2n_lt base);lia);lia.
Qed.
End Qhu.
Module QaYh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QQ QY QaV Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qdh QaV Qff Qzu Qsa Qut Qgj Qbg QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva QG Qah Qke.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import QY Qae Qad.
Import alignment.
Import QaV.
Import panLang.
Import QaCl QhK QbJ.
Import SourceSemantics.
Import Qc4 QaI Qff Qa8 QcR QiT Qai.
Import QcQ Qg5 Qag.
Local Opaque guestAst Yi.
Import QMd Q44 Q3K Qhu Qcr Qdh Qyj QlB QHz Qsa Qff Qa8 Qgj.
Theorem YcvA input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcRS true start sys ptr C Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcRT true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe(eq_refl:Yft Yd7 YII YOC(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcuQ input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YJ _ _ C _ _ Visit)as Cs;destruct(Ycth key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yaj _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Import QTS QcR Qj3 QiT.
Theorem YcvB input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->reached(Yh guestFn_process_checked_system_transaction)sys p u ->Yctn u YaF 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe(eq_refl:Yft Yd7 YII YOC(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycv5 input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem YcvC input ctxt s0 k sys en t base bs tab lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->reached(Yh guestFn_process_checked_system_transaction)sys after_block_read en ->Yn en base ->w2n base<=w2n Yy ->YFP en base bs tab ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop,Yn t stop/\w2n base<=w2n stop<=w2n Yy/\YFP t stop bs tab/\ FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Ce.
destruct(YcvB input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YkD en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(YhV after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(YctM t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YctL en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yap _ _(proj1 Qdh.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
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
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 Qdl QU ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QQ QY QaV Qgj QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import Qff QaV Qc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 Qdl QU ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QQ QY QaV Qgj QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QaV Qff Qut Qgj Qbg QnJ.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import Qxn QaYh QuJ.
Theorem YcvD {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->exists buf base,Yn sys base/\w2n buf+64<=w2n base/\ forall p en,reached(Yh guestFn_process_checked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init(eq_refl:Yft Yd7 YII YOC(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ Reach)as Cs.
destruct(YcT0 start st M B Reach)as(buf&Buf&Floor).
assert(At:reached YeB st Qc0.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(YpF fresh_tx_site YeB st sys Qc0.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yaj _ _ Table _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem YcvE input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")key ->Yn sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Yft Yd7 YII YOC(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YGr input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(YcvA input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(YcvD start sys M(Yab _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yaj _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYi.
Module QaYj.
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
Import QG QN QT QJ QQ Qac Qad Qae QeE QaT Qa0 Qc0 QaN9 QaK Qo4 Qez Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd9 Qg9 QaX QDx Qag Qyi Qai QaYR.
Import Q6r Qxq QjB.
Lemma YcvF {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yy/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yn after hp/\ Yao after owner 8 src/\YIs after frontier src 20 24/\ forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YBE after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YPm start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qxq.YcaP mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YI _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcR1 _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcPo mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
Lemma YcvG {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YPm start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qxq.YcaP mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
Lemma YcvH {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
pose proof Root as At.
destruct(YPm start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yap(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (Yd5 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycu0 mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem YcvI {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(Yd5 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->Yn sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(Ytq start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(YcvG start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(YcvH start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(YcuB sys mid second base FreshKeep F1)).
destruct(YcvF start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yl second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(YcuB sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yap(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (Yd5 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycu1 second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yl second)hp);rewrite Frame;exact H|change(Yao(Yl second)base 8 src);rewrite Frame;exact Slot|change(YIs(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QaYj.
Module QaYk.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qa0 Qc0 QaK Qbl Qo4 Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qd0 Qaf QY QaRM QcQ QaX Qwo Qai QAn Qfl QjJ QMd Qah Qaw QTy QaNq QaYW.
Import SourceSemantics.
Local Opaque guestAst.
Import QjB QaYi QaYU QaYj QaNV.
Theorem YcvJ input ctxt s0 k sys wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcRL(Yh guestFn_process_checked_system_transaction)sys YU9 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys/\ reached(Yh guestFn_process_checked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_checked_system_transaction)sys YNd ready/\follows_route Y9i YNd ready YU9 wrapper/\Yl ready=Yl codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Yto st owner ct ce/\YRT st owner tab cur ct ce/\ (forall h,Yn fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\ forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\ (112<=w2n owner ->block_prefix_frame sys st owner) /\ (Yto fin owner ct ce ->Yto lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YFP fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YFP lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YRT fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YRT lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(YcuO start sys wrapper(proj1 M)AtSys Route)as(mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
assert(FreshAt:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcvF start sys mid mark after target M B FreshAt New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YJ _ _(proj1 M)_ _ Root). }
destruct(Ycu2 _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yn second hp)by(change(Yn(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YOg _ _ _ _ _ Path).
destruct(YcvI start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YBE done_ owner ct ce cr).
{ apply(YcaO second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold Ylf;lia|cbv[cr record_offset];lia|change(Yao(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YIs(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YBE(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcPi start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(YcvG start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold Yn in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc0.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yn in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(YcvE input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yao second base 8 src)by(change(Yao(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YIs second h src 20 24).
{ change(YIs(Yl second)h src 20 24);rewrite Frame;change(YIs after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(YcuS second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YIs second frontier src 20 24)by(change(YIs(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTU second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yn in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YCk _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Ydi second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yn fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result f)by(change(Yn(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yn(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Yto(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yn(Yl result)f);rewrite FinalFrame;exact Hf.
++change(YFP(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result floorp)by(change(Yn(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YRT result base src cur ct ce)by(change(YRT(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YcuP result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End QaYk.
Module QaYl.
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
Import Qmc.
Lemma YcvK {F}(s:state 64 F)hp bs tab(old small:word 64->N->Prop): (forall b n,small b n ->old b n) ->YyY s hp bs tab old ->YyY s hp bs tab small.
Proof.
intros Sub(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n(Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n(Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaYl.
Module QaYm.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz QaYU QaNV.
Definition YcvL:=match YNd with Seq p _=>p|_=>Skip end.
Definition YcvM:=match YNd with Seq _ p=>p|_=>Skip end.
Definition YO8:=match YcvM with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:YU9=YO8.
Proof. vm_compute;reflexivity. Qed.
Lemma YcvN {F}(s t:state 64 F):evaluate(YcvL,s)=(None,t) ->t=s.
Proof.
change YcvL with(If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];discriminate|congruence].
Qed.
End QaYm.
Module Qma.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QaX.
Import SourceSemantics.
Import QaT Qbo.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbo.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz.
Definition Yrv:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition Yww:=match YhP with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Lemma YcvO {F}(s sys:state 64 F)p q:Seq p q<>sysbody ->excludes_site YII YWV p=true ->mapped s ->reached(Seq p q)s sysbody sys ->exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys/\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[congruence|].
inversion E;subst.
- pose proof(YaS _ _(proj1 header_excludes_system)_ _ _ _(proj1 M)No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End Qma.
Module QaYn.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz QbX QaR.
Lemma YcvP {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(YdM,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QaYn.
Module QqP.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz QaYO.
Import Qma QaYn QbX QaX.
Definition YiG:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition YvK:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition YHF:=match YfA with Seq p _=>p|_=>Skip end.
Definition YuW:=match YfA with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq YvK YuW.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,reached QG.entry_call start YiG s ->evaluate(YiG,s)=(None,t) ->lower<=clock t ->Yctw s ->Yctw t.
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
End QqP.
Module QaYo.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz QaYU QaYm Qma.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QqP.
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Definition request_loop:=match Qdc.declaration_named(strlit "i")Yg4 with|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.
Hypothesis M:mapped start.
End RequestPath.
End QaYo.
Module Qev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaX QG.
Import SourceSemantics.
Import QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qam Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX QaY7 Qhw Qid Qiu QaM QaH Qaa Qdx QZ QaK QaYo.
Definition Ypa {F}(s:state 64 F)bo limit(fields:list(N*word 64)):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit/\YaK limit(globals s) /\ forall off v,List.In(off,v)fields ->off+8<=88/\Yao s bo off v.
Lemma YcvQ {F}(s t:state 64 F)bo limit fields:globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->Ypa s bo limit fields ->Ypa t bo limit fields.
Proof.
intros G W D(B&Gap&Floor&Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[now rewrite D|unfold Yj;rewrite W;exact Val]].
Qed.
Lemma YcvR {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:mapped s ->Ypa s bo limit fields ->QJ.entry_call s(YO0 k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Ypa t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Ent Run.
destruct(Ycsy k s t args pc ls sh ret limit(Ycsz limit(memory s))M Ent Floor ltac:(auto)ltac:(intros a L;reflexivity)Run)as(New&W).
split;[rewrite(Yct0 k _ _ _ _ _ _ _(proj1 M)Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite W;[exact Val|destruct Floor as(h&Ptr&Lo&Hi);rewrite Yo by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma YcvS {F}(s t:state 64 F)bo limit fields off e v:Ypa s bo limit fields ->eval s e=Some(ValWord v) ->off<88 -> (forall k x,List.In(k,x)fields ->k<>off) ->evaluate(Store(YfK(strlit "bo")off)e,s)=(None,t) ->Ypa t bo limit fields/\Yao t bo off v.
Proof.
intros(Bo&Gap&Floor&Fields)V Bound Away Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(YbS _ _ _ _ _ _(YdJ _ _ _ _ Bo)V Run)as(Dom&At&W).
destruct(Ybl _ _ _ _ Run)as(_&G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[now rewrite D|]].
unfold Yj;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma YcvT {F}(s t:state 64 F)bo limit fields off e:mapped s ->Ypa s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->evaluate(Store(YfK(strlit "bo")off)e,s)=(None,t) ->Ypa t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Bound Above Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(Ybl _ _ _ _ Run)as(_&G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold Yj;rewrite(YsW s t(YfK(strlit "bo")off)e(bo+n2w off)%w(w2n bo+off)M(YdJ _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite Yo by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End Qev.
Module QhZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgj QbE QaX QG.
Import SourceSemantics.
Import Qac QaT QaK Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qam Qbo Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX QaY7 Qb7 Qid Qbc Qam QbJ Qev Qiu Qma Qac.
Lemma YcvU {F} k key args q(s sys:state 64 F):mapped s ->YWV(YO0 k)=true ->let p:=DecCall key One(YO0 k)args q in reached p s sysbody sys ->exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin)in QJ.entry_call s(YO0 k)args pc ls sh/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\ reached p s q mid/\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in*;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaS _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One|- _=>destruct(YfC v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition YcvV key off(q:prog 64):=Seq(Store(YfK(strlit "bo")off)(Var Local key))q.
Lemma YcvW {F}k key args off q(s sys:state 64 F)bo limit fields:mapped s ->YWV(YO0 k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->Ypa s bo limit fields ->let body:=DecCall key One(YO0 k)args(YcvV key off q)in reached body s sysbody sys ->exists mid value,reached body s q mid/\reached q mid sysbody sys/\Ypa mid bo limit fields/\Yao mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(YcvU k key args(YcvV key off q)s sys M Allow R)as(pc&ls&sh&value&fin&Ent&Call&At&Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Ypa st bo limit fields)by(exact(YcvR k s fin args pc ls sh(ValWord value)bo limit fields M L Ent Call)).
destruct(YcvO st sys(Store(YfK(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(mid&StoreRun&Next&Visit).
destruct(YcvS st mid bo limit fields off(Var Local key)value Ls ltac:(apply YaT)Bound Apart StoreRun)as(Kept&Slot).
exists mid,value;split;[eapply reached_trans;[exact At|exact Visit]|auto].
Qed.
Definition YcvX:=match YsF with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))))=>q|_=>Skip end.
Lemma YcvY {F}(s sys:state 64 F)bo:mapped s ->Ypa s bo(w2n bo+88)[(64,n2w 0)] ->reached YsF s sysbody sys ->exists q,reached YsF s YcvX q/\reached YcvX q sysbody sys/\Ypa q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(YcvW BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Init R)as(a&_&A&Ar&La&_).
destruct(YcvW BlockAllocate(strlit "rcs")_ 32 _ a sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M A)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Ar)as(b&_&B&Br&Lb&_).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(YcvW BlockList(strlit "logs")_ 40 YcvX b sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&_&C&Cr&Lc&_).
exists c;split;[eapply reached_trans;[exact AB|exact C]|auto].
Qed.
End QhZ.
Module QiZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgj QaX Qad.
Import SourceSemantics.
Import Qac QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qax Qam Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX QaY7 Qid Qiu Qma Qac QhZ Qb2 Qev QaT Qam Qad Qbc.
Definition req_args:list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition YcvZ:=match YcvX with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma Ycva {F}(s sys:state 64 F)bo:mapped s ->Ypa s bo(w2n bo+88)[(64,n2w 0)] ->reached YcvX s sysbody sys ->exists u arr,reached YcvX s YcvZ u/\reached YcvZ u sysbody sys/\ w2n bo+88<=w2n arr/\Ypa u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(YcvU BlockAllocate(strlit "reqs")req_args(YcvV(strlit "reqs")56 YcvZ)s sys M eq_refl R)as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(YcvR BlockAllocate s fin req_args pc ls sh(ValWord value)bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs&Args&Look&NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YO0 BlockAllocate)with(strlit "alloc")in Look;rewrite Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en fin(n2w 128) (ValWord value)(proj1 M)eq_refl Run)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
assert(End:w2n bo+88<=w2n value/\w2n value<=w2n Yy).
{ destruct L as(_&_& (base&Ptr&Bound) &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as<-;exact Bound. }
set(next:=Yac value(n2w 128))in*;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Ypa st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(YcvO st sys(Store(YfK(strlit "bo")56)(Var Local(strlit "reqs")))YcvZ ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(u&Write&Next&Visit).
destruct(YcvS st u bo _ _ 56(Var Local(strlit "reqs"))value Ls ltac:(apply YaT)ltac:(lia)ltac:(intros j x[E|[]];apply(f_equal fst)in E;cbn in E;lia)Write)as((Bo&Bound&Floor&Fields) &New).
exists u,value;split;[eapply reached_trans;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x[Pair|Old];[injection Pair as<- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma Ycvb {F}(s sys:state 64 F)bo arr:mapped s ->Ypa s bo(w2n arr+128)(req_fields arr) ->reached YcvZ s sysbody sys ->exists t,reached YcvZ s YvR t/\reached YvR t sysbody sys/\Ypa t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(YfK(strlit "bo")80)(Var Local(strlit "ntx")))YvR).
destruct(YcvW BlockList(strlit "rls")_ 72 tail s sys bo _(req_fields arr)M eq_refl ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)L R)as(u&_&A&Rest&Lu&_).
destruct(YcvO u sys(Store(YfK(strlit "bo")80)(Var Local(strlit "ntx")))YvR ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t&StoreRun&Next&Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(YcvT u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)StoreRun).
Qed.
End QiZ.
Module Qik.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QbX Qiu QgU QaD Qb7.
Definition Ycvc f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(YaG(YkW "bal_init")Ycvc)(functions guestAst)=true/\ checked_spine(YkW "bal_init")Ycvc YsF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycvd {F}(s a b:state 64 F):code s=Yi ->reached YsF s YvR a ->reached YsF s YvR b ->a=b.
Proof. intros C A B;exact(YccJ _ _(proj1 builder_spine_checked)YsF s a b YvR(proj2 builder_spine_checked)C eq_refl A B). Qed.
End Qik.
Module Qi1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX Qfw Qiu Qfq Qiy QbX Qas QBf Qsu Qb2 Qev.
Lemma Ycve {F}(s t:state 64 F)bo limit fields:mapped s ->Y7 s ->Ypa s bo limit fields ->evaluate(YOZ,s)=(None,t) ->Ypa t bo limit fields.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Fields)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YctG en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YTR _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz&Dom&Word);split;[exact Sz|split;[change(memaddrs mid(bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qi1.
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
Import QN QT QU Qaa Qax QaN Qgv QaM Qdc QaH Qbc Qam QaGT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHe QaJ8 QaLG QaIS.
Import lemmas.
Lemma Ycvf {F}(s t:state 64 F)pl payload off n out:Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "o_wd")off ->Ya s(strlit "nwd")n ->w2n pl+136<dimword 64 ->evaluate(YbyR,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(YcY _ _ _ _ _ _ Run)as(u&Write&Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(YbS s u _ _ _ _(Ybh _ _ _ _ P)V Write)as(_&Word&_).
pose proof(proj1(Ybl _ _ _ _ Write))as L.
assert(Keep:Yc30 56(match YbyR with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply Yc35;[lia|first[apply Yc33|apply Yc34]|]|apply Yc31]. }
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_&_&Frame);rewrite Frame;[exact Word|left;rewrite Yo by lia;lia].
Qed.
Theorem Ycvg {F}(s t:state 64 F)pl payload len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->evaluate(Yc96,s)=(Some(panSem.Return out),t) ->exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows/\memory t(pl+n2w 56)%w=panSem.Word count/\ w2n payload<=w2n rows/\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(YcIa s t pl len bal wd out C P L B W Fit Run)as(_&_&Cnt&_).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Next& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as<-.
rewrite C in Look;destruct(YcIZ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yc6J st z(bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia)Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall k x,k<>strlit "nwd" ->Ya s k x ->Ya b k x)by(intros k x Ne H;unfold b;apply Yat;[congruence|exact H]).
exists(payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(Ycvf b last pl payload wd(n2w(w2n(bal-wd)%w/44))out(K(strlit "pl")_ ltac:(discriminate)P)(K(strlit "p")_ ltac:(discriminate)Buf)(K(strlit "o_wd")_ ltac:(discriminate)W)ltac:(unfold b;apply YaT)Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound(w2n bal-w2n wd)44(w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le(w2n bal-w2n wd)44 ltac:(lia));lia.
Qed.
End QaYp.
Module QaYq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaN Qgv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJ8 QaJ7.
Import lemmas.
Import QaGU QJ Qae Qad QQ QaYp.
Definition Ycvh(mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\w2n base<=w2n rows/\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem Ycvi {F}(s t:state 64 F)pl hp base lo wd bal len out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YbyU,s)=(Some(panSem.Return out),t) ->Ycvh(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(Yc95 s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Yc97 b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
unfold Ycvh;rewrite<-Mem;apply(Ycvg u last pl base len bal wd out C).
all:first[exact(Inherit(strlit "pl")pl ltac:(discriminate)P)|exact(Inherit(strlit "p")base ltac:(discriminate)Base)|exact(Inherit(strlit "len")len ltac:(discriminate)L)|exact(Inherit(strlit "o_bal")bal ltac:(discriminate)B)|exact(Inherit(strlit "o_wd")wd ltac:(discriminate)W)|assumption].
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
Import QN QT QU Qax QaN Qgv QaM Qbc Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1 QJ QaJA QaD QQ QaLE Qae Qad Q3S QG.
Import lemmas.
Import QaLJ QaLK QaLL QaYq.
Lemma Ycvj {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Yc9F s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(Yc9F,s)=(Some(panSem.Return out),t) ->Ycvh(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(YaE YcIf _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YYy s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcY _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcY _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybl _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybl _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
apply(Ycvi z t pl hp base lo wd bal len out(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap NoWrap Run).
Qed.
Definition Ycvk keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->YcIh s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->Ycvh(memory t)pl base len.
Lemma Ycvl:Ycvk Yc9D Yc9E.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(YcIi s Yc9D Vars)as Ready.
destruct(YcIV start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Ycvj start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap NoWrap Run);apply T,Ready;cbn;auto.
Qed.
Lemma Ycvm keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->Ycvk(key::keys)p ->Ycvk keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yx1 _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcIh b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaT|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaT|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap NoWrap New Tail).
Qed.
Theorem Ycvn:Ycvk[]YcIm.
Proof.
do 4(apply Ycvm;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(Ycvl F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn[Yc9D List.In]in*;tauto.
Qed.
Import QaLJ QaLK QeC.
Lemma Ycvo a e p:Ycvk[]p ->Ycvk[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(YcY _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybl _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap NoWrap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma Ycvp:Ycvk[]YcIs.
Proof. apply Ycvo,Ycvo,Ycvn. Qed.
Theorem Ycvq {F}(start s t:state 64 F)hp scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcIp s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YcIp,s)=(Some(panSem.Return out),t) ->Ycvh(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(YaE YcIq YcIr _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YYy s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcIr s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybd _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(Yao7 _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yac hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcIs b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(Ycvp F start b last top scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaT|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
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
Import asm.
Import Ast.
Import QN QT QU Qaa QaN Qgv QaM Qdc QaH Qbc Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLL QaLM QaGb QMc Qac Qa2 ProtectedGlobal.
Import GasLimit.
Import QaLN QaGv Qg1 QaYr QaYq.
Theorem Ycvr {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YYi s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->extra.OPT_MMAP(eval s)Ybyl=Some[ValWord raw;ValWord n] ->evaluate(YYi,s)=(Some(panSem.Return ret),t) ->Ycvh(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcIy _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(YcIw pl)+32=w2n pl)by(apply YcIx;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Ycvq start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(YcIu start entry z pl(YcIw pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybh inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbS inst u _(loc "pl")si pl Dest(YaT _ _ _)Put)as(_&W&Rest).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6)YcIp eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybyn u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply Yo;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(Ybzy F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows&count&X&Y&Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows/\memory last(pl+n2w 56)%w=panSem.Word count/\w2n raw<=w2n rows/\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End QaYs.
Module QaYt.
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
Import QN QT QU Qaa QaN Qdc Qbc QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv QaHE Qac Qad Qae QaGc Qaa Qg1 QrT.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qah Qkj QT2 Qad QaJD QaVy QaGb QaN Qcz QaGd Qgv QaHE Qac.
Local Opaque guestAst evaluate_decls.
Import QaYs.
Definition Ycvs(mem:word 64->word_lab 64) (pl:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\ sourceBase<=w2n rows/\w2n rows+44*w2n count<=w2n pl.
Theorem Ycvt input start final base scratch:mapped start ->Yc9L input start final base scratch ->sourceBase<=w2n base<=w2n Yy ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ycvs(memory final)(Yac si(n2w 96)).
Proof.
intros M(s&t&len&ret&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)BaseLo si.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yac si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Yc0z _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yx1 _ _ _ _ V0)as(lo& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yx1 _ _ _ _ V1)as(vh& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yx1 _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YckU start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaT)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(Yg9 _ _ _ _ Ybyv _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybyu b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaT)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybyl=Some[ValWord raw;ValWord n]).
{ cbn[Ybyl extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yo;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yn c pl)by(unfold Yn;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(Ycvr start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(pose proof(w2n_lt pl);lia)Args Ec)as(rows&count&Ptr&Num&Low&End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yo;change(w2n Yy)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QaUq Qaw.
Theorem Ycvu input ctxt s0 k s t base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->Yn s base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ycvs(memory t)(Yac si(n2w 96)).
Proof.
intros D At Run H;destruct(Yc1A input ctxt s0 k s t D At Run)as(b&scratch&Hb&Bytes).
unfold Yn in H,Hb;rewrite H in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycgb(set_clock k s0)s M(Yab _ _ _ D)At)as(hp&fp&sp& (Hp&_) &Low&High&_).
rewrite H in Hp;injection Hp as<-.
exact(Ycvt input(set_clock k s0)t base scratch M(proj2(Yc9M input(set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End QaYt.
Module QgC.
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
Import QN QT QU Qaa QaN QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaHf Qah Qaw QaHk Qag QaZ QaUn QaUo QaI1 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUp QaHi QaUs Qcm Qan Qas QaUx Qj3 Qag QaD QaVJ QaVD QaVK QaVL Qbg QdV QaHI QaYt.
Lemma Ycvv m1 m2 pl:Ycvs m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->Ycvs m2 pl.
Proof. intros(rows&count&Ptr&Num&Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QaVo Qlh.
Definition Yh6 {F}(start:state 64 F)(si:word 64) :=forall ws,Yn(YcG start)ws ->w2n ws+640<=w2n si.
Theorem Ycvw input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgX d ->evaluate(YgX,d)=(None,c) ->reached Yom c p u ->Yd7 p=true ->exists si pl fin key b,Yh6 start si/\reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycvs(memory b)pl/\Yche b pl fin/\Y7 b/\Yb5 b Yc2 Yc1 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ychx input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YcgO input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yci4 c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YcgR h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3N input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Ycgh start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc39 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAJ si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YciK _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(YckN start d YgX M Base(YG6 _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yn in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycvu input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycvv(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yo by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Ychf c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEy start d YgX M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(YgX,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaj _ _(proj1 mpt_scratch_checks)Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ycgu input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycgu input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
Qed.
End QgC.
Module QaYu.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qdl Qms.
Import Qhi Qgq Qjs Qj0 Qab QaS.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx Qfv QaN Qcm.
Import Qdh Qe2 Qa8 Qac QaS Qdp Qzu QAe Qak Qaz QaW9 QgX Qdl QeZ QF5 QaWD Qgu.
Example state_init_checks_floor:YDZ(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycvx {F}(s t:state 64 F)low rv:mapped s ->YaK low(globals s) ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return rv),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t rv(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YpF YIV root s u YP2 low(proj2 block_record_floor_checks) (proj1 M)state_init_checks_floor Floor At eq_refl)as(bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last rv eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem Ycvy {F}(s u:state 64 F)high:mapped s ->YaK high(globals s) ->reached YcQV s YeB u ->exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(Yckw(panLang.Call(Some(None,None))(strlit "state_init")YFD)YcR0 s YeB u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(Ycl7 z u(proj1(YI _ _ _ _ Init M))Rest)as<-.
destruct(YbM _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Ycvx(set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End QaYu.
Module QaYv.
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
Import QN QT QU Qaa QaN QJ QQ QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qah Qbo QaZ QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVD QaVK Qbg QaVt QaVs QaWB QaWC QaWD Qa8 QaNK QaYt QgC QaYu.
Theorem Ycvz input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists si pl(fin bs:word 64),Yh6 start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaK(w2n fin)(globals u) /\Ycvs(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd7 YeB=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yci3 HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ycvw input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YckQ b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yse v(w2n fin)Yc2 Yc1 out)by(unfold Yse;change(Yse b(w2n fin)Yc2 Yc1 out);unfold Yse;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YckS v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycl4 h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
destruct(Ycl5 db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycvy z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycl6 z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycl7 last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(Ycvv(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yo by lia;lia.
Qed.
End QaYv.
Module QaYw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbg QY QaV Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG Qgo QaV Qbg Qff QgU QhG Qfh Qan QaXB QaVD QaXD Qgb QgC QdV QaYt QaYv.
Theorem Ycw0 input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr si pl key bs arr n,Yh6 start si/\reached QG.entry_call start Yyb h/\ reached Yyb h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\Ycz h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycvs(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Yco1 input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycvz input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(YcoD st sys pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqe st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Yco9 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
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
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu Qw2 QD8 QaKv QaOf QaOe Qah QG Qaw QaKm.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdk Qaz Qa6Q Qak QaOp QaOd QaKx QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaTp QaTr Qfh QaOo QaOe QaOt QaTd QfB QaTo QaUi.
Definition Ycw1(first second:word 64) :DescriptorPairCheck:= {|accept_pair:=fun _ p n=>p=first/\ n=second|}.
Definition YK0 {F}(s:state 64 F)(slot first second:word 64):=memory s slot=Word first/\memory s(slot+n2w 8)%w=Word second.
Lemma Ycw2 {F}(s:state 64 F)slot h first second:YK0 s slot first second<-> @Yg5(Ycw1 first second)F s slot h 1.
Proof.
split.
- intros(P&N)j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first/\memory s(slot+n2w 8)%w=Word second/\first=first/\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p&n&P&N& -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma Ycw3 {F}(row st:state 64 F)key i slot first second:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->YK0 row slot first second ->follows_route[binding_tail;seq_first]Yhf row indexed_set_call st ->YK0 st slot first second.
Proof.
intros C Ix Key Low Room(P&N) (b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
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
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite Yo by lia;lia);exact N.
Qed.
Theorem Ycw4 input ctxt s0 k hdr lower row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhf row ->YcWC row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yod row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YK0 row slot first second ->evaluate(Yhf,row)=(None,t) ->lower<=clock t ->YK0 t slot first second.
Proof.
intros D start Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YcHp _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya1 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhf row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHN _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcVs input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcWA input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcVr start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb1a Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHj setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(join_indexed_root_fields row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcW8 start row Yhf M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YK0 st slot first second)by(apply(Ycw3 row st key(n2w i)slot first second(YJ _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(Ycfp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVt st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
pose proof(tracked_positive_descriptor_setter(pair_check:=Ycw1 first second)start lower M Base)as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h hdr slot 1 ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good(proj1(Ycw2 st slot h first second)Wst)ltac:(lia)Low Ord Order T Call Time)as(_&After).
exact(proj2(Ycw2 mid slot h first second)After).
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
Import QN QT QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y QMc Qak Qae Qgq Qh4 QaSk QaSG.
Definition after_request_encoding:=match YLi with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Ycw5 {F}(s t:state 64 F) (hdr:word 64)ret:mapped s ->YaK(w2n hdr)(globals s) ->evaluate(YLi,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YLi s after_request_encoding u/\ evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\ FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\ Yn u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yy/\Yccm u base n(w2n top) /\ (forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ (forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceI en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a B;apply Older;lia.
Qed.
End QaYy.
Module QaYz.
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
Import Qan QaIo.
Import Parameters.
Import QaTD QaTZ QaTY QaSr Qcm QPO ProtectedGlobal Qac Qas QJ.
Import QaTb QaOT.
Definition Ycw6 {F}(s t:state 64 F) (hdr:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem Ycw7 {F}(s t:state 64 F)h hp hdr live kinds node ret:mapped s ->Y7 s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(Yces s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)as(fr&head&post&next&At&Loop&Stack&Frames&Grow&PH&DH&AH&Older&Exit).
pose proof(YcfF head post h next hdr fr[fr]live kinds(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(YcfD s head _(proj1 M)At Lay)Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_&_&_&_&_&_&Room&_);lia.
Qed.
Theorem Ycw8 {F}root(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start(Yh guestFn_node_rlp)s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros M Low(Runtime&Arena)At Pool Typed In Nd E.
destruct(YcVa root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
pose proof Pool as(_&_&_&Hp&_);destruct(Runtime s hp At Hp)as(Cap&Lay).
destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:Ycw6 en z hdr).
{ apply(Ycw7 en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End QaYz.
Module QaZ0.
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
Import QaSG QCa QCm Qan Qc8 QaY Qad QaIo.
Import list.
Import QaSS Qae Qaz.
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
Import QaSG QCa QCm Qan Qc8 QaY Qad QaIo.
Import Qcm QYn QaN ProtectedGlobal QUo Qaz.
Definition header_keccak_args:list(exp 64):=[Ykf(strlit "pl")64;Ykf(strlit "pl")72;loc "bh"].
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
Import QaSG QCa QCm Qan Qc8 QaY Qad QaIo QaSl Qcm Qae QaYz QaXI QaST.
Theorem Ycw9 {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YK5 s YQQ YTf ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Yccm s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\Ycw6 s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by lia.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycdr entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem YcwA {F}(s t:state 64 F)hdr dst ret:mapped s ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit E.
destruct(YaE(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yh8 _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Ykf(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbM _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Ykf(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Ykf(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yhi s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(Ybmq s u(Ykf(strlit "pl")64)(Ykf(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem YcwB {F}(s t:state 64 F)base hp n rh bh hdr ret:mapped s ->YK5 s YQQ YTf ->Yb5 s Yc2 Yc1 YG ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->Yccm s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(YaE(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(Ycw9 s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G&Tu).
pose proof(Yh8 _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb5 u Yc2 Yc1 YG)by(unfold Yb5;rewrite G;exact Layout).
pose proof(YcwA u t hdr bh ret(YI _ _ _ _ Hash M)LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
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
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ QY Qw2 QaKv.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdM QaOt QaPK Qai.
Import QhG Qaw Qah QaN QaTd Qfh QaS0 QyZ QcZ QaYx QaTs QaUi.
Theorem YcwC input ctxt s0 k head t hdr mark lower arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ytb head ->YcWC head hdr mark ->indexed_root_fields head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->Yod head arr mark n ->n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->YxY start hdr arr) ->w2n hdr<=w2n mark ->YK0 head slot first second ->w2n slot+16<=w2n mark ->YxY start hdr slot ->evaluate(Ytb,head)=(None,t) ->lower<=clock t ->YK0 t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YccA start mark hdr lower M(Yab _ _ _ D)Low Prior Saved)as Writes.
pose proof(descriptor_rows_via_setter input ctxt s0 k hdr lower D(positive_descriptor_setter start lower M(Yab _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached Ytb head Ytb s ->YcWC s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->YK0 s slot first second ->evaluate(Ytb,s)=(None,t) ->YK0 t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhf,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhf,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yhf eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YceL input ctxt s0 k(dec_clock s)hdr arr D M(Yab _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct(YceL input ctxt s0 k(dec_clock s)hdr arr D M(Yab _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))as(key&K&Safe).
destruct(YceL input ctxt s0 k(dec_clock s)hdr slot D M(Yab _ _ _ D)Row(proj1(proj2 Tree))SlotOrder)as(key' &K' &Safe');rewrite K in K';injection K' as<-.
pose proof(Ycw4 input ctxt s0 k hdr lower(dec_clock s)u mark arr n(w2n ix)key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph&Tab&Hm);pose proof(YcWs input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhf eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhf eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv Typed0 Arr Count V Initial Loop).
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
Import Qaf QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qam.
Import lemmas.
Import QmQ.
Import Parameters.
Import Qan Qcm QaP Qaa QmQ QaH Qf1.
Import QaX QAd QaM Qax QcG Qan Qam QQ QbJ QaY QfB QaT.
Import SourceSemantics.
Import QfB QaD.
Local Opaque guestAst Yi evaluate.
Import QaOP QPO QyZ.
Import QYn QaN ProtectedGlobal QaY QaH.
Definition publish_root_digest:=match YcVU with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Import Qbw Qae Qax QaOQ QaM QaOS QMc QnV Q0y.
Import QaSr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Definition allocate_root_digest:=match YcVU with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import QaYz QaTb.
Theorem YcwD {F}(s t:state 64 F)hdr node dst len ret:code s=Yi ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(Yh8 _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbS u v _(Var Local(strlit "h"))_ dst(Ybh u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Ymd v t _ _ _ Dv Done)as[-> ->].
intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(Ybmq s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
Theorem YcwE {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yi ->Yb5 s Yc2 Yc1 YG ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdU(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yn s p)in Gp;unfold Yn in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en Yc2 Yc1 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc2));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc1));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(YcwD en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite(K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.
Theorem YcwF {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start YcVU s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->evaluate(YcVU,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycw8 root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(YcfI root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yo;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(YcwE after last hdr node next ptr len ret(YJ _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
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
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ Qan QaP QeT QHd.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QcG Qan QQ QbJ QfB QaT.
Import SourceSemantics.
Import QeT QHd QfB QaD.
Local Opaque guestAst Yi evaluate.
Import QaOF QPO QBh Qdk Qn3 Qaz QaOV Qak.
Import QMc QaTb QaOP QaSr QaZ2 QaYz QaTc.
Theorem YcwG {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start(Yh guestFn_node_hash)s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycw6 s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yw2 s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVU en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycw6 en last hdr);apply(YcwF root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Definition YcwH {F}(s t:state 64 F)(hdr dst:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr -> (w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem YcwI {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start nonempty_root_hash s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YcwH s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycw6 en z hdr).
{ exact(YcwG root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaE copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Ymd u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
pose proof(QeT.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YcwJ {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->YcfH origin start ->reached origin start(Yh guestFn_mpt_root)s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YcwH s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit T E.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFV s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ym2 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YcwI origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.
Theorem YcwK {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->YcfH origin start ->reached origin start index_root_tail s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YcwH s t hdr dst.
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
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(Ykw _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcwJ origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(YaE(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVM(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Ymd released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QaZ3.
Module QaZ4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ Qan QaP Qui Qaa QaS.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QY Qui QaS QaKt QaKv QcG Qan QQ QbJ Qaw QfB QaT Qah Qac.
Import SourceSemantics.
Import QfB.
Local Opaque guestAst Yi evaluate.
Import QBh QyZ QnV Q0y QaOV QaKv QMc Qak QaS0 QaOt QUa QaKt Qae Qui Qd6.
Import QaTd Qai Qgq QaYx QaZ1 QaZ3 QaTe QhJ QhG QaTn QaUj.
Theorem YcwL input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y5n s initial arr n ->(0<n ->YxY start hdr arr) ->YxY start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n initial ->YK0 s slot first second ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst -> (w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YK0 t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe Look)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFR inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHh start u M B(reached_trans _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:Ycz u hdr).
{ apply(Yqe s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Ytb index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytb,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ Ytb eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcWC head hdr mark).
{ split;[exact(YcJm u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s Ytb head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YccB input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi&Arr0&N0&Bound&Size&V0).
unfold Yn in Hi;rewrite Hp in Hi;injection Hi as<-.
assert(Call:Y5n s mark arr n)by(unfold Y5n;auto 8).
destruct(Ycfg s head mark arr n Call Keys Old)as(Ah&Nh&Vh).
assert(Phead:YK0 head slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yo by(pose proof(w2n_lt mark);lia));lia. }
pose proof(YcwC input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv(empty_index_root_fields head mark Owned)Ah Nh Vh Bound Size Order Low Phead ltac:(lia)SlotOrder Loop Clk)as Ppost.
pose proof(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:Ycz post mark)by(apply(Yqe post post hdr mark Tpost Low);auto).
assert(EndFrame:YcwH post final mark dst).
{ apply(YcwK index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (YcfP start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybf(strlit "out")Ytb eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybf(strlit "mark")Ytb eq_refl head post None Loop Logic.I);exact Mark. }
change(YK0 final slot first second);destruct Ppost as(P1&P2);split;rewrite EndFrame;try assumption;try(rewrite Yo by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem YcwM input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y5n s initial arr n ->(0<n ->YxY start hdr arr) ->YxY start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YK0 s slot first second ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YK0 t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark&Hp&Low&Cap).
destruct Call as(Initial&Rest);unfold Yn in Initial,Hp;rewrite Hp in Initial;injection Initial as<-.
eapply(YcwL input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End QaZ4.
Module QaZ5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG Qan QQ QbJ QaY QaT Qah.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qdk Qaz Qai Qak Qae QaS1 QhY QhB Qgq QhG QaTe QhJ Qfh QaZ4 QaYx QaUj.
Theorem YcwN input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaK(w2n hdr)(globals pre) ->Ycz pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->Yn pre mark ->eval pre(Ykf(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykf(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->YxY start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YxY start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YK0 pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre Yxx b/\ evaluate(Yxx,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaK(w2n hdr)(globals b) /\locals b=locals pre/\Ycz b hdr/\YK0 b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)Yxx pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre Yxx b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yh8 _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(YccD pre b YcUh(w2n hdr)C Floor Call)|]]]].
split;[exact(Yh8 _ _ _ _ Call)|].
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykf(strlit "pl")32;Ykf(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y5n entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(YcfQ input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YcwM input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QaZ5.
Module QaZ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan QaP Qaa QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QY QaS QcG Qan QQ QbJ QaT Qah Qac.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qdk Qaz Qai Qak QaS1 QhB Qgq Qh4 QhG QhJ QaTk QaYx QaZ4.
Theorem YcwO input ctxt s0 k s t hdr wd(n:N)ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yxx s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->eval s(Ykf(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YxY start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YK0 s slot first second ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yxx s YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\YK0 u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycfh s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)as(base&top&b&last&Hit&Phase&Arr&Nn&Wb&Hp&Before&Range&Limit&Prefix&Old&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")args)YLi b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached Yxx s YLi u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Yw5 _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaK(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(YccD b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y5n entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(Ycff b base top n Prefix);[destruct Tab as(bs&tab&_&_&L&Lo&Hi&_);lia|exact Limit]. }
assert(Pb:YK0 b slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yo by(pose proof(w2n_lt hdr);lia));lia. }
eapply(YcwM input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields(fun _=>or_introl Before)SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaZ6.
Module QaZ7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG Qan QQ QbJ QaT Qah Qac.
Import SourceSemantics.
Import QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qaz Qai QhB Qgq Qh4 QaSh QhG QaTe QhJ.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y5n entry mark arr n ->(0<n ->YxY start hdr arr) ->matched_builder_result entry hdr lower.
Import QaUl QaSh QaZ6 QaYx QhG.
Theorem YcwP input ctxt s0 k s t hdr wd ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yxx s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YxY start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YK0 s slot first second ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yxx s YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\YK0 u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YceF s t hdr wd ret Ms Floor W E)as(base&top&count&b&last&Hit&Phase&Read&Arr&Nn&Wb&Hp&Range&Limit&_).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")args)YLi b last ret eq_refl Phase)as(u&Call&Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "slice_arr")base/\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(YcgK entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(YcwO input ctxt s0 k s t hdr wd(w2n count)ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QaZ7.
Module QaZ8.
Import QaW Qai Qaa Qh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qaa QcG Qec Qac Qhp Qic QgU Qit Qh1 Qiv Qio Qh5 Qiw QhG QhJ Qfh QgJ QhY Qan QaZ5 QaYx QaN QU QaZ7.
Theorem YcwQ input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->YK0 en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YxY start hdr slot ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists pre b last,reached Ygh en indexed_transactions pre/\reached indexed_transactions pre YLi b/\evaluate(YLi,b)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals b) /\YK0 b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V(Row0&Num0)SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcUE start en M(Yab _ _ _ D)Site)as Layout.
destruct(Ycdb en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcUB en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(Ycdc p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(YccL en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(Ycda en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&B).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YceK en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
destruct(Ycfk pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:Yod pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Ypl in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yo;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycfd hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaP _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:YK0 pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite Yo by(pose proof(w2n_lt hdr);lia));lia. }
destruct(YcwN input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(YcwP input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))as(u&last' &More&Finish&Fl&Pu).
exists pre,u,last';split;[exact To|split;[exact(reached_trans _ _ _ _ _ _ Path More)|auto]].
Qed.
End QaZ8.
Module QaZ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa QcG Qec Qac Qaj Qan Qh1 Qai QaSl QaXF QaXG QaXH QaXK QgU Qfv QaN QhG Qfh QaYx QaYy QaZ0 QaZ8.
Theorem YcwR input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->YK0 en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YxY start hdr slot ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->YK0 fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YcwQ input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)as(pre&b&lastb&To&Hit&Phase&Fb&After).
pose proof(reached_trans _ _ _ _ _ _ To Hit)as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(Ycw5 b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)as(base&hp&m&u&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&_&Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ Hit HitU)as PU.
pose proof(YcoM pre u(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(YcoU true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(YcoU false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
pose proof(YcwB u lastu base hp m rh bh hdr ret(path_mapped _ _ _ _ M Us) (YcoI start u M(Yab _ _ _ D)Us)(YcoJ start u M(Yab _ _ _ D)Us)Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix ltac:(lia)U)as Out.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YV2 YcoK YccK Closed Ygh Spine en u after_request_encoding(proj1 Me) (reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(Ysm _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yx in Data;injection Data as Mem G.
destruct After as(P&N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite Yo by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End QaZ9.
Module QaZA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qaj QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qgo Qac Qaj QgU QaVD Qa8 QcY Qay Qgd QaX QeA Qbp Qcz.
Definition YcwS:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition YcwT(p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:unique_route YcwS YcwT YeB Yyb/\ spine_check YcwS YcwT YcwT YeB=true/\ Qaj.Ymo no_reads(before_mark YcwT YeB)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcwU input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyb h ->exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yn h hp/\ w2n(YD bs)+64<=w2n hp/\Ysy h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct header_scan_checked as(U&Check&Read).
destruct(YeO _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YclK input ctxt s0 k st D Origin)as(bs&hp&G&H&Bound&Layout).
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Ygj _(@YhD _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact Bound|]]].
apply(YclJ st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaZA.
Module QaZB.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ Qgj QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qdh QcG Qgo QgL Qec Qbo Qac Qak QeS QgU QhG Qan QaJ Qix Qcr QgC QaYw QaZ9 QaYt QaZA Qgd Qay.
Theorem YcwV input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists h hdr ret fin si pl bs,Yh6 start si/\reached QG.entry_call start Yyb h/\ let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\ YaK(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\Ycz out hdr/\memory out si=Word pl/\Ycvs(memory out)pl/\w2n(YD bs)+64<=w2n hdr/\Ysy out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycw0 input ctxt s0 k sys D Root)as(h&hp&si&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(YcwU input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yn in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygh,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaS _ _(proj1 header_excludes_system)Ygh(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Ygh,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start Ygh entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(Yay _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YxY start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(YcwR input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(YcoX entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(Ygh,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs|].
split;[exact(YcoW input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(Ycvv(memory h)(memory fin)pl Slice);intros off[->| ->];apply Keep;rewrite Yo;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(YclJ h _ bs Layout).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros a Lo Top;apply Keep;lia.
Qed.
End QaZB.
Module QaZC.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qdh QcG QgL Qac QgU Qan Qas QiE QiF Qg7 QaD Qgb QaZB QgC QaYt.
Definition YcwW {F}(s:state 64 F)(si pl:word 64) :=memory s si=Word pl/\Ycvs(memory s)pl.
Lemma YcwX {F}(s t:state 64 F)si pl(hi:word 64):YcwW s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi -> (forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->YcwW t si pl.
Proof.
intros(Obj&Slice)Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(Ycvv(memory s)(memory t)pl Slice);intros off[->| ->];apply Keep;rewrite Yo;pose proof(w2n_lt hi);lia.
Qed.
Import Qgd Qay.
Theorem YcwY input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists s hdr si pl bs,reached QG.entry_call start Yno s/\reached Yno s(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 s/\YaK(w2n hdr)(globals s) /\Ycz s hdr/\Ya s(strlit "si")si/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yh6 start si/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcwW s si pl/\w2n(YD bs)+64<=w2n hdr/\Ysy s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcwV input ctxt s0 k sys lower D Sys Cut Prior Saved)as(h&hdr&ret&fin&si&pl&bs&Digit&Bind&At&End&Si&Front&Gap&PlHi&BsHi&Floor&Bs&Tab&Obj&Slice&KeyEnd&Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip YpZ)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(YcoB panLang.Skip YpZ out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ycqd start out sys hdr lower M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(Ycqg start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yaj _ _(proj1 block_pointer_after_init)Yno last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(YcwX out last si pl hdr(conj Obj Slice)Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(YclJ out last bs Group).
+rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QaZC.
Module QaZD.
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
Import QJ QlJ Qav Qc4 ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import Qj3 Qlq Qbo QG QdV Qlh Qel Qa8.
Example validation_before_workspace_exclusion:List.forallb(YaG(YkW "validate_header")Ydu)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcwZ {F} a b(s u:state 64 F)p:code s=Yi ->YkW "validate_header" (Seq a b)=false ->excludes_site(YkW "validate_header")Ydu a=true ->YkW "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem Ycwa {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->YkW "validate_header" p=true ->reached QG.entry_call start p u ->exists ws,Yn(YcG start)ws/\FLOOKUP(globals u)Yh2=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcwZ Ygu _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(YcwZ Yne _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcwZ YnI _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcwZ mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcwZ YDX _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybed after_workspace)e p u)in T5.
destruct(YcwZ Ybed _ e u p(proj1 Me)eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y0L,a)=(None,e))by(unfold Y0L;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(Ybeh _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yh2=Some(ValWord(n2w 0))).
{ rewrite(Ybei Y0L _ _(proj1 Ma)eq_refl Before),(Ybei Ygu entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybef e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcG;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QaZD.
Module QaZE.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ Qdk Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcG Qbo Qac Qak QeS QgU Qan QaD Qgb QiD Qia Qaz Qlh QaZC QaZD QaY6 Qgd Qay.
Theorem Ycwb input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hdr si pl bs,reached QG.entry_call start Yox out/\reached Yox out(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals out) /\Ycz out hdr/\Ya out(strlit "si")si/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcwW out si pl/\w2n(YD bs)+64<=w2n hdr/\Ysy out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcwY input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T&Si&B&Digit&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycwa start s Yno M(Yab _ _ _ D) (YG6 _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycqt start s M(Yab _ _ _ D)Visit)as Sc.
change(reached(Seq YIN Yox)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaS _ _(proj1 header_excludes_system)YIN _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIN,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxF,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxF en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Normal)]]. }
assert(Writes:Ycqo en ws)by(exact(Ycsq start en ws M At W)).
destruct(Ycqp en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(Ycqq en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yap _ _(proj1 block_pointer_after_init)(YxF,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
*apply(YcwX s(set_locals(locals s)mid)si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
*apply(YclJ s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End QaZE.
Module QaZF.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qby Qgj QbE QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh QcG Qac QgU Qan QaJ QaD Qiy QhV QhW Qbp Qcz QeA Qby Qag Qdd Qc8 QaZC QaZE Qgb Qgd Qay.
Theorem Ycwc input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr si pl bs,reached QG.entry_call start Yzg t/\reached Yzg t(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals t) /\Ycz t hdr/\Ya t(strlit "si")si/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\YcwW t si pl/\w2n(YD bs)+64<=w2n hdr/\Ysy t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycwb input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Site&Next& (floor&Ptr&Low&High) &Table&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycsu start s lower M(Yab _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycss _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdG _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y4N)Yox s Yzg t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y4N(YkW "execute_block")Yaul Yzg)by(exact(proj2(proj2 U))).
rewrite(YmY _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(YkW "execute_block")Yox,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycp8 s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yql _(Ytj _)_(YbJE _) (before_mark(YkW "execute_block")Yox)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqe s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold Ya;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+apply(YcwX s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+apply(YclJ s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End QaZF.
Module Qfs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QZ.
Open Scope N_scope.
Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=Ya s(strlit "pl")pl/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl/\w2n pl+64<=w2n bs/\ sourceBase<=w2n rows/\w2n rows+44*w2n n<=w2n bs/\Yj s pl 48=panSem.Word rows/\Yj s pl 56=panSem.Word n.
End Qfs.
Module QaZG.
Import Qab Qbc Qdc Qai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QY Qgj QbE QaX QG.
Import SourceSemantics.
Import QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG Qbo Qak QgU QaD QbX QeS QaZF QaZC Qc8 Qec Qfs Qb7 QaN QZ.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:Ya entry(strlit "si")si ->YcwW entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached Yi5 entry(Yh guestFn_process_unchecked_system_transaction)sys ->exists s rows n,reached Yi5 entry Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\ Yl s=Yl entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>destruct(Yhi _ _ _ Read)as(w& ->);destruct(YMu _ _ _ _ Read)as(x&X&W);unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya4 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaT]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qgd Qay.
Theorem Ycwd input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists s hdr pl rows n bs,reached QG.entry_call start Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals s) /\Ycz s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YD bs)+64<=w2n hdr/\Ysy s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycwc input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq YoY Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi5,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yi5 entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(Ysy(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaK(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+change(Ycz(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaS _ _(proj1 header_excludes_system)Yauo _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaZG.
Module QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY Qgj QbE QaX QG.
Import SourceSemantics.
Import QaT Qaa Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qam Qaa Qbo.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX Qb7 Qid Qiu Qfs QaY7 QaP Qhw QaM Qdx.
Lemma Ycwe {F}(s t:state 64 F)pl rows n bs:withdrawal_inputs s pl rows n bs ->FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,w2n a+8<=w2n bs ->memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros(P&B&Lo&Hi&R&N&X&Y)L G W;split;[unfold Ya;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold Yj in*;rewrite !W by(rewrite Yo;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition Ycwf {F}(s t:state 64 F)(hdr:word 64):=FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\ FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma Ycwg {F}(s u t:state 64 F)hdr:Ycwf s u hdr ->Ycwf u t hdr ->Ycwf s t hdr.
Proof. intros(P&B&M)(Q&C&N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition Ycwh(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YJA s hdr bo ->reached p s sysbody sys ->exists t,reached p s YvR t/\reached YvR t sysbody sys/\YJA t hdr bo/\Ycwf s t hdr.
Lemma Ycwi:Ycwh YvR.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma Ycwj off value q:off<88 ->Ycwh q ->Ycwh(Seq(Store(YfK(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaS _ _(proj1 header_excludes_system) (Store(YfK(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(Yct2 _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(YI _ _ _ _ E M)as Map;set(after:=st)in*end.
assert(Wt:Ycwf s after hdr).
{ destruct Layout as(Bo&Low& (hp&H&End&Cap) &Tab);destruct(Ybl _ _ _ _ Run)as(L&G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(YsW s after(YfK(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdJ _ _ _ _ Bo));[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Ycwg _ _ _ _ Wt Last)))].
Qed.
Lemma Ycwk k key sh args q:YWV(YO0 k)=true ->key<>strlit "pl" ->Ycwh q ->Ycwh(DecCall key sh(YO0 k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaS _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Yct1 k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YI _ _ _ _ E M)as Map;pose proof(Yct0 k _ _ _ _ _ _ _(proj1 M)C E)as G;destruct(Ycsy k _ _ _ _ _ _ _(w2n bo+88)(Ycsz(w2n bo+88)(memory s))M C(proj1(proj2(proj2 Layout)))ltac:(auto)ltac:(intros a A;reflexivity)E)as(_&Mem)end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in*end.
assert(Wt:Ycwf s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t&At&Reach&LayoutT&Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Ycwg _ _ _ _ Wt Last)))].
Qed.
Theorem Ycwl:Ycwh YsF.
Proof. repeat first[apply Ycwi|apply Ycwj;[vm_compute;reflexivity|]|apply(Ycwk BlockAllocate);[reflexivity|discriminate|]|apply(Ycwk BlockList);[reflexivity|discriminate|]]. Qed.
End QiR.
Module QaZH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qb7 QaXO QTx QaRa Qas Qcm Qfs Qab Qc8 QiR.
Lemma Ycwm {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->evaluate(YtA,s)=(None,a) ->evaluate(Yqt,a)=(None,t) ->Ycwf s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YI _ _ _ _ Alloc M)as Ma.
destruct(Ytl s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(YcbC s a(strlit "bo")88(proj1 M)Alloc)as Mem.
assert(La:locals a=locals s)by exact(Yauj _ _ _ _ _ Alloc).
destruct(YbM _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y65 a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac hp(n2w 88)));lia)Body)as(Globals&Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma Ycwn {F}(s a t:state 64 F)pl rows n bs hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n bs<=w2n hp ->withdrawal_inputs s pl rows n bs ->evaluate(YtA,s)=(None,a) ->evaluate(Yqt,a)=(None,t) ->withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(Ycwm s a t bs hp fp sp M P O Low Alloc Clear)as(Pl&Bs&Keep).
exact(Ycwe s t pl rows n bs W Pl Bs Keep).
Qed.
End QaZH.
Module Qi4.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QbE QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QcG Qbo Qac QgU QaJ Qas QbX QeS QaY9 Qb7 Qcj Qai QBf Qsu QaZG QaZH Qfs QFQ Qaa Qad QaXO QaK.
Import alignment.
Import QiU.
Import Qgd Qay.
Theorem Ycwo input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr bo hp fp sp pl rows n bs,reached QG.entry_call start YsF t/\reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbA hp fp sp/\Ycz t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yao t bo 64(n2w 0) /\w2n(YD bs)+64<=w2n hdr/\Ysy t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycwd input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&pl&rows&n&bs&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(Yld Yig start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yab _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtA(Seq Yqt YsF))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya4 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YtA _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)Yqt _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtA,_)=(None,_),B:evaluate(Yqt,_)=(None,_) |- _=>destruct(Yct9 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(Ycwn _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ycwm _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yac bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtA,s)=(None,?allocated),Clear:evaluate(Yqt,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(YctJ allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yao t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;lia).
apply Y5l;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:Ysy t bs).
{ apply(YclJ s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qi4.
Module Qf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX Qfw Qiu Qfq Qiy QbX Qas QBf Qsu Qb2 QiR.
Import alignment.
Definition YT3 {F}(s:state 64 F)(floor:N):=exists lo buf stop,floor<=w2n lo/\Yn s stop/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf builder_rows.
Lemma Ycwp {F}(s t:state 64 F)floor:mapped s ->Y7 s ->YaK floor(globals s) ->evaluate(YOZ,s)=(None,t) ->YT3 t floor/\exists lo,floor<=w2n lo/\Ycwf s t lo.
Proof.
intros M(hp&fp&sp&P&O) (old&Ptr&End&Hi)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YctG en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&BufAl&Space&Buf&Tables&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yap _ YTR _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End Qf3.
Module QaZI.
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
Import QGk QaY QaDB Qd8 Qk1 Qaz QeT.
Definition Ycwq source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem Ycwr {F}(s t:state 64 F)blob len source length:mapped s ->Ya s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->evaluate((Ycwq source length),s)=(None,t) ->w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdS s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yo;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YBQ(Ycwq source length)eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(Yh8 _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbiZ _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbhM en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(QeT.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (source)length(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaZI.
Module QaZJ.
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
Import Qad Qae Qaz QaZI QaD Qaa QJ QU.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition Ycws:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition Ycwt:=match append_body with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition Ycwu:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(Ycwq(loc "data")(loc "n"))Ycwt).
Lemma Ycwv {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem Ycww {F}(s t:state 64 F)hp len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->evaluate(append_body,s)=(Some(panSem.Return ret),t) ->exists(pub fin:state 64 F)(next:word 64),evaluate(Ycwt,pub)=(Some(panSem.Return ret),fin) /\ memory t=memory fin/\globals t=globals fin/\globals pub=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs pub=memaddrs s/\be pub=be s/\ Ya pub(strlit "blob")hp/\Ya pub(strlit "n")len/\ w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yy/\ forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s Ycws=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(Ybh s _ _(n2w 8)Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[Ycws]Ycwu,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z size val(proj1 M)eq_refl Call)as(p&Ptr&Bound&Limit& -> &Mem&Gb)end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(Lb:locals b=locals s|+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s|+(strlit "heap_ptr",ValWord(Yac hp size)))in Gb.
destruct(YdE(StoreByte(loc "blob")(loc "type_byte"))_ _ _ _(fun a b w=>Ycwv a b _ _ w)Payload)as(u&Tag&More).
destruct(YaE(Ycwq(loc "data")(loc "n"))_ _ _ _ eq_refl More)as(pub&Copy&End).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YFR(loc "blob")(loc "type_byte")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&TagFrame).
assert(Bu:Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(Ycwr u pub hp len(loc "data")(loc "n")(YI _ _ _ _ Tag Mb)Bu Nu Hi Copy)as(Small&Lp&Gp&CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply Yo;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(Yac hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(YI _ _ _ _ Copy(YI _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold Ya;rewrite Lp;exact Bu|split;[unfold Ya;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaZJ.
Module QaZK.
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
Import QaM QaH QaZ Qa1 Qbc QaZJ QaK QaT Qam Qab QZ.
Lemma Ycwx {F}(s:state 64 F)bo off w:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo off w ->eval s(Ybb(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D&W);unfold Ybb;cbn[eval];rewrite(YdJ _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(Yj s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition Ycwy(extra:bool):exp 64:=Op asm.Add([Ybb(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then[Const(n2w 8)]else[]).
Lemma Ycwz {F}(s:state 64 F)bo base idx extra:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 56 base ->Ya s(strlit "k")idx ->let slot:=(base+idx*n2w 16)%w in eval s(Ycwy extra)=Some(ValWord(if extra then(slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(Ycwx _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc Ycwy List.app eval extra.OPT_MMAP];rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Ycx0 {F}(s t:state 64 F)bo base idx blob bytes rv:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 56 base ->Yao s bo 64 idx ->Ya s(strlit "blob")blob ->Ya s(strlit "n")bytes ->let slot:=(base+idx*n2w 16)%w in(bo+n2w 56)%w<>slot ->evaluate(Ycwt,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Writes& ->).
change(eval s(Ybb(strlit "bo")64)=Some v)in Read;rewrite(Ycwx _ _ _ _ B Count)in Read;injection Read as<-.
set(b:=set_var(strlit "k")(ValWord idx)s)in*.
assert(Id:Ya b(strlit "k")idx)by apply YaT.
destruct(YcY _ _ _ _ _ _ Writes)as(u&S0&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(z&S8&More).
destruct(YcY _ _ _ _ _ _ More)as(last&SN&End).
destruct(Ybl _ _ _ _ S0)as(Lu&Gu);destruct(Ybl _ _ _ _ S8)as(Lz&Gz);destruct(Ybl _ _ _ _ SN)as(Lw&Gw).
assert(BlobB:Ya b(strlit "blob")blob)by(apply Yat;[discriminate|exact Blob]).
destruct(YbS _ _ _(loc "blob")_ _(Ycwz b bo base idx false B Array Id)BlobB S0)as(_&W0&F0).
assert(Au:Yao u bo 56 base).
{ destruct Array as(D&W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold Yj;rewrite F0 by exact Apart;exact W]. }
assert(Nu:Ya u(strlit "n")bytes)by(unfold Ya;rewrite Lu;apply Yat;[discriminate|exact Nn]).
destruct(YbS _ _ _ _ _ _(Ycwz u bo base idx true ltac:(rewrite Gu;exact B)Au ltac:(unfold Ya;rewrite Lu;exact Id)) (Ybh u _ _(n2w 1)Nu)S8)as(_&W8&F8).
destruct(YbS _ _ _ _ _ _(YdJ z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (Ybh z _ _(n2w 1)ltac:(unfold Ya;rewrite Lz,Lu;exact Id))SN)as(_&Wn&Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End QaZK.
