From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0039 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0002 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0047 ProofBatch0042 ProofBatch0028 ProofBatch0021 ProofBatch0052 ProofBatch0053 ProofBatch0020 ProofBatch0010 ProofBatch0061 ProofBatch0075 ProofBatch0060 ProofBatch0054 ProofBatch0059 ProofBatch0014 ProofBatch0045 ProofBatch0044 ProofBatch0026 ProofBatch0049 ProofBatch0022 ProofBatch0004 ProofBatch0055 ProofBatch0008 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0041 ProofBatch0069 ProofBatch0067 ProofBatch0068 ProofBatch0074 ProofBatch0073 ProofBatch0070 ProofBatch0051 ProofBatch0057 ProofBatch0065 ProofBatch0056 ProofBatch0064 ProofBatch0062 ProofBatch0043 ProofBatch0058 ProofBatch0072 ProofBatch0063 ProofBatch0071 ProofBatch0050.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qb1f.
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
Import QaB QeC Qgi QaX Q7Z QaXz Qgz Qg7 Qhp Qmr QaY8 Qab QaG QY Qhh QbT QaQ Qak Qad Qae Qbm Qbc QhV QmO QDX QJy Qb1d QagJ QaZH QhR Qd7 QZ Qai QaM Qb1e Qb2 QhX Qdw Qlg.
Lemma Yek5 {F}(s sys:state 64 F)bo limit fields:mapped s ->(forall off v,List.In(off,v)fields ->off<=64) ->Yof s bo limit fields ->reached YcxW s sysbody sys ->exists t,reached YcxW s Yww t/\reached Yww t sysbody sys/\Yof t bo limit fields.
Proof.
intros M Older L R.
set(tail:=Seq(Store(Yfs(strlit "bo")80)(Var Local(strlit "ntx")))Yww).
destruct(YcxT BlockList(strlit "rls")_ 72 tail s sys bo _ fields M eq_refl ltac:(lia)ltac:(intros j x I;specialize(Older j x I);lia)L R)as(u&_&A&Rest&Lu&_).
destruct(YcxL u sys(Store(Yfs(strlit "bo")80)(Var Local(strlit "ntx")))Yww ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t&StoreRun&Next&Visit).
exists t;split;[eapply Yn;[exact A|exact Visit]|split;[exact Next|]].
apply(YcxQ u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x I;specialize(Older j x I);lia)StoreRun).
Qed.
Theorem Yek6 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists pub b bo rcs req count,reached QG.entry_call start YtQ pub/\Ya pub(strlit "ntx")count/\
reached QG.entry_call start YaV b/\reached YaV b sysbody sys/\
w2n bo+88<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n req/\
Yof b bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved.
destruct(Yek4 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(pub&t&bo&rcs&req&count&Pub&Count&T&Rest&Space&EndSize&Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yek5 t sys bo(w2n req+128) [(56,req);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M T)ltac:(intros off v[E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Fields Rest)as(b&B&Next&Fb).
pose proof(Yn _ _ _ _ _ _ T B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(Ycxb _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&next&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists pub,_,bo,rcs,req,count;split;[exact Pub|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Space(conj EndSize AfterFields)))]]].
Qed.
End Qb1f.
Module Qb1g.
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
Import QaB QeC Qgi QaX Q7Z QaXz Qgz Qg7 Qhp Qmr QaY8 Qab QaG QY Qhh QbT Qb2 Qd7 QhR QaQ Qak Qad Qae Qbm Qbc QhV QmO QDX QJy QTd Qzm Qf7 Qb1d Qb1c QaL.
Lemma Yek7 {F} key off q(s sys:state 64 F)bo limit fields:let cmd:=DecCall key One(strlit "lst_new")YdXS(YcxS key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->Yof s bo limit fields ->reached cmd s sysbody sys ->exists t l data,reached cmd s q t/\reached q t sysbody sys/\limit<=w2n l/\w2n l+24<=w2n data/\
Yof t bo(w2n data+128)((off,l)::fields) /\Yfg t l data 0 16/\ Yejz s t key bo limit.
Proof.
intros cmd M Bound Apart L Path.
destruct(YcxR BlockList key YdXS(YcxS key off q)s sys M eq_refl Path)as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(YcxO BlockList s fin YdXS pc ls sh(ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>Yek0 BlockList key YdXS pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct(YdXY s pc ls sh(proj1 M)Ent)as(-> &State);rewrite State in Run.
destruct L as(_&Base& (l&Ptr&Low&Max) &_).
destruct(YdL3(YdXX s)fin l(ValWord value)(proj1 M)Ptr Max Run)as(esz&cap&Esz&Cap&Next&Room&Eq&Head&Words).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as<-;injection Cap as<-;injection Eq as ->.
set(data:=Yab l(n2w 24))in*;set(top:=Yab data(n2w 128))in*.
change(Yo fin top)in Next;change(w2n data+128<=w2n top<=w2n Yz)in Room.
set(st:=set_var key(ValWord l)(set_locals(locals s)fin))in*.
assert(Ls:Yof st bo(w2n data+128)fields).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[exists top;exact(conj Next Room)|exact Fields]]]. }
destruct(YcxL st sys(Store(Yfs(strlit "bo")off)(Var Local key))q
ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(t&Write&More&Visit).
destruct(YcxP st t bo _ fields off(Var Local key)l Ls ltac:(apply YaS)ltac:(lia)Apart Write)as((B&Fit&Floor&Old) &New).
destruct(YbK st t _(Var Local key)_ l(YdC _ _ _ _(proj1 Ls))ltac:(apply YaS)Write)as(_&_&Preserve).
exists t,l,data;split;[exact(Yn _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Low|split;[exact(proj1 Head)|split]]]].
- split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v[Pair|In];[injection Pair as<- <-;exact(conj Bound New)|exact(Old j v In)].
- split;[|exact(Protect t Write)].
assert(Frame:forall i,i+8<=24 ->Yj t l i=Yj fin l i).
{ intros i I;unfold Yj;apply Preserve;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt top);lia);lia. }
destruct Words as(Data&Count&Capacity);split;[rewrite Frame by lia;exact Data|split;rewrite Frame by lia;assumption].
Qed.
Definition Yek8:=Seq(Store(Yfs(strlit "bo")80) (Var Local(strlit "ntx")))Yww.
Lemma Yek9 {F}(s t:state 64 F)key bo limit l data count cap:Yejz s t key bo limit ->w2n bo+88<=w2n l ->w2n l+24<=limit ->limit<dimword 64 ->Yfg s l data count cap ->Yfg t l data count cap.
Proof.
intros(_&Keep)Lo Hi Fit(D&N&C).
assert(E:forall i,i+8<=24 ->Yj t l i=Yj s l i).
{ intros i I;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
split;[rewrite E by lia;exact D|split;rewrite E by lia;assumption].
Qed.
Theorem YekA {F}(s sys:state 64 F)bo:mapped s ->Yof s bo(w2n bo+88)[(64,n2w 0)] ->reached Ysj s sysbody sys ->exists pub t rcs req count logs logdata stable data,reached Ysj s YtQ pub/\ reached YtQ pub sysbody sys/\Ya pub(strlit "ntx")count/\
reached Ysj s Yww t/\reached Yww t sysbody sys/\
w2n bo+88<=w2n rcs/\w2n rcs+w2n(YGQ count)<=w2n logs/\
w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n req/\
w2n req+128<=w2n stable/\w2n stable+24<=w2n data/\
Yof t bo(w2n data+128)[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
Yfg t logs logdata 0 16/\ Yfg t stable data 0 16/\
Yan t bo 80 count.
Proof.
intros M L Path.
destruct(YcxT BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub&_&A&Ar&La&_).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[Ycqi]=Some vs ->exists bytes,
(exists n,Ya pub(strlit "ntx")n/\bytes=YGQ n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(Ycql pub vs Args)as(n&Ntx& ->);exists(YGQ n);eauto. }
destruct(Yek1(strlit "rcs")[Ycqi]32 _ pub sys bo _[(64,n2w 0)]_(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)as(b&rcs&bytes&B&Br& (n&Ntx& ->) &Space&Lb&F1).
pose proof(Yn _ _ _ _ _ _ A B)as AB.
destruct(Yek7(strlit "logs")40 YcxU b sys bo _[(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&logs&logdata&C&Cr&Logs&Logdata&Lc&Vc&F2).
pose proof(Yn _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128/\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as<-;eauto. }
destruct(Yek1(strlit "reqs")req_args 56 YcxW c sys bo _[(40,logs);(32,rcs);(64,n2w 0)]_(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j x[E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)as(u&req&bytes&U&Ur& -> &Req&Lu&F3).
pose proof(Yn _ _ _ _ _ _ AC U)as AU.
destruct(Yek7(strlit "rls")72 Yek8 u sys bo _[(56,req);(40,logs);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M AU)ltac:(lia)ltac:(intros j x[E|[E|[E|[E|[]]]]];apply(f_equal fst)in E;cbn in E;lia)Lu Ur)as(v&stable&data&V&Vr&Stable&Data&Lv&Sv&F4).
pose proof(Yn _ _ _ _ _ _ AU V)as AV.
destruct(YcxL v sys(Store(Yfs(strlit "bo")80)(Var Local(strlit "ntx")))Yww ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M AV)Vr)as(t&Write&More&Visit).
change(w2n req+128<=w2n stable)in Stable.
change(Yejz u v(strlit "rls")bo(w2n req+128))in F4.
assert(Nv:Ya v(strlit "ntx")n).
{ apply(proj1 F4);[discriminate|apply(proj1 F3);[discriminate|apply(proj1 F2);[discriminate|apply(proj1 F1);[discriminate|exact Ntx]]]]. }
destruct(YcxP v t bo _[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]80(Var Local(strlit "ntx"))n Lv Nv ltac:(lia)ltac:(intros j x[E|[E|[E|[E|[E|[]]]]]];apply(f_equal fst)in E;cbn in E;lia)Write)as(Lt&CountSlot).
destruct(YbK v t _(Var Local(strlit "ntx"))_ n(YdC _ _ _ _(proj1 Lv))Nv Write)as(_&_&Cells).
assert(F5:Yejz v t(strlit "ntx")bo(w2n data+128)).
{ split;[intros j w _ H;unfold Ya;rewrite(proj1(Ybl _ _ _ _ Write));exact H|].
intros a X Y;apply Cells;intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt a);lia);lia. }
destruct(proj1(proj2(proj2 Lv)))as(hp&H&Low&High).
pose proof(w2n_lt hp)as Fit.
exists pub,t,rcs,req,n,logs,logdata,stable,data.
split;[exact A|split;[exact Ar|split;[exact Ntx|]]].
refine(conj(Yn _ _ _ _ _ _ AV Visit)(conj More(conj Space(conj Logs(conj Logdata(conj Req(conj Stable(conj Data(conj Lt(conj _(conj _ CountSlot))))))))))).
- apply(Yek9 _ _ _ _ _ _ _ _ _ F5);try lia.
apply(Yek9 _ _ _ _ _ _ _ _ _ F4);try lia.
apply(Yek9 _ _ _ _ _ _ _ _ _ F3);try lia;exact Vc.
- apply(Yek9 _ _ _ _ _ _ _ _ _ F5);try lia;exact Sv.
Qed.
End Qb1g.
Module Qb1h.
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
Import QaB QeC Qgi QaX Q7Z QaXz Qgz Qg7 Qhp Qmr QaY8 Qab QaG QY Qhh QbT QaQ Qak Qad Qae Qbm Qbc QhV QmO QDX QJy Qb1d QagJ QaZH QhR Qd7 QZ Qai QaM Qb1e Qb2 QhX Qdw Qlg Qb1g Qb1c Qf7 Qfx.
Theorem YekB input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b bo rcs req count logs logdata stable data,reached QG.entry_call start YaV b/\reached YaV b sysbody sys/\
w2n bo+88<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n logs/\
w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n req/\
w2n req+128<=w2n stable/\w2n stable+24<=w2n data/\
Yof b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
YTN b(w2n data+128) /\Yfg b logs logdata 0 16/\ Yfg b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(YcvG input ctxt s0 k sys lower D Sys Cut U P)as(s&hdr&bo&hp&fp&sp&At&Path&Bo&Low&Room&Ptr&Ord&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(F0:Yof s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YekA s sys bo(path_mapped _ _ _ _ M At)F0 Path)as(pub&b&rcs&req&count&logs&logdata&stable&data&Pub&Later&Count&T&Next&Rcs&Amount&Logs&Logdata&Req&Stable&Fb&Lw&Sw&CountSlot).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
pose proof(YdVF input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(YaE _ _ _ _ Later);lia)Count)as Size.
assert(Bytes:w2n(YGQ count)=w2n count*16+16).
{ unfold YGQ,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(Yn _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)U P Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as Arena.
assert(AllFields:Yof b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G&LowB&H&Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x[E|I];[injection E as<- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(Ycxb _ _ bo _ _ Mb Arena AllFields H)as AfterFields;destruct(Ycym _ _(w2n data+128)Mb Arena(proj1(proj2(proj2 Fb)))H)as(Installed&edge&Floor&_&_&Keep)end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&next&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
lazymatch type of Keep with forall a,_ ->memory ?fin a=_=>assert(Frame:Yejz b fin(strlit "ntx")bo(w2n data+128))by(split;[intros j w Ne H;unfold Ya;rewrite(YhL _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia])end.
destruct(proj1(proj2(proj2 Fb)))as(h&_&Bound&_);pose proof(w2n_lt h).
eexists _,bo,rcs,req,count,logs,logdata,stable,data;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply Yek9;[exact Frame|lia|lia|lia|exact Lw].
- eapply Yek9;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qb1h.
Module QW4.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn QbX QaB Qkj Qi9 QeD Qat Qe8 Qbt Qaa Qax Qfw.
Definition YekC f:=existsb(fun k=>bool_decide(f=k))(map strlit["scratch_release";"frame_mem_release"]).
Example settlement_release_writes:forallb(YaG YdKw YekC)(functions guestAst)=true/\
excludes_site YdKw YekC YGP=true/\Ypt YGP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YekD {F}(s t:state 64 F)r frame:code s=Yh ->evaluate(YGP,s)=(r,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Run;apply(holds_local frame);intros a _.
destruct settlement_release_writes as(Closed&No&Shape).
refine(Yg3 YGP s a C _(YGP,s)(reached_root _ _)Shape r t Run).
split;intros;exfalso;match goal with H:reached YGP s ?q ?st|- _=>pose proof(YaU _ _ Closed YGP s q st C No H)as Bad;discriminate Bad end.
Qed.
End QW4.
Module Q2s.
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
Import QA0.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Variable p:prog 64.
Hypothesis leaves:forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->Yd0 root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,List.In site(invariant_sites leaf p) ->allow f=true ->YN site f args ->YcF root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YekE:YeN leaf allow p=true ->Yd0 root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\mapped u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Mu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Mu&Du&Bu&Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yd0 root start Lift p).
{ refine(YbPr root start Lift Same _ _ p Check _ _).
- intros q In Pass x r t At L E Flow;destruct(Run q x r t At E)as(D&B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q In Pass x r t At Px E Flow)(conj(YQ _ _ _ _ E(path_mapped _ _ _ _ mapped_start At))(conj D(conj B eq_refl)))).
- intros site f args In Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args In Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
exists t;split;[exact Pt|split;[exact Mt|]].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[|exact E|exact Flow].
exists x;split;[exact Px|split;[exact(path_mapped _ _ _ _ mapped_start At)|]].
split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
End effect_proof.
End Q2s.
Module QpD.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QdS QoM QcG Qdx Qi3 Qgm Qco.
Theorem YVC {F} p(s t:state 64 F)low r:code s=Yh ->YjY[]p=true ->Yhm p=true ->excludes_site Yl1 Ymb p=true ->YaJ low(globals s) ->evaluate(p,s)=(r,t) ->Y7z r ->YaJ low(globals t).
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdO p s low 0).
{ apply(YbdR p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdK p s lower(Yky low)C(Y0d p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdH p s 0(Yky low)C(Y0d p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Resume(N.le_0_l _)Init).
Qed.
End QpD.
Module Qb1i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon.
Theorem YekF {F}(s t:state 64 F)bo arr pl rows n bs cell low hp top:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n pl ->low<=w2n bo ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PlLo BoLo Keep Keys(Payload& (idx&Journal) &Index&h&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
pose proof(proj1 Dir)as Old;unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold YhC;cbn[List.In];tauto.
destruct(Yefs s t bs pl rows n bo arr hp top low H Top(proj1 Span)D B ltac:(lia)ltac:(lia)ltac:(lia)Keep ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yj;rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yj;rewrite Keep;[exact Value| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*apply(Ycvu t hp top bs tab _);[|exact(proj1 Span)].
apply(YcwA s t hp bs tab _ Read ltac:(key_eq Names)D B);intros a Lo Hi;apply Keep;lia.
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Yps s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- intros base len Piece a A;destruct A.
pose proof(Yu2 s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address base len Piece)as Begin.
pose proof(Ynk s hp directory parts records zones Dir base len Piece)as(_&_&Last).
apply Keep;lia.
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qb1i.
Module Q4R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ.
Local Abbreviation body:=(Yi guestFn_lst_new).
Definition YekG f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "trap_with").
Example list_catalog_checks:YjY[]body=true/\Yhm body=true/\
excludes_site Yl1 Ymb body=true/\
forallb(fun k=>forallb(Qag.entry_ok k YekG)(functions guestAst) &&keeps_key k YekG body)YhC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q4R.
Module QTl.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN Qbp QJ Qah Qac.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem Yz0 {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\Yl t=Yl u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End QTl.
Module Q0b.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN Qlk Qak QcX Qa0 Qir Qjy Qh0 QSm Qag QagL QVg QRb Qzm Qwa Q4R QiB QwI Qca QQ8 QaL QZ QbJ QdJ Qc5 Qa7Z QTl QjF QaKv Qqo QQS Qw1 QeD Qbp QcV.
Definition stable_push:=match find_binding(strlit "rl")Yb4 with Some p=>p|None=>Skip end.
Definition receipt_before_stable:=before_mark YdL8 Yb4.
End Q0b.
Module Q1s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw.
Local Abbreviation body:=(Yi guestFn_encode_receipt).
Definition YekH f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"add_to_bloom";"alloc";"encode_logs";"heap_mark";"heap_release";"keccak256";
"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";
"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Example encoder_catalog_checks:YjY[]body=true/\Yhm body=true/\
excludes_site Yl1 Ymb body=true/\
forallb(fun k=>forallb(Qag.entry_ok k YekH)(functions guestAst) &&keeps_key k YekH body)YhC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qkj Qbu.
End Q1s.
Module QYt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw.
Import Q0b Q1s QCm QED Qkj Qbu QQ8 QSm QcV QdN Qkc.
Local Abbreviation encoder:=(Yi guestFn_encode_receipt).
Definition YekI(after:bool):=if after then stable_push else receipt_before_stable.
Definition residual_stores:=map(fun ae=>Store(fst ae)(snd ae))YdVV.
End QYt.
Module Qb1j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw Qw1 Q1s QHT Qa4 QED QdJ Qbr QeD QbN QaB QYt.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Pipeline.
End Qb1j.
Module Qb1k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw.
Import Q0b Q1s QCm QED Qkj Qbu QQ8 QSm QcV QdN Qkc.
Local Abbreviation encoder:=(Yi guestFn_encode_receipt).
Import QYt QF5 Qkh Qbp QCm QagL Q0b QRb Qb1j QagN QSt QagM Qwa QPw QQS.
Definition YekJ f:=f=strlit "create_ether" \/f=strlit "lst_push" \/f=strlit "clear_account_preserving_balance".
Lemma YekK {F}(s t:state 64 F)f args b ls rt r:code s=Yh ->YekJ f ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Name Enter Run Flow.
destruct(decide(f=strlit "lst_push"))as[->|Other].
- assert(Fn:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(YdVa(set_locals ls(dec_clock s))t r C Run Flow).
- destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_receipt_family as(Closed&Roots).
assert(In:List.In f YdW5)by(destruct Name as[->|[->| ->]];cbn[YdW5 List.map List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(Yer _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdVp _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Section Writers.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Writers.
End Qb1k.
Module Qb1l.
Import Qak Qca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw.
Import Q0b Q1s QCm QED Qkj Qbu QQ8 QSm QcV QdN Qkc.
Local Abbreviation encoder:=(Yi guestFn_encode_receipt).
Import QYt QF5 Qkh Qbp QCm QagL Q0b QRb Qb1j QagN QSt QagM Qwa QPw QQS Qzj Qf7 Qb1k.
Definition YekL {F}(s:state 64 F)l bs pl rows n bo arr cells:=exists hp data count cap,Yo s hp/\w2n hp<=w2n Yz/\16*cap<dimword 64/\count<=cap/\
Yfg s l data count cap/\forall c,cells c ->
(forall off,List.In off[0;8;16] ->~catalog_read_word s hp bs pl rows n bo arr c(l+n2w off)%w) /\
(count<cap ->~catalog_read_word s hp bs pl rows n bo arr c(data+n2w count*n2w 8)%w).
Section Pipeline.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Pipeline.
End Qb1l.
Module Qb1m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5.
Theorem YekM {F}(s:state 64 F)hp bs pl rows n bo arr cell dst:Yo s hp ->YbR s bo arr pl rows n bs cell ->w2n pl+64<=w2n dst ->w2n bo+72<=w2n dst ->w2n bs+80<=w2n dst ->w2n dst+8<=w2n arr+128 ->Yegv s hp bs pl rows n bo arr dst ->
~catalog_read_word s hp bs pl rows n bo arr cell dst.
Proof.
intros Hp C Pl Bo Bs Upper Miss Read.
pose proof C as(_&_&Idx&_).
pose proof Idx as(h&log&buf&items&r&Old&_&_&_&_&_&Rows&Group&_&_&Key&_&Order&Ready&_).
unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt dst);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt dst);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite Yq in Pl by lia;lia.
- destruct Off as[->| ->];rewrite Yq in Bo by lia;lia.
- unfold YB in Inside;lia.
- destruct Owner as[(j&k&its&Gr&Rw&In)|[Name|(tab&arrays&Slot& ->)]].
+exact(Miss j k its Gr Rw q In b len Seg Inside).
+assert(q=r)by(apply(Ya8 s hp hp q r(YaQ s hp q R)
(YaQ s hp r Ready));rewrite Key in Name;now injection Name).
subst q;pose proof(YtY s hp r Ready b len Seg);unfold YB in Inside;lia.
+destruct(Ybn s bs _ items YaF Rows ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& (Cell&Width&Stride)).
assert(Member:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:YaB s hp peer)by exact(proj1(proj1 Group peer Member)).
assert(Addr:Yx peer=tab).
{ destruct Cell as(_&A);change(Yj s bs 72=Word(Yx peer))in A;congruence. }
assert(E:Ymt tab arrays=peer)by(apply(Ya8 s hp hp _ _(YaQ s hp _ R)(YaQ s hp peer PE));exact(eq_sym Addr)).
rewrite E in Seg;exact(Miss log buf items Group Rows peer Member b len Seg Inside).
- pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Directory)))))Address b len Piece);unfold YB in Inside;lia.
Qed.
Import Qb1l Qf7.
Lemma YekN {F}(s:state 64 F)hp bs pl rows n bo arr cells l data count cap:Yo s hp ->w2n hp<=w2n Yz ->16*cap<dimword 64 ->count<=cap ->Yfg s l data count cap ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+8*cap<=w2n arr ->w2n arr+128<=w2n hp ->
(forall c,cells c ->YbR s bo arr pl rows n bs c) ->
(forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->Yegv s hp bs pl rows n bo arr dst) ->YekL s l bs pl rows n bo arr cells.
Proof.
intros Hp Limit Width Size Values Bs Lo Head End Fit Catalog Miss.
exists hp,data,count,cap;split;[exact Hp|split;[exact Limit|split;[exact Width|split;[exact Size|split;[exact Values|]]]]].
intros c C;pose proof(Catalog c C)as Cat.
pose proof Cat as((_&_&Pl&_) &_).
assert(A:forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->~catalog_read_word s hp bs pl rows n bo arr c dst).
{ intros dst D E;apply(YekM s hp bs pl rows n bo arr c dst Hp Cat);try lia;auto. }
split.
- intros off In;apply A;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Room;apply A;unfold word_add,word_mul;rewrite !w2n_n2w.
all:change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia.
Qed.
End Qb1m.
Module QXD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qb1N QBL QaM QZ QwI QdX.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qb1M Qb1f QF5 QJy QmO Qd7 QfA Qff.
Definition Y8r {F}(start first:state 64 F)bs pl rows n bo arr:=exists pub rcs count,reached QG.entry_call start YtQ pub/\Ya pub(strlit "ntx")count/\
Yj first bo 32=Word rcs/\w2n bs+80<=w2n bo/\w2n bo+88<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n arr/\
forall hp dst,w2n bo<=w2n dst ->Yegv first hp bs pl rows n bo arr dst.
Theorem YekO input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Yl first=Yl b ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yek6 input ctxt s0 k sys lower D Sys Cut U P)as(pub&b' &out&rcs&req&count&Pub&Count&B' &_&Space&End&Fields).
assert(b'=b)by(exact(YfH start b' b(proj1 M)B' At));subst b'.
pose proof C as((Bs&_&_&RL&RE&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
destruct Fields as(Bo' &_&_&F1).
assert(Blookup:forall k,FLOOKUP(globals first)k=FLOOKUP(globals b)k)by(intro nm;exact(f_equal(fun x=>FLOOKUP(globals x)nm)Frame)).
rewrite Blookup,Bo' in Bo;injection Bo as<-.
assert(Ceq:forall off,Yj first out off=Yj b out off)by(intro off;exact(f_equal(fun x=>Yj x out off)Frame)).
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(F1 56 req(or_introl eq_refl))as(_&_&Req).
rewrite Ceq,Req in Arr;injection Arr as<-.
destruct(F1 32 rcs(or_intror(or_introl eq_refl)))as(_&_&Rc).
destruct(YczG input ctxt s0 k sys lower D Sys Cut U P)as(b0&f0&header&out0&a0&p0&rs&n0&owner&B0&_&Fm&_&J0&W&KeyEnd&Order&Initial&_).
assert(b0=b)by(exact(YfH start b0 b(proj1 M)B0 At));subst b0.
destruct W as(_&Owner&_);rewrite Blookup,Owner in Bs;injection Bs as<-.
destruct J0 as(h0&key0&l0&head&tab0&_&_&_&_&_&_&_&_& (Name&_) &_).
change(FLOOKUP(globals(Yl f0))(strlit "bo")=Some(ValWord out0))in Name;rewrite Fm in Name.
change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord out0))in Name;rewrite Bo' in Name;injection Name as<-.
assert(I:Ysf first owner)by(change(Ysf(Yl first)owner);rewrite Frame,<-Fm;exact Initial).
exists pub,rcs,count;split;[exact Pub|split;[exact Count|split;[now rewrite Ceq|]]].
pose proof(proj1(proj2 I))as BsEnd.
split;[lia|split;[exact Space|split;[exact End|]]];intros hp dst Low.
apply(YejV first hp owner pl rows n out req dst);[lia|exact I|lia].
Qed.
End QXD.
Module Qb1n.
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
Import QaB QeC Qgi QaX Q7Z QaXz Qgz Qg7 Qhp Qmr QaY8 Qab QaG QY Qhh QbT Qb2 QaQ Qak Qad Qae Qbm Qbc QhV QmO QDX QJy Qb1d QagJ QaZH QhR Qd7 QZ Qai QaM Qah5 Qb1f.
Lemma YekP {F}(pub sys:state 64 F)bo txs lim:mapped pub ->Yof pub bo lim[(24,txs)] ->reached YtQ pub sysbody sys ->exists t rcs req count,Ya pub(strlit "ntx")count/\reached YtQ pub YcxW t/\
reached YcxW t sysbody sys/\lim<=w2n rcs/\w2n rcs+w2n(YGQ count)<=w2n req/\
Yof t bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros M La Ar.
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[Ycqi]=Some vs ->exists bytes,
(exists n,Ya pub(strlit "ntx")n/\bytes=YGQ n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(Ycql pub vs Args)as(n&Ntx& ->);exists(YGQ n);eauto. }
destruct(Yek2(strlit "rcs")[Ycqi]32 _ pub sys bo _[(24,txs)]_
M ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)as(b&rcs&bytes&B&Br& (n&Ntx& ->) &Space&Lb).
pose proof B as AB.
destruct(YcxT BlockList(strlit "logs")_ 40 YcxU b sys bo _[(32,rcs);(24,txs)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&_&C&Cr&Lc&_).
pose proof(Yn _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128/\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as<-;eauto. }
destruct(Yek2(strlit "reqs")req_args 56 YcxW c sys bo _[(32,rcs);(24,txs)]_(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)as(t&req&bytes&T&Rest& -> &End&Fields).
exists t,rcs,req,n;exact(conj Ntx(conj(Yn _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))).
Qed.
Import QhX Qdw Qlg.
Theorem YekQ input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists pub b bo txs rcs req count,reached QG.entry_call start YtQ pub/\Ya pub(strlit "ntx")count/\
reached QG.entry_call start YaV b/\reached YaV b sysbody sys/\
w2n bo+88<=w2n txs/\w2n txs+w2n count*16+16<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n req/\
Yof b bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros D start Sys Cut U P.
destruct(YcvG input ctxt s0 k sys lower D Sys Cut U P)as(s&hdr&bo&hp&fp&sp&At&Path&Bo&Low&Room&Ptr&Ord&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(F0:Yof s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Yek3 s sys bo(path_mapped _ _ _ _ M At)F0 Path)as(pub&t&rcs&req&count&Pub&Later&Count&T&Rest&Space&End&Fields).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
assert(Tm:lower<=clock pub)by(pose proof(YaE _ _ _ _ Later);lia).
destruct(YdYN start pub lower M(Yae _ _ _ D)U P Root Tm)as(out&txs&c&top&C&G&Dom&Slot&Gap&Fit&H&Hi&Exact).
unfold Ya in C;rewrite Count in C;injection C as<-.
pose proof(YdVF input ctxt s0 k lower D U P pub count Root Tm Count)as Size.
assert(Bytes:w2n(YGQ count)=w2n count*16+16).
{ unfold YGQ,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small by lia;lia. }
assert(L:Yof pub out(w2n top)[(24,txs)]).
{ split;[exact G|split;[lia|split;[exists top;exact(conj H(conj(N.le_refl _)Hi))|]]].
intros j x[E|[]];injection E as<- <-;split;[lia|exact(conj Dom Slot)]. }
destruct(YekP pub sys out txs _(path_mapped _ _ _ _ M Root)L Later)as(y&rc&reqs&c&C&Y&Next&Rc&Req&Fields2).
unfold Ya in C;rewrite Count in C;injection C as<-;rewrite Bytes in Fit,Req.
pose proof(Yn _ _ _ _ _ _ Root Y)as Yroot.
destruct(Yek5 y sys out(w2n reqs+128) [(56,reqs);(32,rc);(24,txs)] (path_mapped _ _ _ _ M Yroot)ltac:(intros off v[E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Fields2 Next)as(b&B&LaterB&Fb).
pose proof(Yn _ _ _ _ _ _ Yroot B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)U P Full ltac:(pose proof(YaE _ _ _ _ LaterB);lia))as Arena.
rewrite bal_site_shape in LaterB.
destruct(Ya2 _ _ _ _ LaterB)as[(Bad&_)|(phrase&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(Ycxb _ _ out _ _ Mb Arena Fb H)as AfterFields end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&next&Sk&EndPath)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl EndPath)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists pub,_,out,_,rc,reqs,count;split;[exact Root|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|]]].
refine(conj EndPath(conj Gap(conj _(conj _ AfterFields))));lia.
Qed.
End Qb1n.
Module QpT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qb1N QBL QaM QZ QwI QdX.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qb1M Qb1f QF5 QJy QmO Qd7 QfA Qff Qb1h Qb1m Qb1l Qf7 Qfx Qca QXD Qb1n Q3N.
Definition YnC {F}(start first:state 64 F)bo arr:=exists pub count txs rcs,reached QG.entry_call start YtQ pub/\Ya pub(strlit "ntx")count/\
Yof first bo(w2n arr+128)[(56,arr);(32,rcs);(24,txs)] /\
w2n bo+88<=w2n txs/\w2n txs+w2n count*16+16<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n arr.
Theorem YekR input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Yl first=Yl b ->YbR first bo arr pl rows n bs ws ->YnC start first bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YekQ input ctxt s0 k sys lower D Sys Cut U P)as(pub&b' &out&txs&rcs&req&cnt&Pub&Count&At' &_&Space&Tx&Rc&Fields).
assert(b'=b)by(exact(YfH start b' b(proj1 M)At' At));subst b'.
assert(F:Yof first out(w2n req+128)[(56,req);(32,rcs);(24,txs)]).
{ change(Yof(Yl first)out(w2n req+128)[(56,req);(32,rcs);(24,txs)]);rewrite Frame;exact Fields. }
pose proof C as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 req(or_introl eq_refl))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
exists pub,cnt,txs,rcs;exact(conj Pub(conj Count(conj F(conj Space(conj Tx Rc))))).
Qed.
End QpT.
Module Qlo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon QjR QdQ QIZ Qib QnF Qca Qc2.
Definition Yo0 {F}(s:state 64 F)bs bo arr:=forall hp items,List.Forall2(YaR s bs)(block_rows++[YaF])items ->
(forall r,List.In r items ->YaB s hp r) ->YejW bo arr items.
Theorem YekS {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->Yj m bo 24=Yj pre bo 24/\
forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->forall h os fs,List.Forall2(YaR m bs)(block_rows++[YaF])os ->List.Forall2(YaR m tx)tx_rows fs ->YdQ m h(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(os++fs) ->Yo pre tx/\w2n arr+128<=w2n tx/\
List.Forall2(YaR pre bs)(block_rows++[YaF])os/\
(forall r,List.In r os ->YaB pre tx r) /\
forall r,List.In r fs ->forall b bytes,YZ r b bytes ->w2n tx<=w2n b.
Proof.
intros M B U P Cut At Run((Bs&PlLo&PlEnd&RowsMin&RowsEnd&_)&(idx&h0&sk&l0&hdr&tab&_&_&_&_&SkLo&LogLo&BoLo&ArrLo&_) &Ix&_).
destruct Ix as(hp&journal&buf0&items&r&H&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
destruct(YtW start pre m lower M B At U P Cut Run)as(base&Ptr&T&Bg&Dom&Byte&Older).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
- intros tx log buf G h os fs Ob Tr Group.
pose proof G as(h' &_&_&_&_&_&BsEnd&_&_&Ts&_);rewrite T in Ts;injection Ts as<-.
pose proof(YczW pre m bs hp items ltac:(lia)BsEnd Dom Older Bl)as Bm.
assert(Gm:YdQ m hp(YDn bs pl rows n journal bo arr buf0)items).
{ refine(Yxd pre m hp hp _ items Gr(N.le_refl _)Dom Byte _).
intros item base len a I Seg[Left Right];pose proof(proj1(proj1 Gr item I))as Ready.
destruct(Yde pre hp item base len Ready Seg);pose proof(proj1 Ready);unfold sourceBase in*;apply Older;lia. }
assert(Same:items=os).
{ apply(YuK m hp h bs _ items os Bm Ob);intros item I.
- exact(proj1(proj1 Gm item I)).
- exact(proj1(proj1 Group item(in_or_app _ _ _(or_introl I)))). }
subst os;split;[exact H|split;[lia|split;[exact Bl|split;[exact(fun item I=>proj1(proj1 Gr item I))|]]]].
destruct(YNM start pre m M B At Run)as(base&stop&Low&Next&Name&Top&Al&Size&Tables).
rewrite T in Name;injection Name as<-.
destruct(YcnF m hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Bind&Ordered).
assert(Eq:fresh=fs).
{ apply(YuK m stop h hp _ fresh fs Bind Tr);intros item I.
- destruct(YcnH m stop fresh _ item Ordered I)as(endp&_&Max&Ready).
exact(Ycn5 m endp stop item Ready Max).
- exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror I)))). }
subst fs;intros item I b bytes Sg;destruct(YcnH m stop fresh _ item Ordered I)as(endp&Min&Max&Ready).
pose proof(proj1(Yde m endp item b bytes Ready Sg));lia.
Qed.
Theorem YekT {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->Yo0 pre bs bo arr ->Yj m bo 24=Yj pre bo 24/\
forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros M B U P Cut At Run C Sep.
destruct(YekS start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(Word&Partition).
split;[exact Word|]. intros tx log buf Group h os fs Bl Tr G.
destruct(Partition tx log buf Group h os fs Bl Tr G)as(Ptr&Bound&Bind&Ready&Fresh).
apply YejZ;[exact(Sep tx os Bind Ready)|].
intros r I b bytes Sg;pose proof(Fresh r I b bytes Sg);unfold YV,Yc6;left.
destruct C as(_& (idx&hp&key&l&block&tab&_&_&_&_&_&_&_&Gap&_) &_);lia.
Qed.
End Qlo.
Module QoY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon QjR QdQ QIZ Qib QnF Qca Qc2 Qlo Qmw Qem.
Definition Yuq {F}(s:state 64 F)bs(property:list table_instance->Prop):=forall hp items,List.Forall2(YaR s bs)(block_rows++[YaF])items ->
(forall r,List.In r items ->YaB s hp r) ->property items.
Theorem YekU {F}(s t:state 64 F)bs pl rows n bo arr c hp(property:list table_instance->Prop):YbR s bo arr pl rows n bs c ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->Qem.older_words s t hp ->Yuq s bs property ->Yj t bo 24=Yj s bo 24/\Yuq t bs property.
Proof.
intros((_&PlLo&PlEnd&_)&(idx&h0&sk&l0&hdr&tab&_&_&_&_&SkLo&LogLo&BoLo&ArrLo&_) &Ix&_)H Dom Byte Older Sep.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
- intros h' xs Bl' Ready.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bs.
pose proof(YczW s t bs hp items ltac:(lia)ltac:(lia)Dom Older Bl)as Bm.
assert(Gm:YdQ t hp(YDn bs pl rows n journal bo arr buf)items).
{ refine(Yxd s t hp hp _ items Gr(N.le_refl _)Dom Byte _).
intros item base len a I Seg[Left Right];pose proof(proj1(proj1 Gr item I))as R.
destruct(Yde s hp item base len R Seg);pose proof(proj1 R);unfold sourceBase in*;apply Older;lia. }
assert(Eq:xs=items).
{ apply(YuK t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Sep hp items Bl(fun item I=>proj1(proj1 Gr item I))).
Qed.
Theorem YekV {F}(s t:state 64 F)bs pl rows n bo arr c hp:YbR s bo arr pl rows n bs c ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->Qem.older_words s t hp ->Yo0 s bs bo arr ->Yj t bo 24=Yj s bo 24/\Yo0 t bs bo arr.
Proof. exact(YekU s t bs pl rows n bo arr c hp(YejW bo arr)). Qed.
Definition YekW(limit:word 64)(items:list table_instance):=forall r,List.In r items ->forall b bytes,YZ r b bytes ->w2n b+bytes<=w2n limit.
Theorem YekX {F}(s t:state 64 F)bs pl rows n bo arr c hp:YbR s bo arr pl rows n bs c ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->Qem.older_words s t hp ->Yuq t bs(YekW hp).
Proof.
intros Cat H D B Mem;refine(proj2(YekU s t bs pl rows n bo arr c hp(YekW hp)Cat H D B Mem _)).
Unshelve. intros top xs Bind Ready.
pose proof Cat as(_&_& (h&j&buf&items&tab&Ptr&_&_&_&_&_&Bl&Gr&_) &_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(X:xs=items).
{ apply(YuK s top hp bs _ xs items Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r I)). }
subst xs;intros r I base len Seg;exact(proj2(Yde s hp r base len(proj1(proj1 Gr r I))Seg)).
Qed.
Theorem YekY {F}(start s t:state 64 F)lower bs pl rows n bo arr c rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Ynh s ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs c ->Yo0 s bs bo arr ->Yj t bo 24=Yj s bo 24/\Yo0 t bs bo arr.
Proof.
intros M B U P Cut At Run C Sep.
pose proof C as((_&PlLo&PlEnd&_)&_&(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&Bounds&_) &_).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YeCP start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)as(top&Top&Grow&Limit&Older&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YekV s t bs pl rows n bo arr c h C H Dom Byte Older Sep).
Qed.
End QoY.
Module Qb1o.
Import Base Classical.
Import words.
Import panSem.
Import QaA Qas QbA Qaq Qa9 QaH QaQ.
Open Scope N_scope.
Lemma YekZ {F}(s:state 64 F)hp msg first ak(stop:word 64)aa_row ak_row:Yx aa_row=first ->Yx ak_row=ak ->w2n first+88<=w2n ak ->Yau aa_row=20 ->table_stride aa_row=24 ->Yau ak_row=52 ->table_stride ak_row=56 ->Yan s msg 152 first ->Yan s msg 160 ak ->YaB s hp aa_row ->YaB s hp ak_row ->Yaw(fun b len=>b=ak/\len=w2n stop-w2n ak)aa_row ->
(forall b len,YZ ak_row b len ->w2n b+len<=w2n stop) ->List.Forall2(YaR s msg)message_access_rows[aa_row;ak_row] /\
YdQ s hp(fun _ _=>False)[aa_row;ak_row] /\
List.NoDup(map Yx[aa_row;ak_row]) /\
forall r,List.In r[aa_row;ak_row] ->w2n first<=w2n(Yx r).
Proof.
intros Addr KeyAddr Order Width Sz KeyWidth KeySz AaSlot AkSlot A K Apart End.
assert(Ne:Yx aa_row<>Yx ak_row)by(rewrite Addr,KeyAddr;intros ->;lia).
assert(Cross:Yaw(YZ ak_row)aa_row).
{ intros b len d size Seg D;pose proof(proj1(Yde s hp ak_row b len K Seg))as Begin.
rewrite KeyAddr in Begin;pose proof(End b len Seg).
destruct(Apart ak(w2n stop-w2n ak)d size(conj eq_refl eq_refl)D);unfold YV;lia. }
split.
- unfold message_access_rows;constructor;[unfold YaR;rewrite Addr;auto|].
constructor;[unfold YaR;rewrite KeyAddr;auto|constructor].
- split.
+split.
*intros r[<-|[<-|[]]];split;try assumption;intros b len d size[].
*intros r q[<-|[<-|[]]] [<-|[<-|[]]]N;try congruence;[exact Cross|exact(YBD _ _ Cross)].
+split.
*cbn[map];constructor;[cbn[List.In];intuition congruence|constructor;[cbn[List.In];tauto|constructor]].
*intros r[<-|[<-|[]]];rewrite ?Addr,?KeyAddr;lia.
Qed.
End Qb1o.
Module Qb1p.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qas QbA Qaq Qdc QbF Qa9 QGa.
Open Scope N_scope.
 
Lemma Yeka {F}(s:state 64 F)fence first top owns old warm:YdQ s fence owns old ->List.NoDup(map Yx old) ->
(forall b len,owns b len ->w2n b+len<=w2n fence) ->w2n fence<=w2n first ->w2n first<=w2n top ->YdQ s top(fun _ _=>False)warm ->List.NoDup(map Yx warm) ->
(forall r,List.In r warm ->w2n first<=w2n(Yx r)) ->YdQ s top(Yah owns fence first)(old++warm) /\List.NoDup(map Yx(old++warm)).
Proof.
intros(Old&OldPairs)NoOld Range Before After(Warm&WarmPairs)NoWarm WarmFloor.
assert(End:forall r b len,List.In r old ->YZ r b len ->w2n b+len<=w2n fence)by(intros r b len I Seg;exact(proj2(Yde s fence r b len(proj1(Old r I))Seg))).
assert(Begin:forall r b len,List.In r warm ->YZ r b len ->w2n first<=w2n b)by(intros r b len I Seg;pose proof(WarmFloor r I);pose proof(proj1(Yde s top r b len(proj1(Warm r I))Seg));lia).
assert(Cross:forall r q,List.In r old ->List.In q warm ->Yaw(YZ r)q).
{ intros r q I J b len d size R Q;left;pose proof(End r b len I R);pose proof(Begin q d size J Q);lia. }
split.
- split.
+intros r Member;apply in_app_or in Member as[O|W].
*split;[exact(Ycn5 s fence top r(proj1(Old r O))ltac:(lia))|].
intros b len d size[Reg|[-> ->]]Seg;[exact(proj2(Old r O)b len d size Reg Seg)|right;exact(End r d size O Seg)].
*split;[exact(proj1(Warm r W))|].
intros b len d size R Seg;left;pose proof(Begin r d size W Seg);destruct R as[R|(-> & ->)];[specialize(Range b len R)|];lia.
+intros r q R Q Ne;apply in_app_or in R as[R|R];apply in_app_or in Q as[Q|Q].
*exact(OldPairs r q R Q Ne).
*exact(YBD _ _(Cross r q R Q)).
*exact(Cross q r Q R).
*exact(WarmPairs r q R Q Ne).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr L R;apply in_map_iff in L as(r& <- &I);apply in_map_iff in R as(q&Eq&J).
specialize(End r(Yx r)88 I ltac:(left;split;reflexivity)).
pose proof(WarmFloor q J);rewrite Eq in*;lia.
Qed.
End Qb1p.
Module QFE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb1p Qb1 QgF QPO Qc0 QaA Qaq Qas Qbs QaW Qa9 Qar QbF Qcm Qae QbA QTx QgN Qdc QZ Qbd Qad QaQ.
Open Scope N_scope.
Definition Y9y {F}(s:state 64 F)bs tx fence:=exists old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\
forall r,List.In r(old++fresh) ->YaB s fence r.
Theorem Yekb {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm base:let builder:=BuilderKeyBuffer buf in
Ya1 e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,List.Forall2(YaR e bs)(block_rows++[YaF])old ->List.Forall2(YaR e tx)tx_rows fresh ->YdQ e hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->YejW base arr(old++fresh)) ->Yo e fence ->Yo site top ->aligned 3 top ->w2n top<=w2n Yz ->88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->List.Forall2(YaR site msg)message_access_rows warm ->YdQ site top(fun _ _=>False)warm ->List.NoDup(map Yx warm) ->
(forall r,List.In r warm ->w2n first<=w2n(Yx r)) ->YaT site bs tx msg fence first(YLy(YS bs pl rows n bo arr tx log builder fence first)base arr) /\ Y9y site bs tx fence.
Proof.
intros builder(h&old&fresh&H&A&L&Before&End&B&T&Bl&Tr&ND&G&Bounds)Gap Fence Top Al Hi Bo Arr Fits Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as<-.
set(reg:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap h old fresh Bl Tr G)as ReceiptGap.
assert(Cells:forall item b len a,List.In item(old++fresh) ->YZ item b len ->YB b len a ->memory site a=memory e a).
{ intros item b len a In Seg[Lo Up];destruct(proj1 G item In)as(Ready&Apart).
destruct(Yde e h item b len Ready Seg)as(Begin&Stop).
assert(Prefix:YV(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Seg]).
unfold YV in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in*;destruct Prefix;apply Keep;lia. }
destruct(YeC2 e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G(N.le_refl _)ltac:(pose proof(w2n_lt h);lia)ltac:(pose proof(w2n_lt h);lia)Dom Byte
ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])Cells)as(BlS&TrS&Old).
assert(Range:forall b len,YLy reg base arr b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|unfold Yc6;lia]. }
destruct(Yeka site h first top(YLy reg base arr)(old++fresh)warm(YejX site h reg _ base arr Old ReceiptGap)ND(fun b len O=>proj2(proj2(Range b len O)))ltac:(lia)ltac:(lia)Warm Unique Low)as(Full&Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R&Apart);split;[exact R|].
intros b len d size[[O|New]|Rec]Sg;apply(Apart b len d size);try exact Sg;unfold Yah,YLy;tauto.
- intros b len[[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len(or_intror Rec))];try lia.
Qed.
Definition YMk {F}(site:state 64 F)(msg fence first:word 64):=exists top warm,Yo site top/\aligned 3 top/\w2n top<=w2n Yz/\
w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n top/\
List.Forall2(YaR site msg)message_access_rows warm/\
YdQ site top(fun _ _=>False)warm/\List.NoDup(map Yx warm) /\
forall r,List.In r warm ->w2n first<=w2n(Yx r).
End QFE.
Module Qjn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QaA QbA Qb3 QbI QcX Qdr Qkg Qzj QY QT Qag QU Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qh3 Qds Qcd QaH QaN QQ Qaw Q5h Qa9 Qeu Qab QaC QdB Qv6 QnD Qa0 QbJ QJ QbQ Qgh Qa4 Qaa QN Qdd Qfp Qaq Qas Qc1 Qae Qa3 Qdy Qam QiB Qay Qrj Qb1o QFE QiY Qamr Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Definition YOi {F}(s:state 64 F)(lo tab:word 64)size stride:=exists hp a,Yo s hp/\aligned 3 hp=true/\w2n hp<=w2n Yz/\YYS s hp tab size stride a/\
YnJ lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(YcX a)stride.
Definition YsS(lo tab:word 64)(b:word 64)(len:N):=b=lo/\len=w2n tab-w2n lo.
Definition setter_family:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"htab_set"]).
Definition setter_member f:=memb f setter_family.
Example setter_keys:Yege setter_member YhC(Yi guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yekc {F}(s:state 64 F)heap lo tab size stride:YG8 s heap tab size stride(YvO(YsS lo tab)tab stride) ->Yo s heap ->aligned 3 heap=true ->w2n heap<=w2n Yz ->YOi s lo tab size stride.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Next&Two&Half&Ak&An&Ao&End)H Al Lim.
exists heap,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Lim|split]]].
- unfold YYS;cbn[array_keys array_nodes array_order array_half YcX];unfold YcX;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;split;[exact Ready|split;[exact Next|exact Two]]]]]]].
- exact(Sep lo _(conj eq_refl eq_refl)).
Qed.
Section Insert.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Hypothesis State:YOi u lo tab size stride.
Theorem Yekd:YOi t lo tab size stride/\
(forall a,YB lo(w2n tab-w2n lo)a ->memory t a=memory u a) /\
(exists hu ht,Yo u hu/\Yo t ht/\w2n hu<=w2n ht) /\
locals t=locals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u/\
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&Shd&Byte&_).
assert(Keys:forall k,List.In k YhC ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold Yege in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yar _ _ Cl(Yi guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp&a&H&Al&Lim&Contents&Out).
pose proof(Yhi u hp tab size stride a Contents Base Str8)as Segs.
assert(Hend:w2n tab<=w2n hp)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
assert(Owns:forall b len,YsS lo tab b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len(-> & ->);lia).
assert(Sep:forall ks ns ord cap,YnJ lo(w2n tab-w2n lo)tab ks ns ord cap stride ->YvO(YsS lo tab)tab stride ks ns ord cap)by(intros ks ns ord cap O b len(-> & ->);exact O).
assert(He:Yo e hp)by exact H.
destruct Contents as(Half&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Next&Two)]).
- destruct(Yblp e z tab hp size stride(YsS lo tab)kv(n2w 1)v
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a);split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Sep _ _ _ _ Out)]]]]]]]])Owns He Lim Me Ht Hk Hv Body)as(Hz&Own&Kept).
split;[exact(Yekc z hp lo tab size stride Own Hz Al Lim)|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,hp;split;[exact H|split;[exact Hz|lia]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
- destruct(Yblk e z tab hp kv(n2w 1)v size stride lanes(YsS lo tab)ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[exact(Sep _ _ _ _ Out)|split;[exact Ready|split;[exact Next|split;[exact Two|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|exact End]]]]]]]])Owns ltac:(intros c Q;exists lo,(w2n tab-w2n lo);split;[split;reflexivity|exact(Cover c Q)])Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as((stop&Hz&Alz&Span&Own) &Kept).
split;[exact(Yekc z stop lo tab size stride Own Hz Alz(proj2 Span))|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,stop;split;[exact H|split;[exact Hz|exact(proj1 Span)]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
Qed.
End Insert.
 
Lemma created_state {F}(s:state 64 F)lo tab stop size stride:YxJ s tab stop size stride ->w2n lo+24<=w2n tab ->YOi s lo tab size stride.
Proof.
intros(H&Al& (Lo&Hi) &ks&ns&ord&half&Lay&Head&Empty&Half&Ak&An&Ao&End&_)Gap.
pose proof Lay as((R1&R2&R3) &K1&K2&_).
exists stop,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Hi|split]]].
- unfold YYS;cbn[array_keys array_nodes array_order array_half];unfold YcX;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;split;[exact Lay|split;[exact Head|exact Empty]]]]]]].
- unfold YnJ,YV;cbn[array_keys array_nodes array_order];lia.
Qed.
 
Definition Yeke {F}(lo tab:word 64)(s t:state 64 F):=
(forall a,YB lo(w2n tab-w2n lo)a ->memory t a=memory s a) /\
(exists hs ht,Yo s hs/\Yo t ht/\w2n hs<=w2n ht) /\
memaddrs t=memaddrs s/\be t=be s/\code t=code s/\
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Lemma Yekf {F}lo tab(s u t:state 64 F):Yeke lo tab s u ->Yeke lo tab u t ->Yeke lo tab s t.
Proof.
intros(M1& (h1&h2&A1&B1&C1) &D1&E1&G1&K1)(M2& (h3&h4&A2&B2&C2) &D2&E2&G2&K2).
split;[intros a I;rewrite(M2 a I);exact(M1 a I)|split;[|split;[congruence|split;[congruence|split;[congruence|intros k In;rewrite(K2 k In);exact(K1 k In)]]]]].
unfold Yo in*;rewrite B1 in A2;injection A2 as<-;exists h1,h4;split;[exact A1|split;[exact B2|lia]].
Qed.
Section Precompiles.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->Ycz(base+n2w(j*20))%w 20 a ->YB lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.
End Precompiles.
 
Definition warm_body(x i:varname)(key:exp 64):prog 64:=Seq(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)])(Assign Local i(increment i(n2w 1))).
Section WarmLoop.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frame(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,YB lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0/\
FLOOKUP(globals s)YDA=FLOOKUP(globals s0)YDA.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frame s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frame s ->Ya s i(n2w j) ->j<bound ->exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64/\
forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Lemma Yekg(s t:state 64 F)j:mapped s ->Ya s x tab ->j<bound ->warm_frame s ->YOi s lo tab size stride ->Ya s i(n2w j) ->evaluate(warm_body x i key,s)=(None,t) ->Ya t i(n2w(j+1)) /\warm_frame t/\YOi t lo tab size stride/\Yeke lo tab s t.
Proof.
intros M Ax J Fr Ts I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv&Ek&Fit&Cov).
destruct(Yekd s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)as(Tu&Keep&Grow&Loc&Dom&Byte&Code&Keys).
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yar _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybe u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split;[split;[|split;[|split]]|split;[exact Tu|]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.
Theorem Yekh(s t:state 64 F)j:mapped s ->Ya s x tab ->j<=bound ->warm_frame s ->YOi s lo tab size stride ->Ya s i(n2w j) ->evaluate(While g(warm_body x i key),s)=(None,t) ->Ya t x tab/\warm_frame t/\YOi t lo tab size stride/\Yeke lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Ax Range Fr Ts I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;split;[exact Ax|split;[exact Fr|split;[exact Ts|]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp&_&H&_);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfT _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(Yekg(dec_clock s)u j M Ax J Fr Ts I Step)as(Iu&Fu&Tu&Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YQ _ _ _ _ Step M)Au ltac:(lia)Fu Tu Iu Run)as(At&Ft&Tt&Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|exact(Yekf lo tab s u t Eff Eff2)]]].
Qed.
End WarmLoop.
Import alignment.
 
Lemma YYp(lo tab kv:word 64)size:aligned 3 lo=true ->aligned 3 tab=true ->w2n lo<=w2n kv ->w2n kv+size<=w2n tab ->forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Proof.
intros Al At L R a(j&J& ->);unfold YB.
rewrite(YnA kv size j)by(pose proof(w2n_lt tab);lia).
apply aligned_w2n in Al,At;change(N.pow 2 3)with 8 in Al,At.
pose proof(N.div_mod(w2n lo)8 ltac:(lia))as Dl;pose proof(N.div_mod(w2n tab)8 ltac:(lia))as Dt.
pose proof(N.div_mod(w2n kv+j)8 ltac:(lia))as Dk;pose proof(N.mod_lt(w2n kv+j)8 ltac:(lia))as Mk.
rewrite Al in Dl;rewrite At in Dt;lia.
Qed.
Local Abbreviation full:=(Ydg false).
Definition Yeki:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "aa");Var Local(strlit "sender");panLang.Const(n2w 1)].
Definition address_key:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Definition Yekj:exp 64:=Cmp Less(Var Local(strlit "i"))(Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)]).
Definition Yekk:=While Yekj(warm_body(strlit "aa")(strlit "i")address_key).
Definition reset_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition Yekl:=Eval vm_compute in match YKI with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r)))))))=>r|_=>panLang.Skip end.
Example aa_cont_shape:YKI=Seq panLang.Skip(Seq Yeki(Seq panLang.Skip(Seq reset_index(Seq warm_loop(Seq reset_index(Seq Yekk(Seq panLang.Skip Yekl))))))).
Proof. vm_compute;reflexivity. Qed.
Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma YvJ {F}root(st0:state 64 F)mk target(u:state 64 F)a b s:reached root st0(Seq a b)s ->caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid/\reached root st0 b mid.
Proof.
intros Q P Mk;destruct(path_seq mk target u a b s P Mk)as(mid&E&R).
exists mid;split;[exact E|split;[exact R|exact(reached_child _ _ _ _ _ _ Q(seq_right_run _ _ _ _ E))]].
Qed.
 
Section Level2.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis Im:YkJ bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation lo:=YG.
Variables(tab:word 64).
Hypothesis Tlo:w2n h0<=w2n tab.
End Level2.
Lemma Yekm i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Example warm_loop_body:warm_loop=While Ybct(warm_body(strlit "aa")(strlit "i")Ybcq).
Proof. vm_compute;reflexivity. Qed.
Example warm_bodies_bytes:ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")Ybcq)=true/\
ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")address_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma skip_run {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intros E;injection E as<-;reflexivity. Qed.
 
Lemma Yekn {F}(m:state 64 F)h0 bo arr pl rows n bs cells:Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n YG+80<=w2n h0.
Proof.
intros H0 Lh Im(c0&C0)Sp.
assert(R0:catalog_read_word m h0 bs pl rows n bo arr c0 bs)by(apply read_block;unfold YB;lia).
pose proof(Sp c0 _ C0 R0)as L0;pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R0)as B0.
pose proof(w2n_lt h0)as Th.
change(w2n Yz)with 2952790016 in Lh.
assert(W:w2n(n2w(w2n bs+72):word 64)=w2n bs+72)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(R1:catalog_read_word m h0 bs pl rows n bo arr c0(n2w(w2n bs+72)))by(apply read_block;unfold YB;rewrite W;lia).
pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R1)as B1;rewrite W in B1;lia.
Qed.
Lemma Yeko {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->eval s(Cmp Less e1 e2)=Some(ValWord(if word_lt a b then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
 
Lemma Yekp {F}(m:state 64 F)h0 bo arr pl rows n bs cells lo' tab'(u t:state 64 F):Yo m h0 ->YkJ bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo'<=w2n a) ->w2n h0<=w2n tab' ->frozen bo arr pl rows n bs cells m h0 u ->mapped u ->be u=be m ->Yeke lo' tab' u t ->mapped t ->
(exists ht,Yo t ht/\w2n ht<=w2n Yz) ->frozen bo arr pl rows n bs cells m h0 t.
Proof.
intros H0 Im Sp Tlo Pu Mu Bu(Keep& (hu&ht&Hu&Ht&Le) &Dom&Byte&Code&Keys)Mt(ht' &Ht' &Lim).
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
pose proof Cu as(_&_& (hu' &Hu' &Lo' &_) &_).
unfold Yo in Hu,Hu',Ht,Ht';rewrite Hu in Hu';injection Hu' as<-;rewrite Ht in Ht';injection Ht' as<-.
apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells u t Cu Mt ltac:(rewrite Byte;exact Bu)).
- exists ht;split;[exact Ht|lia].
- intros c(cc&Hc&Rd);apply Keep;unfold YB.
pose proof(Sp cc c Hc Rd);pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd);lia.
- exact Keys.
Qed.
Lemma Yekq:aligned 3(n2w 88:word 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation lo:=(n2w 88:word 64).
 
Theorem Yekr {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->YxJ s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 ->
(exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) ->
(exists base,FLOOKUP(globals s1)YDA=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall a,YB lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) ->
(forall s3,YOi s3 lo tab 20 24 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) ->
(forall a,YB lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->reached root st0 Yekl s3 ->caller_path Ym6 YcP site Yekl s3 ->result) ->reached root st0 YKI s1 ->caller_path Ym6 YcP site YKI s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv&Ls&Kl&Kh)(base&Bp&Bl&Bh)(nalv&Ln&Nb&KA)L3 Q R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YG)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q R eq_refl)as(x0&E0&R0&Q0);apply skip_run in E0;subst x0.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1&E1&R1&Q1).
destruct(Yekd s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(YYp lo tab kv 20 Yekq At Kl Kh)
(created_state s1 lo tab stop 20 24 Created Gap))as(T1&Keep1&Grow1&Loc1&Dom1&Byte1&Code1&Keys1).
pose proof(YQ _ _ _ _ E1 M1)as Mx1.
assert(Eff1:Yeke lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1
ltac:(destruct T1 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yar _ _ protected_precompiles(Yeki,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2&E2&R2&Q2);apply skip_run in E2;subst x2.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3&E3&R3&Q3).
destruct(YcY _ _ _ _ E3)as(v3&Ev3& ->);cbn[eval]in Ev3;injection Ev3 as<-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in*.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite YgA by discriminate;rewrite Loc1;exact La).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4&E4&R4&Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YDA=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaS).
destruct(Yekh(strlit "aa")(strlit "i")Ybcq Ybct lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x3)(t:=x4)(j:=0)as(L4a&Fr4&T4&Eff4).
- intros s j w _ I J Gd Nz;cbn[Ybct eval]in Gd;unfold YuX in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;rewrite Yekm in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as<-;contradiction].
- intros s j(_&_&_&Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yq by lia;reflexivity).
split;[cbn[Ybcq eval extra.OPT_MMAP];unfold YuX;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply YYp;[exact Yekq|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact I3.
- exact E4.
- pose proof(YQ _ _ _ _ E4 Mx3)as Mx4.
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4
ltac:(destruct T4 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4&Grow4&Dom4&Byte4&Code4&Keys4).
destruct Fr4 as(Loc4&Mem4&Adr4&_).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5&E5&R5&Q5).
destruct(YcY _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in*.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
 
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite YgA by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;rewrite YgA by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YB lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold Yekk in E6.
destruct(Yekh(strlit "aa")(strlit "i")address_key Yekj lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(L6a&Fr6&T6&Eff6).
+intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s Yekj=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply Yeko;[cbn[eval];exact I|exact(Ybe s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,Yekm in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+intros s j(Fl&Fm&Fa&_)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))ltac:(rewrite Fa;exact Ad5)I J)as(kv' &Ek&K1&K2).
exists kv';split;[exact Ek|split;[lia|apply YYp;[exact Yekq|exact At|lia|lia]]].
+exact Mx5.
+exact L5a.
+lia.
+split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+exact T4.
+apply YaS.
+exact E6.
+pose proof(YQ _ _ _ _ E6 Mx5)as Mx6.
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6
ltac:(destruct T6 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6&Grow6&Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
destruct(YvJ _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
*intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
*intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.
 
Definition Yeks:=match Yekl with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition key_entry:exp 64:=Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 52)]].
Definition Yekt:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nkeys")).
Definition key_loop:=While Yekt(warm_body(strlit "ak")(strlit "i")key_entry).
Definition YMA:=Eval vm_compute in match Yeks with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Example ak_node_shape:Yekl=DecCall(strlit "ak")One(strlit "htab_new")(YGU 52 8)Yeks.
Proof. vm_compute;reflexivity. Qed.
Example ak_cont_shape:Yeks=Seq reset_index(Seq key_loop(Seq panLang.Skip YMA)).
Proof. vm_compute;reflexivity. Qed.
Example key_body_bytes:ordinary_with_bytes(warm_body(strlit "ak")(strlit "i")key_entry)=true.
Proof. vm_compute;reflexivity. Qed.
 
Definition YAG {F}(s:state 64 F)(lo tab:word 64)size stride(B:word 64):=exists hp a,Yo s hp/\aligned 3 hp=true/\w2n hp<=w2n Yz/\YYS s hp tab size stride a/\
YnJ lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(YcX a)stride/\
forall b len,YJ8 tab stride a b len ->w2n b+len<=w2n B.
Lemma Yeku {F}(s:state 64 F)lo tab size stride B:YOi s lo tab size stride ->sourceBase<=w2n tab ->8<=stride ->Yo s B ->YAG s lo tab size stride B.
Proof.
intros(hp&a&H&Al&Lim&Ct&Out)Base Str Hb.
unfold Yo in H,Hb;rewrite H in Hb;injection Hb as<-.
exists hp,a;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Ct|split;[exact Out|]]]]].
intros b len S;exact(proj2(proj2(Yhi s hp tab size stride a Ct Base Str b len S))).
Qed.
Lemma Yekv {F}(s t:state 64 F)lo tab size stride lanes B:YAG s lo tab size stride B ->sourceBase<=w2n tab ->8<=stride ->YkF size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,Yo s hs ->exists ht,Yo t ht/\aligned 3 ht=true/\w2n hs<=w2n ht<=w2n Yz) ->
(forall c,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->YAG t lo tab size stride B.
Proof.
intros(hp&a&H&Al&Lim&Ct&Out&End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht&Ht&Alt&Lo&Hi).
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(YfL s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1&C2);pose proof(Yhi s hp tab size stride a Ct Base Str b n S)as(B88&_&_).
pose proof(End b n S);apply Keep;lia.
Qed.
 
Theorem Yekw {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->YOi s3 lo tab 20 24 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n tab) ->
(forall s5 tab_ak,YOi s5(n2w 88)tab_ak 52 56 ->YAG s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
(forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) ->
(forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->reached root st0 YMA s5 ->caller_path Ym6 YcP site YMA s5 ->result) ->reached root st0 Yekl s3 ->caller_path Ym6 YcP site Yekl s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 M3 B3 P3(akv&nk&Lak&Lnk&Nb&A88&Aend)L4 Q R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk&a3&Hk&Alk&Limk&Ct3&_).
pose proof(Yhi s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_&_&Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(Yeku s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YDW bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y2j ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:Yefg(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Yeg2 s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(YQ _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs&Als& (Rg1&Rg2) &_).
assert(Timid:YAG mid lo tab 20 24 hk).
{ apply(Yekv s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yo in Hs',Hk;rewrite Hk in Hs';injection Hs' as<-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 Yeks(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in*.
rewrite ak_cont_shape in Path,Qc.
 
destruct(YvJ _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5&E5&R5&Q5).
destruct(YcY _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in*.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite YgA by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite YgA by(intros E;exact(Ni(eq_sym E)));unfold s4;rewrite YgA by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YAG x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:YxJ x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold key_loop in E6.
destruct(Yekh(strlit "ak")(strlit "i")key_entry Yekt(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek
ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes
ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(Lk6&Fr6&T6&Eff6).
- intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(Yeko s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s Yekt=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite Yekm in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl&_&_&_)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yq by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply YYp;[exact Yekq|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply YaS.
- exact E6.
- pose proof(YQ _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6&a6&H6&Al6&Lim6&Ct6&_).
pose proof(Yhi x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_&_&Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
pose proof(Yekp m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6
ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6& (g5&g6&G5&G6&Gle) &Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
assert(Ti6:YAG x6 lo tab 20 24 hk).
{ apply(Yekv x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yo in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as<-;rewrite G6 in H6;injection H6 as<-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YB;rewrite W88;lia. }
destruct(YvJ _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L4 x6 hk T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6);
[| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+intros c C1 C2;rewrite(Mem6 c ltac:(unfold YB;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.
 
Section InsertOwns.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(tab kv:word 64)(size stride lanes:N)(owns:word 64->N->Prop).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis State:exists hp a,Yo u hp/\aligned 3 hp=true/\w2n hp<=w2n Yz/\YYS u hp tab size stride a/\
forall b len,owns b len ->YnJ b len tab(array_keys a)(array_nodes a)(array_order a)(YcX a)stride/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Hypothesis Cover:forall a,Ycz kv size a ->exists b len,owns b len/\YB b len a.
Theorem Yekx:
(exists stop new,Yo t stop/\YYS t stop tab size stride new/\YcTj owns tab stride new) /\
(forall b len a,owns b len ->YB b len a ->memory t a=memory u a) /\
(exists hu ht,Yo u hu/\Yo t ht/\aligned 3 ht=true/\w2n hu<=w2n ht<=w2n Yz) /\
locals t=locals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u/\
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&Shd&Byte&_).
assert(Keys:forall k,List.In k YhC ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold Yege in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yar _ _ Cl(Yi guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp&a&H&Al&Lim&Contents&Ow).
assert(Owns:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len O;exact(proj2(Ow b len O))).
assert(Sep:YvO owns tab stride(array_keys a)(array_nodes a)(array_order a)(YcX a))by(intros b len O;exact(proj1(Ow b len O))).
assert(He:Yo e hp)by exact H.
destruct(YcTl e z hp tab size stride lanes a owns kv(n2w 1)v Contents Sep Owns Cover Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as(stop&new&Hz&Alz&Span&New&Apart&Kept).
split;[exists stop,new;exact(conj Hz(conj New Apart))|].
split;[exact Kept|split;[exists hp,stop;exact(conj H(conj Hz(conj Alz Span)))|]].
split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]].
Qed.
Theorem Yeky:
(forall b len a,owns b len ->YB b len a ->memory t a=memory u a) /\
(exists hu ht,Yo u hu/\Yo t ht/\aligned 3 ht=true/\w2n hu<=w2n ht<=w2n Yz) /\
locals t=locals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u/\
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof using All. exact(proj2 Yekx). Qed.
End InsertOwns.
 
Lemma Ylx p n:aligned 3(Yab p n)=true.
Proof. unfold Yab;apply aligned_align. Qed.
Lemma Y9l {F}(u t:state 64 F)args b ls rt v:code u=Yh ->QJ.entry_call u(strlit "alloc")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->exists p nb,Yo u p/\extra.OPT_MMAP(eval u)args=Some[ValWord nb] /\v=ValWord p/\memory t=memory u/\
memaddrs t=memaddrs u/\be t=be u/\code t=code u/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) /\Yo t(Yab p nb) /\
(w2n p<=w2n Yz ->w2n p+w2n nb<=w2n(Yab p nb)) /\w2n(Yab p nb)<=w2n Yz.
Proof.
intros C(vs&Av&L&_)Run.
pose proof L as L';rewrite C in L'.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew L')as(nb& -> &Ln& ->).
destruct(YdU(set_locals ls(dec_clock u))t nb v C ltac:(unfold Ya;exact Ln)Run)as(p&Hp&Room&Lim& -> &Mem&Glob).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists p,nb;split;[exact Hp|split;[exact Av|split;[reflexivity|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Run)|]]]]]]].
split;[intros k K;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]|].
split;[unfold Yo;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact Room|exact Lim].
Qed.
Lemma word_store {F}(u t:state 64 F)a e dst w:evaluate(panLang.Store a e,u)=(None,t) ->eval u a=Some(ValWord dst) ->eval u e=Some(ValWord w) ->
(forall c,c<>dst ->memory t c=memory u c) /\memory t dst=panSem.Word w/\pred_set.IN dst(memaddrs u) /\
locals t=locals u/\globals t=globals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u.
Proof.
intros Run A E;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,E in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)))as[In|];[injection Run as<-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
split;[intros c Nc;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact In|repeat split].
Qed.
Definition Yekz:=match YMA with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition Yel0:=Eval vm_compute in match Yekz with Seq a _=>a|_=>panLang.Skip end.
Definition YOB:=Eval vm_compute in match Yel0 with If _ a _=>a|_=>panLang.Skip end.
Definition Yel1:=Eval vm_compute in match Yel0 with If _ _ b=>b|_=>panLang.Skip end.
Definition recipient_guard:exp 64:=Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 152)]))(panLang.Const(n2w 0)).
Definition Y3C(off:N)(e:exp 64):prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])e.
Definition Yel2:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "aa");panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]);panLang.Const(n2w 1)].
Definition Yel3:=Eval vm_compute in match Yekz with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r))))))=>r|_=>panLang.Skip end.
Example empty_node_shape:YMA=DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]Yekz.
Proof. vm_compute;reflexivity. Qed.
Example empty_cont_shape:Yekz=Seq Yel0(Seq panLang.Skip(Seq(Y3C 136(panLang.Const(n2w 1)))(Seq Yel2(Seq panLang.Skip(Seq(Y3C 152(Var Local(strlit "aa")))(Seq(Y3C 160(Var Local(strlit "ak")))Yel3)))))).
Proof. vm_compute;reflexivity. Qed.
Example if_piece_shape:Yel0=If recipient_guard YOB Yel1.
Proof. vm_compute;reflexivity. Qed.
Example invoke_tail_marked:Ym6 Yel3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yel4 {F}(s:state 64 F)e a w:eval s e=Some(ValWord a) ->pred_set.IN a(memaddrs s) ->memory s a=panSem.Word w ->eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros E D M;cbn[eval];rewrite E;cbn[mem_load mem_load_f is_wf_shape ValWord].
destruct(classical_dec(pred_set.IN a(memaddrs s)))as[_|N0];[rewrite M;reflexivity|contradiction].
Qed.
Example heap_not_catalog:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))YhC=false.
Proof. vm_compute;reflexivity. Qed.
Lemma Yel5 k:List.In k YhC ->k<>strlit "heap_ptr".
Proof.
intros In E;subst k;pose proof heap_not_catalog as H.
assert(B:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))YhC=true)by(apply existsb_exists;exists(strlit "heap_ptr");split;[exact In|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
 
Lemma Y7X {F}(u t:state 64 F)off e mv:evaluate(Y3C off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall v,eval u e=Some v ->exists w,v=ValWord w) ->exists w,eval u e=Some(ValWord w) /\(forall c,c<>(mv+n2w off)%w ->memory t c=memory u c) /\memory t(mv+n2w off)%w=panSem.Word w/\
pred_set.IN(mv+n2w off)%w(memaddrs u) /\locals t=locals u/\globals t=globals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u.
Proof.
intros Run Lm Wd.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))by exact(Ybe u(strlit "m")mv(n2w off)Lm).
pose proof Run as Run';unfold Y3C in Run';rewrite evaluate_eqn in Run';cbn[evaluate_body]in Run';rewrite A in Run'.
destruct(eval u e)as[v|]eqn:E;[|discriminate Run'].
destruct(Wd v eq_refl)as(w& ->).
exists w;split;[reflexivity|exact(word_store u t _ e _ w Run A E)].
Qed.
 
Fixpoint m_chain(l:list(N*exp 64)):prog 64:=match l with|[]=>panLang.Skip|[(o,e)]=>Y3C o e|(o,e)::r=>Seq(Y3C o e)(m_chain r)end.
Definition word_exp(e:exp 64):=match e with panLang.Const _|panLang.Load One _|Var Local _=>true|_=>false end.
Definition YKF(k:N):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w k)]).
Definition Yel6:=[(32,YKF 152);(88,YKF 192);(96,YKF 200);(112,Var Local(strlit "empty"));(120,panLang.Const(n2w 0));(104,YKF 152)].
Definition Yel7:=[(32,Var Local(strlit "ct"));(88,Var Local(strlit "empty"));(96,panLang.Const(n2w 0));(112,YKF 192);(120,YKF 200);(104,panLang.Const(n2w 0))].
Example call_branch_shape:Yel1=m_chain Yel6.
Proof. vm_compute;reflexivity. Qed.
Definition creation_call:prog 64:=panLang.Call(Some(None,None))(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")].
Example creation_branch_shape:YOB=DecCall(strlit "sa")One(strlit "get_account")[Var Local(strlit "sender")]
(DecCall(strlit "ct")One(strlit "alloc")[panLang.Const(n2w 24)](Seq creation_call(m_chain Yel7))).
Proof. vm_compute;reflexivity. Qed.
Lemma Yel8 {F}l(u t:state 64 F)mv:evaluate(m_chain l,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)l ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
(forall c,(forall o e,List.In(o,e)l ->c<>(mv+n2w o)%w) ->memory t c=memory u c) /\
locals t=locals u/\globals t=globals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u.
Proof.
revert u;induction l as[|[o e]r IH];intros u Run Lm Wd.
- cbn[m_chain]in Run;apply skip_run in Run;subst t;repeat split;intros;reflexivity.
- destruct r as[|p r'].
+cbn[m_chain]in Run;destruct(Y7X u t o e mv Run Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w&_&K&_&_&L&G&D&B&C).
split;[intros c N;apply K;exact(N o e(or_introl eq_refl))|exact(conj L(conj G(conj D(conj B C))))].
+change(m_chain((o,e)::p::r'))with(Seq(Y3C o e)(m_chain(p::r')))in Run.
destruct(Ya3 _ _ _ _ Run)as(x&E1&E2).
destruct(Y7X u x o e mv E1 Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w&_&K&_&_&L&G&D&B&C).
destruct(IH x E2 ltac:(rewrite L;exact Lm)ltac:(intros o' e' In s v Ls;rewrite L in Ls;exact(Wd o' e'(or_intror In)s v Ls)))as(K' &L' &G' &D' &B' &C').
split;[intros c N;rewrite(K' c ltac:(intros o' e' In;exact(N o' e'(or_intror In))));apply K;exact(N o e(or_introl eq_refl))|].
split;[congruence|split;[congruence|split;[congruence|split;congruence]]].
Qed.
Lemma Yel9 {F}prefix off literal(u t:state 64 F)mv:let stores:=prefix++[(off,panLang.Const literal)]in
evaluate(m_chain stores,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)stores ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->memory t(mv+n2w off)%w=panSem.Word literal.
Proof.
revert u;induction prefix as[|[o e]rest IH];intros u stores Run Name Wd.
- destruct(Y7X u t off(panLang.Const literal)mv Run Name(fun v E=>Wd _ _(or_introl eq_refl)u v eq_refl E))as(w&E&_&Put&_);cbn[eval]in E;injection E as<-;exact Put.
- assert(Shape:m_chain stores=Seq(Y3C o e)(m_chain(rest++[(off,panLang.Const literal)])))by(destruct rest;reflexivity).
rewrite Shape in Run.
destruct(Ya3 _ _ _ _ Run)as(x&Put&Tail).
destruct(Y7X u x o e mv Put Name(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w&_&_&_&_&L&_).
apply(IH x Tail);[rewrite L;exact Name|].
intros o' e' In y v Ly E;apply(Wd o' e'(or_intror In)y v);[now rewrite<-L|exact E].
Qed.
 
Lemma YelA {F}e r(u t:state 64 F)mv:evaluate(m_chain((32,e)::r),u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e',List.In(o,e')((32,e)::r) ->forall(s:state 64 F)v,locals s=locals u ->eval s e'=Some v ->exists w,v=ValWord w) ->
(forall o e',List.In(o,e')r ->(mv+n2w 32)%w<>(mv+n2w o)%w) ->exists w,eval u e=Some(ValWord w) /\memory t(mv+n2w 32)%w=panSem.Word w/\pred_set.IN(mv+n2w 32)%w(memaddrs u).
Proof.
intros Run Lm Wd Ne;destruct r as[|p r'].
- cbn[m_chain]in Run;destruct(Y7X u t 32 e mv Run Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w&Ew&_&M&D&_).
exists w;exact(conj Ew(conj M D)).
- change(m_chain((32,e)::p::r'))with(Seq(Y3C 32 e)(m_chain(p::r')))in Run.
destruct(Ya3 _ _ _ _ Run)as(x&E1&E2).
destruct(Y7X u x 32 e mv E1 Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w&Ew&_&M&D&L&_).
destruct(Yel8(p::r')x t mv E2 ltac:(rewrite L;exact Lm)ltac:(intros o e' In s v Ls;rewrite L in Ls;exact(Wd o e'(or_intror In)s v Ls)))as(K&_).
exists w;split;[exact Ew|split;[rewrite(K _ Ne);exact M|exact D]].
Qed.
 
Lemma YelB {F}(s t:state 64 F)tab size stride lanes B:YAG s(n2w 88)tab size stride B ->sourceBase<=w2n tab ->8<=stride ->YkF size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,Yo s hs ->exists ht,Yo t ht/\aligned 3 ht=true/\w2n hs<=w2n ht<=w2n Yz) ->
(forall c,w2n tab<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->YAG t(n2w 88)tab size stride B.
Proof.
intros(hp&a&H&Al&Lim&Ct&Out&End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht&Ht&Alt&Lo&Hi).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(YfL s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1&C2);pose proof(Yhi s hp tab size stride a Ct Base Str b n S)as(B88&N24&_).
pose proof(End b n S)as Eb.
assert(Tb:w2n tab<=w2n b).
{ unfold YnJ,YV in Out;rewrite W88 in Out.
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];destruct Out as(O1&O2&O3&O4);[lia|destruct O2;lia|destruct O3;lia|destruct O4;lia]. }
apply Keep;lia.
Qed.
Lemma Yxq(mv:word 64)o:w2n mv+o<dimword 64 ->w2n(mv+n2w o)%w=w2n mv+o.
Proof. intros B;exact(Yq mv o B). Qed.
 
Lemma YelC {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)r ev:Yo m h0 ->YkJ bo arr pl rows n bs cells m ->mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->eval s6(YKF 152)=Some(ValWord r) ->evaluate(Yel1,s6)=(None,s7) ->
(forall field,(field<=24 \/field=40 \/field=48) ->Yj s7 mv field=Yj s6 mv field) /\(forall x,w2n x<w2n mv ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\locals s7=locals s6/\globals s7=globals s6/\memaddrs s7=memaddrs s6/\
(forall c:word 64,w2n tab<=w2n c ->memory s7 c=memory s6 c) /\memory s7(mv+n2w 32)%w=panSem.Word r/\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im M6 B6 P6 Lm Le Hm Mt Er Run;rewrite call_branch_shape in Run.
pose proof(w2n_lt tab)as Tt.
assert(Wd:forall o e,List.In(o,e)Yel6 ->forall(s:state 64 F)v,locals s=locals s6 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Yel6 List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as<- <-;first[exact(Yg4 s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Le in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yel8 Yel6 s6 s7 mv Run Lm Wd)as(K&L&G&D&B&C).
assert(Ne:forall o e,List.In(o,e)(List.tl Yel6) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[Yel6 List.tl List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia. }
destruct(YelA(YKF 152)(List.tl Yel6)s6 s7 mv Run Lm Wd Ne)as(w&Ew&Mw&Dw).
rewrite Er in Ew;injection Ew as<-.
assert(Far:forall c,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)Yel6 ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[Yel6 List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as<- <-;rewrite Yxq in Out by lia;lia. }
pose proof(YDW bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as C6.
assert(M7:mapped s7)by(split;[rewrite C;exact(proj1 M6)|rewrite D;exact(proj2 M6)]).
assert(B7:be s7=be m)by(rewrite B;exact B6).
split.
{ intros field Small;unfold Yj;apply K;intros o e In E;cbn[Yel6 List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia. }
split;[intros x X;apply K,Far;left;exact X|].
split;[apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s6 s7 C6 M7 B7 G);intros a A;apply K,Far;left;lia|].
split;[exact M7|split;[exact B7|split;[exact L|split;[exact G|split;[exact D|split;[|split;[exact Mw|exact Dw]]]]]]].
intros c Tc;apply K,Far;right;lia.
Qed.
Lemma YelD {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->exists body ls rt v z last,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var k v(set_locals(locals s)z))=(None,last) /\t=YcQ s last k.
Proof.
intros Run;destruct(Ydon _ _ _ _ _ _ _ Run)as(u&last&Edge&Body& ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[eassumption|reflexivity]]].
Qed.
Lemma YelE {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(YcQ s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold YcQ;cbn[set_locals locals];rewrite YcLT;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Definition YelF {F}(m:state 64 F)h0 bo arr pl rows n bs cells(u:state 64 F)(minimum:N):=forall(t:state 64 F)b ls rt v,QJ.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->minimum<=clock t ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->forall hu,Yo u hu ->aligned 3 hu=true ->w2n hu<=w2n Yz ->frozen bo arr pl rows n bs cells m h0 t/\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,Yo t ht/\aligned 3 ht=true/\w2n hu<=w2n ht<=w2n Yz) /\memaddrs t=memaddrs u/\be t=be u/\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").
Definition creation_frame {F}(m:state 64 F)h0 bo arr pl rows n bs cells:=forall(u t:state 64 F)b ls rt v,QJ.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->forall hu,Yo u hu ->aligned 3 hu=true ->w2n hu<=w2n Yz ->frozen bo arr pl rows n bs cells m h0 t/\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,Yo t ht/\aligned 3 ht=true/\w2n hu<=w2n ht<=w2n Yz) /\memaddrs t=memaddrs u/\be t=be u/\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").
 
Definition YelG {F}(s:state 64 F)minimum(x:word 64):=forall(t:state 64 F)b ls rt v,QJ.entry_call s(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->minimum<=clock t ->forall hp,Yo s hp ->aligned 3 hp=true ->w2n hp<=w2n Yz ->w2n x+8<=w2n hp ->memory t x=memory s x.
Lemma YelH {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)ev H6 st pad minimum:Yo m h0 ->YkJ bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->YelF m h0 bo arr pl rows n bs cells s6 minimum ->minimum<=clock s7 ->mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->w2n YG<=w2n h0 ->Yo s6 H6 ->aligned 3 H6=true ->w2n H6<=w2n Yz ->Yb5 s6 st pad YG ->evaluate(YOB,s6)=(None,s7) ->Yj s7 mv 104=panSem.Word(n2w 0) /\
(forall field,(field<=24 \/field=40 \/field=48) ->w2n mv+56<=w2n H6 ->Yj s7 mv field=Yj s6 mv field) /\
(forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 ->YelG s6 minimum x ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\
(forall y,y<>strlit "sa" ->y<>strlit "ct" ->FLOOKUP(locals s7)y=FLOOKUP(locals s6)y) /\memaddrs s7=memaddrs s6/\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
(exists H7 ctv,Yo s7 H7/\aligned 3 H7=true/\aligned 3 ctv=true/\w2n H6<=w2n ctv/\w2n ctv+24<=w2n H7/\w2n H7<=w2n Yz/\
memory s7(mv+n2w 32)%w=panSem.Word ctv) /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im Sp GA Cut M6 B6 P6 Lm Le Hm Mt Fh Hs6 Al6 Li6 Lay Run.
pose proof(w2n_lt tab)as Tt.
assert(H6lo:w2n h0<=w2n H6).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as(_&_& (q&Q&Ql&_) &_).
unfold Yo in Q,Hs6;rewrite Hs6 in Q;injection Q as<-;exact Ql. }
rewrite creation_branch_shape in Run.
destruct(YelD _ _ _ _ _ s6 s7 Run)as(b1&ls1&rt1&v1&u1&last&En1&Ev1&Inner& ->).
destruct(GA u1 b1 ls1 rt1 v1 En1 Ev1 ltac:(pose proof(evaluate_clock _ _ _ _ Inner)as Time;change(clock last<=clock u1)in Time;exact(N.le_trans _ _ _ Cut Time))M6 B6 P6 H6 Hs6 Al6 Li6)as(Pu1&Ku1& (h1&Hh1&Ah1&Lo1&Hi1) &Du1&Bu1&Ks1&Kp1).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in*.
assert(Men:mapped en)by exact(YQ _ _ _ _ Ev1(M6:mapped(set_locals ls1(dec_clock s6)))).
assert(Ben:be en=be m)by(unfold en;cbn[set_var set_locals be];rewrite Bu1;exact B6).
assert(Pen:frozen bo arr pl rows n bs cells m h0 en)by(apply(frozen_same bo arr pl rows n bs cells m h0 u1 en);[reflexivity|exact Pu1]).
assert(Hen:Yo en h1)by exact Hh1.
destruct(YelD _ _ _ _ _ en last Inner)as(b2&ls2&rt2&v2&u2&last2&En2&Ev2&Tail& ->).
destruct(Y9l en u2 _ b2 ls2 rt2 v2(proj1 Men)En2 Ev2)as(p&nb&Hp&Av& -> &Mu2&Du2&Bu2&Cu2&Gu2&Hn2&Room&Lim2).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp,Hen;rewrite Hen in Hp;injection Hp as<-.
set(en2:=set_var(strlit "ct")(ValWord h1)(set_locals(locals en)u2))in*.
assert(Men2:mapped en2)by(split;[exact(eq_trans Cu2(proj1 Men))|exact(eq_trans Du2(proj2 Men))]).
assert(Ben2:be en2=be m)by(unfold en2;cbn[set_var set_locals be];rewrite Bu2;exact Ben).
assert(Ghk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en2)k=FLOOKUP(globals en)k)by exact Gu2.
assert(He2:Yo en2(Yab h1(n2w 24)))by exact Hn2.
assert(Pen2:frozen bo arr pl rows n bs cells m h0 en2).
{ pose proof(YDW bo arr pl rows n bs cells m h0 en Men Ben Pen)as Cen.
apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 en en2 h1 Cen Hen Men2 Ben2).
- exists(Yab h1(n2w 24));split;[exact He2|split;[change(w2n Yz)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in*;lia|exact Lim2]].
- intros a _;unfold en2;cbn[set_var set_locals memory];rewrite Mu2;reflexivity.
- intros k In;exact(Ghk k(Yel5 k In)). }
destruct(Ya3 _ _ _ _ Tail)as(y1&Ec&Es).
assert(Lct:FLOOKUP(locals en2)(strlit "ct")=Some(ValWord h1))by(unfold en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lay2:Yb5 en2 st pad YG).
{ destruct Lay as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- rewrite(Ghk(strlit "keccak_st")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_st")=Some(ValWord st));rewrite Ks1;exact Ks.
- rewrite(Ghk(strlit "keccak_pad")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_pad")=Some(ValWord pad));rewrite Kp1;exact Kp. }
pose proof(Y2U _ _ _ _ _ Ec)as Ck.
destruct(YbE _ _ _ _ _ Ec Logic.I)as(vs3&b3&ls3&rt3&v3&z3&Args3&L3&Body3&_&Ey1).
assert(Ent3:QJ.entry_call en2(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")]b3 ls3 rt3)by(exists vs3;exact(conj Args3(conj L3 Ck))).
assert(H2lim:w2n h1+24<=w2n(Yab h1(n2w 24)))by(change(w2n Yz)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in*;lia).
destruct(Yegl en2 z3 _ b3 ls3 rt3 v3 st pad(Yab h1(n2w 24))(fun a=>w2n YG<=w2n a/\w2n a+8<=w2n h1)
(proj1 Men2)Ent3 Lay2 He2 Lim2 ltac:(intros a(A&_);exact A)ltac:(intros a(_&A);lia)ltac:(intros vs o Av No;rewrite(Yegt en2(strlit "ct")_ _ h1 vs o Lct Av No);split;[change(w2n Yz)with 2952790016 in Hi1;change(dimword 64)with 18446744073709551616;lia|intros a(_&A);exact A])Body3)as(Kept3&Hz3).
assert(Fn3:FLOOKUP Yh(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(Yi guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
rewrite(Yaj _ _ _ _ _ _ _ _ _(proj1 Men2)Fn3 L3)in Body3.
pose proof(Yegr Yegd _ guestFn_compute_contract_address en2 z3 ls3 _(proj1 Men2)contract_keys Body3)as K3.
destruct(evaluate_invariants _ _ _ _ Body3)as(D3&_&B3&_).
subst y1.
set(y1:=set_locals(locals en2)z3)in*.
assert(My1:mapped y1)by exact(YQ _ _ _ _ Body3(Men2:mapped(set_locals ls3(dec_clock en2)))).
assert(By1:be y1=be m)by(unfold y1;cbn[set_locals be];rewrite B3;exact Ben2).
assert(Py1:frozen bo arr pl rows n bs cells m h0 y1).
{ pose proof(YDW bo arr pl rows n bs cells m h0 en2 Men2 Ben2 Pen2)as Ce2.
apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells en2 y1 Ce2 My1 By1).
- exists(Yab h1(n2w 24));split;[exact Hz3|].
pose proof Ce2 as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q,He2;rewrite He2 in Q;injection Q as<-;split;[exact Ql|exact Lim2].
- intros a(c&Hc&Rd);unfold y1;cbn[set_locals memory];apply Kept3;split;[exact(Sp c a Hc Rd)|].
pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd);lia.
- exact K3. }
assert(Ly1:locals y1=locals en2)by reflexivity.
assert(Lmy:FLOOKUP(locals y1)(strlit "m")=Some(ValWord mv))by(rewrite Ly1;unfold en2;rewrite YgA by discriminate;unfold en;cbn[set_locals locals];rewrite YgA by discriminate;exact Lm).
assert(Ley:FLOOKUP(locals y1)(strlit "empty")=Some(ValWord ev))by(rewrite Ly1;unfold en2;rewrite YgA by discriminate;unfold en;cbn[set_locals locals];rewrite YgA by discriminate;exact Le).
assert(Wd:forall o e,List.In(o,e)Yel7 ->forall(s:state 64 F)v,locals s=locals y1 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Yel7 List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as<- <-;first[exact(Yg4 s _ v Ev)
|cbn[eval]in Ev;rewrite Ls,Ly1,Lct in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;rewrite Ls,Ley in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yel8 Yel7 y1 last2 mv Es Lmy Wd)as(K&L&G&D&B&C).
assert(Ne:forall o e,List.In(o,e)(List.tl Yel7) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[Yel7 List.tl List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia. }
destruct(YelA(Var Local(strlit "ct"))(List.tl Yel7)y1 last2 mv Es Lmy Wd Ne)as(w&Ew&Mw&Dw).
cbn[eval]in Ew;rewrite Ly1,Lct in Ew;injection Ew as<-.
assert(Far:forall c:word 64,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)Yel7 ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[Yel7 List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as<- <-;rewrite Yxq in Out by lia;lia. }
assert(Mlast:mapped last2)by(split;[rewrite C;exact(proj1 My1)|rewrite D;exact(proj2 My1)]).
assert(Blast:be last2=be m)by(rewrite B;exact By1).
assert(Plast:frozen bo arr pl rows n bs cells m h0 last2).
{ pose proof(YDW bo arr pl rows n bs cells m h0 y1 My1 By1 Py1)as Cy.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 y1 last2 Cy Mlast Blast G).
intros a A;apply K,Far;left;lia. }
assert(Dy:memaddrs y1=memaddrs s6)by(transitivity(memaddrs en2);[exact D3|transitivity(memaddrs en);[exact Du2|exact Du1]]).
split.
{ exact(Yel9(List.firstn 5 Yel7)104(n2w 0)y1 last2 mv Es Lmy Wd). }
split.
{ intros field Small Fit;unfold Yj;cbn[YcQ set_locals memory].
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yxq;lia).
rewrite K by(intros o e In E;cbn[Yel7 List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
unfold y1;cbn[set_locals memory];rewrite(Kept3(mv+n2w field)%w ltac:(split;lia)).
unfold en2;cbn[set_var set_locals memory];rewrite Mu2;apply Ku1;lia. }
split.
{ intros x Floor Below Lookup;cbn[YcQ set_locals memory].
rewrite(K x(Far x ltac:(left;lia)));unfold y1;cbn[set_locals memory].
rewrite(Kept3 x ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2.
refine(Lookup u1 b1 ls1 rt1 v1 En1 Ev1 _ H6 Hs6 Al6 Li6 ltac:(lia));pose proof(evaluate_clock _ _ _ _ Inner)as Time;change(clock last2<=clock u1)in Time;change(minimum<=clock last2)in Cut;lia. }
split;[apply(frozen_same bo arr pl rows n bs cells m h0 last2);[reflexivity|exact Plast]|].
split;[split;[exact(proj1 Mlast)|exact(proj2 Mlast)]|].
split;[exact Blast|].
split;[intros y Na Nc;rewrite(YelE s6 _ _ y ltac:(intros E;exact(Na(eq_sym E))));rewrite(YelE en _ _ y ltac:(intros E;exact(Nc(eq_sym E))));rewrite L,Ly1;unfold en2;rewrite YgA by(intros E;exact(Nc(eq_sym E)));unfold en;cbn[set_locals locals];rewrite YgA by(intros E;exact(Na(eq_sym E)));reflexivity|].
split;[cbn[YcQ set_locals memaddrs];rewrite D;exact Dy|].
split;[intros c C1 C2;cbn[YcQ set_locals memory];rewrite(K c(Far c ltac:(right;lia)));unfold y1;cbn[set_locals memory];rewrite(Kept3 c ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2;unfold en;cbn[set_var set_locals memory];exact(Ku1 c ltac:(lia)C2)|].
split;[exists(Yab h1(n2w 24)),h1;split;[unfold Yo;cbn[YcQ set_locals globals];rewrite G;exact Hz3|]|rewrite<-Dy;exact Dw].
split;[exact(Ylx h1(n2w 24))|split;[exact Ah1|]];split;[lia|split;[lia|split;[exact Lim2|cbn[YcQ set_locals memory];exact Mw]]].
Qed.
Lemma YelI {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->eval s(Cmp asm.Equal e1 e2)=Some(ValWord(if bool_decide(a=b)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma YelJ {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->mk p=true ->u=s.
Proof. intros P M;destruct P;[reflexivity|congruence|congruence|congruence]. Qed.
 
Definition YelK {F}(s:state 64 F) (msg fence:word 64):=Yj s msg 104=panSem.Word(n2w 0) /\
exists(key lo hi hp:word 64)warm,Yj s msg 32=panSem.Word key/\Yo s hp/\
aligned 3 key=true/\w2n msg+176<=w2n key/\w2n fence<=w2n lo/\24<=w2n hi-w2n lo/\w2n hi<=w2n hp/\
Yb6 20(fun b len=>b=lo/\len=w2n hi-w2n lo)key/\
List.Forall2(YaR s msg)message_access_rows warm/\
(forall r,List.In r warm ->YaB s hp r/\
forall b len,YZ r b len ->YV lo(w2n hi-w2n lo)b len).
Example memzero_heap_keys:Yege Yegg[strlit "heap_ptr"](Yi guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=Yh ->Yo s p ->evaluate(Yi guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->Yo t(Yab p(n2w 176)) /\ret=ValWord p.
Proof.
intros C Hp E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
pose proof(Yt3 _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst last.
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWO in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof memzero_heap_keys as K;unfold Yege in K;cbn[forallb]in K;rewrite Bool.andb_true_r in K;apply Bool.andb_true_iff in K as(Cl&Sf).
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yar _ _ Cl(Yi guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
split;[|reflexivity].
unfold Yo;cbn[YcQ empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
 
Lemma YelL {F}(u t:state 64 F)off e mv:mapped u ->evaluate(Y3C off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->w2n mv+off<dimword 64 ->
(forall c,w2n c<w2n mv ->memory t c=memory u c) /\locals t=locals u/\globals t=globals u/\memaddrs t=memaddrs u/\be t=be u/\code t=code u.
Proof.
intros Mu Run Lm Fit.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))by exact(Ybe u(strlit "m")mv(n2w off)Lm).
unfold Y3C in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e)as[v|];[|discriminate Run].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection Run as<-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
assert(Fl:w2n mv<=w2n(mv+n2w off)%w)by(rewrite Yxq by lia;lia).
split;[intros c Lc;exact(stores_above _ _ _ _(w2n mv)Fl W c Lc)|repeat split].
Qed.
Lemma YelM(p n:word 64):w2n p+w2n n+7<dimword 64 ->w2n p+w2n n<=w2n(Yab p n).
Proof.
intros B;unfold Yab;rewrite w2n_align;change(N.pow 2 3)with 8.
assert(W:w2n(p+(n+n2w 7))%w=w2n p+w2n n+7).
{ unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
rewrite(N.mod_small(w2n n+7))by lia;rewrite N.mod_small by lia;lia. }
rewrite W;pose proof(N.div_mod(w2n p+w2n n+7)8 ltac:(lia))as D;pose proof(N.mod_lt(w2n p+w2n n+7)8 ltac:(lia));lia.
Qed.
 
Definition Ylp(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")|_=>false end.
Definition YjI:=Eval vm_compute in match first_mark Ylp(Ydg false)with Some p=>p|None=>panLang.Skip end.
Definition YZV:=match YjI with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Fixpoint stores_of(p:prog 64):list(N*exp 64):=match p with|Seq(panLang.Store(Op asm.Add[Var Local x;panLang.Const c])e)r=>if bool_decide(x=strlit "m")then(w2n c,e)::stores_of r else[]
|_=>[]end.
Fixpoint seq_stores(l:list(N*exp 64))(k:prog 64):prog 64:=match l with[]=>k|(o,e)::r=>Seq(Y3C o e)(seq_stores r k)end.
Definition YelN:=Eval vm_compute in stores_of YZV.
Example msg_node_shape:YjI=DecCall(strlit "m")One(strlit "msg_new")[]YZV.
Proof. vm_compute;reflexivity. Qed.
Example msg_cont_shape:YZV=seq_stores YelN YtD.
Proof. vm_compute;reflexivity. Qed.
Example msg_store_offsets:forallb(fun x=>fst x<?176)YelN=true.
Proof. vm_compute;reflexivity. Qed.
Example msg_sponge_keys:forallb(fun k=>keeps_key k Yegh YjI)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YelO {F}l k root(st0 s:state 64 F)site mv:caller_path Ym6 YcP site(seq_stores l k)s ->reached root st0(seq_stores l k)s ->mapped s ->FLOOKUP(locals s)(strlit "m")=Some(ValWord mv) ->(forall o e,List.In(o,e)l ->w2n mv+o<dimword 64) ->exists t,caller_path Ym6 YcP site k t/\reached root st0 k t/\
(forall c,w2n c<w2n mv ->memory t c=memory s c) /\locals t=locals s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s.
Proof.
revert s;induction l as[|[o e]r IH];intros s P Q Ms Lm Fit.
- exists s;split;[exact P|split;[exact Q|repeat split]].
- cbn[seq_stores]in P,Q.
destruct(YvJ _ _ _ _ _ _ _ _ Q P eq_refl)as(x&E&P' &Q').
destruct(YelL s x o e mv Ms E Lm(Fit o e(or_introl eq_refl)))as(K&L&G&D&B&C).
destruct(IH x P' Q' ltac:(split;[rewrite C;exact(proj1 Ms)|rewrite D;exact(proj2 Ms)])ltac:(rewrite L;exact Lm)ltac:(intros o' e' In;exact(Fit o' e'(or_intror In))))as(t&Pt&Qt&Kt&Lt&Gt&Dt&Bt&Ct).
exists t;split;[exact Pt|split;[exact Qt|split;[intros c Lc;rewrite(Kt c Lc);exact(K c Lc)|repeat split;congruence]]].
Qed.
 
Lemma YelP {F}(m sn:state 64 F)h0 bo arr pl rows n bs cells site:Yo m h0 ->YkJ bo arr pl rows n bs cells m ->mapped sn ->be sn=be m ->frozen bo arr pl rows n bs cells m h0 sn ->(forall hp,Yo sn hp ->aligned 3 hp=true) ->
(forall hp,Yo sn hp ->sourceBase<=w2n hp) ->caller_path Ym6 YcP site YtD sn ->exists s1 tab stop,caller_path Ym6 YcP site YKI s1/\child_run YtD sn YKI s1/\
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) /\YxJ s1 tab stop 20 24/\Yo sn tab/\
frozen bo arr pl rows n bs cells m h0 s1/\mapped s1/\be s1=be m/\
(forall y,y<>strlit "aa" ->FLOOKUP(locals s1)y=FLOOKUP(locals sn)y) /\
(forall x,w2n x+8<=w2n tab ->memory s1 x=memory sn x).
Proof.
intros H0 Im Ms Bs Ps Al Base R.
pose proof(YDW bo arr pl rows n bs cells m h0 sn Ms Bs Ps)as Cs.
pose proof Cs as(_&_& (tab&Tab&Lo&Hi) &_).
rewrite aa_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 Ms),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y2j ent mid tab 20 24 32 _ Ms Tab(Base tab Tab)Hi(Al tab Tab)ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:Yefg(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Yeg2 sn mid _ _ _ _ _ _ tab Af Ms Enter Ev Tab Hi)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(_&_&Byte&_).
assert(Pm:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 sn mid tab Cs Tab);[| |exact Grow|exact Low|exact Keys].
- exact(YQ _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
- rewrite Byte;exact Bs. }
exists(set_var(strlit "aa")(ValWord tab)(set_locals(locals sn)mid)),tab,stop.
split;[exact Path|split;[rewrite aa_node_shape;eapply continuation_run;eassumption|split;[|split;[|split;[exact Tab|]]]]].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
- exact Created.
- split;[apply(frozen_frame bo arr pl rows n bs cells m h0 mid);[reflexivity|exact Pm]|split].
+exact(YQ _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
+split;[cbn[set_var set_locals be];rewrite Byte;exact Bs|].
split;[|exact Low];intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
 
 
Definition YelQ {F}(s:state 64 F)mv(valid:word 64->Prop):=exists key,Yj s mv 24=panSem.Word key/\eval s(YKF 152)=Some(ValWord key) /\valid key.
Definition YelR {F}(s:state 64 F)mv(valid:word 64->Prop):=exists key,Yj s mv 24=panSem.Word key/\((key<>n2w 0 ->Yj s mv 32=panSem.Word key) /\(key=n2w 0 ->YelK s mv mv)) /\valid key.
Definition YelS {F}(a site:state 64 F)mv:=forall field value,(field<=24 \/field=40 \/field=48) ->
(forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->Yj s1 mv field=value) ->Yj site mv field=value.
Definition YelT {F}(a site:state 64 F)(mv:word 64):=forall x,w2n YG<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached YjI a YOB u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n mv ->memory u y=memory a y) ->YelG u(clock site)x) ->memory site x=memory a x.
 
Definition mark_bind(x f:string)(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit x) &&bool_decide(g=strlit f)|_=>false end.
Definition YelU:=Eval vm_compute in match first_mark(mark_bind "sender" "alloc")(Ydg false)with Some p=>p|None=>panLang.Skip end.
Definition YelV:=Eval vm_compute in match first_mark(mark_bind "al_keys" "alloc")(Ydg false)with Some p=>p|None=>panLang.Skip end.
Definition YelW(p:prog 64):=match p with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition YelX:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)];panLang.Const(n2w 8)].
Fixpoint spine_keeps(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with|Seq a b=>keeps_local x a&&spine_keeps x mk b|Dec k _ _ b=>negb(bool_decide(k=x)) &&spine_keeps x mk b|DecCall k _ _ _ b=>negb(bool_decide(k=x)) &&spine_keeps x mk b|_=>true end.
Example sender_node_shape:YelU=DecCall(strlit "sender")One(strlit "alloc")[panLang.Const(n2w 24)](YelW YelU).
Proof. vm_compute;reflexivity. Qed.
Example keys_node_shape:YelV=DecCall(strlit "al_keys")One(strlit "alloc")[YelX](YelW YelV).
Proof. vm_compute;reflexivity. Qed.
Example alloc_observers:forallb(YaG Ylp QcG.writer_family)(functions guestAst)=true/\
forallb(YaG(mark_bind "sender" "alloc")QcG.writer_family)(functions guestAst)=true/\
forallb(YaG(mark_bind "al_keys" "alloc")QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_floor_checks:YC0(Ydg false)=true/\
YC0(YelW YelU)=true/\YC0(YelW YelV)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_locals_kept:spine_keeps(strlit "sender")Ylp(YelW YelU)=true/\
spine_keeps(strlit "al_keys")Ylp(YelW YelV)=true/\spine_keeps(strlit "nkeys")Ylp(YelW YelV)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_first_marks:first_mark(fun p=>Ylp p||mark_bind "sender" "alloc" p)(Ydg false)=Some YelU/\
first_mark(fun p=>Ylp p||mark_bind "al_keys" "alloc" p)(YelW YelU)=Some YelV.
Proof. vm_compute;split;reflexivity. Qed.
Example alloc_nodes_differ:Ylp YelU=false/\Ylp YelV=false/\mark_bind "sender" "alloc" YjI=false/\
mark_bind "al_keys" "alloc" YjI=false/\Ylp YjI=true/\mark_bind "sender" "alloc" YelU=true/\mark_bind "al_keys" "alloc" YelV=true.
Proof. vm_compute;repeat split. Qed.
Lemma YelY {F}x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_keeps x mk p=true ->FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros K;[reflexivity| | |];cbn[spine_keeps]in K;rewrite Mk in K;apply andb_true_iff in K as(K1&K2).
- rewrite(IH K2);apply YgA;intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1.
- rewrite(IH K2);exact(YeJ x(a,s)K1 None mid Ev(or_introl eq_refl)).
- rewrite(IH K2);rewrite YgA;[reflexivity|intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1].
Qed.
Lemma YelZ {F}mk m2 target(u:state 64 F)p s:caller_path mk target u p s ->caller_path(fun q=>mk q||m2 q)target u p s \/exists nd sn,m2 nd=true/\caller_path(fun q=>mk q||m2 q)nd sn p s/\caller_path mk target u nd sn.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- left;apply at_mark;rewrite Mk;reflexivity.
- destruct(m2(Dec k sh e b))eqn:M2.
+right;exists(Dec k sh e b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_dec;eassumption]].
+destruct IH as[L|(nd&sn&An&L&R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];eapply after_dec;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(Seq a b))eqn:M2.
+right;exists(Seq a b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_seq;eassumption]].
+destruct IH as[L|(nd&sn&An&L&R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];eapply after_seq;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(DecCall k sh f args q))eqn:M2.
+right;exists(DecCall k sh f args q),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_bind;eassumption]].
+destruct IH as[L|(nd&sn&An&L&R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];eapply after_bind;try eassumption;rewrite Mk,M2;reflexivity.
Qed.
Theorem Yela {F}(mid a:state 64 F)h0 mv nk:mapped mid ->Yo mid h0 ->88<=w2n h0 ->w2n h0<=w2n Yz ->caller_path Ylp YjI a(Ydg false)mid ->Yo a mv ->FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) ->52*w2n nk+8<dimword 64 ->w2n nk<9223372036854775808 ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) /\
(exists akv nk',FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk') /\
w2n nk'<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk'<=w2n mv).
Proof.
intros Mmid H0 G88 Lh P Ha Lnk Nfit Nb.
destruct alloc_observers as(Om&Os&Ok);destruct alloc_floor_checks as(Ff&Fs&Fk);destruct alloc_locals_kept as(Ks&Kk&Kn).
destruct alloc_first_marks as(F1&F2);destruct alloc_nodes_differ as(D1&D2&D3&D4&D5&D6&D7).
assert(Init:YjJ(Yky(w2n h0))mid)by(exists h0;split;[exact H0|lia]).
change(w2n Yz)with 2952790016 in Lh.
 
destruct(YelZ Ylp(mark_bind "sender" "alloc")YjI a _ mid P)as[L|(nd&ss&An&Pss&Rest)].
{ exfalso;pose proof(Yeh2 _ _ _ _ _ L)as Fm;rewrite F1 in Fm.
pose proof(f_equal(option_map Ylp)Fm)as G;vm_compute in G;discriminate G. }
pose proof(Yeh2 _ _ _ _ _ Pss)as Fm;rewrite F1 in Fm;injection Fm as<-.
pose proof(cut_path_reaches _ _ _ _ _ Pss)as Rss.
pose proof(path_mapped _ _ _ _ Mmid Rss)as Mss.
destruct(Yph(mark_bind "sender" "alloc")_ mid ss YelU(w2n h0)Os(proj1 Mmid)Ff Init Rss D6)as(hs&Hs&Ls&Us).
rewrite sender_node_shape in Rest,Rss.
inversion Rest as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v ms Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Y9l ss ms _ _ _ _ _(proj1 Mss)Enter Ev)as(p&nb&Hp&Av& -> &_&_&_&Csd&_&Hn&Room&Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp;rewrite Hs in Hp;injection Hp as<-.
pose proof(Room Us)as Room';change(w2n(n2w 24:word 64))with 24 in Room';change(w2n Yz)with 2952790016 in Us.
change(w2n Yz)with 2952790016 in Lim.
set(ss':=set_var(strlit "sender")(ValWord hs)(set_locals(locals ss)ms))in*.
assert(Rss':reached(Ydg false)mid(YelW YelU)ss')by(rewrite sender_node_shape;eapply reached_child;[exact Rss|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Cs':code ss'=Yh)by(unfold ss';cbn[set_var set_locals code];rewrite Csd;exact(proj1 Mss)).
assert(Init1:YjJ(Yky(w2n(Yab hs(n2w 24))))ss')by(exists(Yab hs(n2w 24));split;[exact Hn|change(w2n Yz)with 2952790016;lia]).
destruct(Yph Ylp(YelW YelU)ss' a YjI _ Om Cs' Fs Init1(cut_path_reaches _ _ _ _ _ Path)D5)as(ha&Ha1&La1&_).
unfold Yo in Ha;rewrite Ha in Ha1;injection Ha1 as<-.
pose proof(YelY _ _ _ _ _ _ Path Ks)as Lsa.
assert(Lss:FLOOKUP(locals ss')(strlit "sender")=Some(ValWord hs))by(unfold ss';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
split;[exists hs;split;[rewrite Lsa;exact Lss|split;lia]|].
 
destruct(YelZ Ylp(mark_bind "al_keys" "alloc")YjI a _ ss' Path)as[L2|(nd2&sk&An2&Pk&Rest2)].
{ exfalso;pose proof(Yeh2 _ _ _ _ _ L2)as Fm2;change(first_mark(fun q=>Ylp q||mark_bind "al_keys" "alloc" q)(YelW YelU)=Some YjI)in Fm2;rewrite F2 in Fm2.
pose proof(f_equal(option_map Ylp)Fm2)as G;vm_compute in G;discriminate G. }
pose proof(Yeh2 _ _ _ _ _ Pk)as Fm2;change(first_mark(fun q=>Ylp q||mark_bind "al_keys" "alloc" q)(YelW YelU)=Some nd2)in Fm2;rewrite F2 in Fm2;injection Fm2 as<-.
assert(Rk:reached(Ydg false)mid YelV sk)by exact(Yn _ _ _ _ _ _ Rss'(cut_path_reaches _ _ _ _ _ Pk)).
pose proof(path_mapped _ _ _ _ Mmid Rk)as Msk.
destruct(Yph(mark_bind "al_keys" "alloc")_ mid sk YelV(w2n h0)Ok(proj1 Mmid)Ff Init Rk D7)as(hk&Hk&Lk&Uk).
rewrite keys_node_shape in Rest2.
inversion Rest2 as[Mk2|? ? ? ? ? ? Mk2|? ? ? ? Mk2|k2 sh2 f2 args2 q2 s2 pc2 ls2 rt2 v2 mk Mk2 Enter2 Ev2 S12 S22 Path2];subst;try(vm_compute in Mk2;discriminate Mk2).
destruct(Y9l sk mk _ _ _ _ _(proj1 Msk)Enter2 Ev2)as(p2&nb&Hp2&Av2& -> &_&_&_&Cd2&_&Hn2&Room2&Lim2).
unfold Yo in Hp2;rewrite Hk in Hp2;injection Hp2 as<-.
set(sk':=set_var(strlit "al_keys")(ValWord hk)(set_locals(locals sk)mk))in*.
pose proof(YelY _ _ _ _ _ _ Path2 Kn)as Lnk2.
assert(Lnks:FLOOKUP(locals sk)(strlit "nkeys")=Some(ValWord nk)).
{ rewrite<-Lnk;rewrite Lnk2;unfold sk';rewrite YgA by discriminate;reflexivity. }
assert(Ek:eval sk YelX=Some(ValWord(nk*n2w 52+(n2w 8+n2w 0))%w))by(cbn[YelX eval extra.OPT_MMAP];rewrite Lnks;reflexivity).
cbn[extra.OPT_MMAP]in Av2;rewrite Ek in Av2;injection Av2 as Enb.
assert(Wn:w2n nb=w2n nk*52+8).
{ rewrite<-Enb,(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nk)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;reflexivity. }
pose proof(Room2 Uk)as Room2';change(w2n Yz)with 2952790016 in Uk.
change(w2n Yz)with 2952790016 in Lim2.
assert(Cs2:code sk'=Yh)by(unfold sk';cbn[set_var set_locals code];rewrite Cd2;exact(proj1 Msk)).
assert(Init2:YjJ(Yky(w2n(Yab hk nb)))sk')by(exists(Yab hk nb);split;[exact Hn2|change(w2n Yz)with 2952790016;lia]).
destruct(Yph Ylp(YelW YelV)sk' a YjI _ Om Cs2 Fk Init2(cut_path_reaches _ _ _ _ _ Path2)D5)as(ha2&Ha2&La2&_).
rewrite Ha in Ha2;injection Ha2 as<-.
pose proof(YelY _ _ _ _ _ _ Path2 Kk)as Lak.
assert(Lks:FLOOKUP(locals sk')(strlit "al_keys")=Some(ValWord hk))by(unfold sk';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
exists hk,nk;split;[rewrite Lak;exact Lks|split;[exact Lnk|split;[exact Nb|split;lia]]].
Qed.
 
End Qjn.
Module Qb1q.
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
Import SourceSemantics.
Import Qh0 QZ QQ.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma Yelb(vs:list(word_lab 64))dst mem mem' a:mem_stores dst vs ordinaryDomain mem=Some mem' ->w2n a<w2n dst ->mem' a=mem a.
Proof.
revert dst mem;induction vs as[|v vs IH];intros dst mem Write Before;cbn[mem_stores]in Write;[injection Write as<-;reflexivity|].
unfold mem_store in Write;destruct(classical_dec _)as[Domain|]in Write;[|discriminate Write].
pose proof(YCp dst Domain)as(_&Limit).
assert(Next:w2n(dst+byte.bytes_in_word)%w=w2n dst+8)by(change(w2n(dst+n2w 8)%w=w2n dst+8);apply Yq;change(w2n dst+8<=33806089704)in Limit;change(w2n dst+8<18446744073709551616);lia).
rewrite(IH _ _ Write ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM.
destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Theorem Yelc {F}(s t:state 64 F)address rhs dst a r:mapped s ->eval s address=Some(ValWord dst) ->w2n a<w2n dst ->evaluate(Store address rhs,s)=(r,t) ->locals t=locals s/\globals t=globals s/\memory t a=memory s a.
Proof.
intros(_&Dom)D Before Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D in Run.
destruct(eval s rhs)as[v|]in Run;[|injection Run as _<-;repeat split;reflexivity].
cbn[ValWord]in Run;rewrite Dom in Run;destruct(mem_stores dst(flatten v)ordinaryDomain(memory s))as[mem|]eqn:Write in Run;injection Run as _<-;repeat split;try reflexivity.
exact(Yelb _ _ _ _ a Write Before).
Qed.
End Qb1q.
Module Qb1r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY QaN QdP Qds Qam QcV.
Import panProps.
Import Q1c QaO.
Import SourceSemantics Parameters.
Import QQ Qb1q Qh0 Qbc QY6.
Local Opaque evaluate.
Lemma Yeld {F}(s t:state 64 F)address source dst:mapped s ->eval s address=Some(ValWord dst) ->evaluate(panLang.Store address(panLang.Load One source),s)=(None,t) ->ordinaryDomain dst.
Proof.
intros[_ Dom]A Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval s(panLang.Load One source))as[v|]eqn:R in Run;[|discriminate].
destruct(Yg4 _ _ _ R)as[w ->];cbn[flatten ValWord mem_stores]in Run.
unfold mem_store in Run;rewrite Dom in Run;destruct(classical_dec _)as[D|]in Run;[exact D|discriminate].
Qed.
Theorem Yele {F}(s t:state 64 F)array j a:mapped s ->Ya s(strlit "al_addrs")array ->Ya s YuX(n2w j) ->w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->evaluate(YIx,s)=(None,t) ->memory t a=memory s a/\w2n array+(j+2)*8<dimword 64/\Ya t YuX(n2w(j+1)).
Proof.
intros M A I Before Fit Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya3 _ _ _ _ Tail)as(z&Bump&Next).
destruct(YcY _ _ _ _ Bump)as(w&_& ->);destruct(YcY _ _ _ _ Next)as(w2&_& ->).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en YuX(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Dst:eval en Y7T=Some(ValWord(Ygr array(n2w(j+1))8))).
{ cbn[Y7T eval extra.OPT_MMAP];rewrite Ae,(Ybe en _ _ _ Ie),word_add_n2w.
unfold Ygr;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybve array(j+1)Fit)as Offset.
pose proof(Yeld en u _ _ _ M Dst Put)as D.
pose proof(YCp _ D)as(_&Limit);rewrite Offset in Limit.
destruct(Yelc en u _ _ _ a None M Dst ltac:(rewrite Offset;lia)Put)as(_&_&Keep).
split;[exact Keep|split].
- change(w2n array+(j+1)*8+8<=33806089704)in Limit;change(w2n array+(j+2)*8<18446744073709551616);lia.
- pose proof(YhO YuX YIx 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
Theorem Yelf {F} array a:forall j(s t:state 64 F),mapped s ->Ya s(strlit "al_addrs")array ->Ya s YuX(n2w j) ->w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->evaluate(YTP,s)=(None,t) ->memory t a=memory s a.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I Before Fit Run.
change(evaluate(While Ybvx YIx,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ybvx)as[[[w]| | ]|]in Run;try discriminate.
destruct(negb _)in Run;[|injection Run as<-;reflexivity].
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
destruct(evaluate(YIx,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfT YIx eq_refl _ _ _ Row)as Exit;destruct r;try discriminate;contradiction. }
destruct(Yele(dec_clock s)u array j a M A I Before Fit Row)as(Keep&Next&Iu).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaO.Ybi(strlit "al_addrs")YIx eq_refl _ _ _ Row Logic.I);exact A).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
rewrite(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YQ _ _ _ _ Row M)Au Iu Before ltac:(replace(j+1+1)with(j+2)by lia;exact Next)Run);exact Keep.
Qed.
Import QZw QaX.
Theorem Yelg {F}(s t:state 64 F)array a:mapped s ->Ya s(strlit "al_addrs")array ->w2n a<w2n array ->follows_route YbwB YXp s YuZ t ->memory t a=memory s a.
Proof.
intros M A Before Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst.
match goal with E:evaluate(Ybvd,s)=(None,u) |- _=>pose proof E as Put end.
destruct(Yelc s u(Var Local(strlit "al_addrs"))_ array a None M A Before Put)as(Lu&_&Keep).
pose proof(YCp _(Yeld s u(Var Local(strlit "al_addrs"))_ array M A Put))as(_&Limit).
pose proof(YQ _ _ _ _ Put M)as Mu.
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YTP,?st)=(None,?last) |- _=>assert(Ptr:Ya st(strlit "al_addrs")array)by(apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]);rewrite(Yelf array a 0 st last Mu Ptr(YaS _ _ _)Before ltac:(change(w2n array+8<18446744073709551616);change(w2n array+8<=33806089704)in Limit;lia)E);exact Keep end.
Qed.
End Qb1r.
Module Qb1s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY QaN QdP Qds Qam QcV.
Import panProps.
Import Q1c QaO.
Import SourceSemantics Parameters.
Import QQ Qb1q Qh0 Qbc QY6.
Local Opaque evaluate.
Import Qb1r QtO Qor Qeq SiteTracker QJ.
Definition Yelh {F}(s:state 64 F)array:=mapped s/\ Ya s(strlit "al_addrs")array/\ exists j,Ya s YuX(n2w j) /\
w2n array+(j+1)*8<dimword 64.
Lemma Yeli {F}(s t:state 64 F)array(a:word 64):w2n a<w2n array ->Yelh s array ->evaluate(YIx,s)=(None,t) ->Yelh t array.
Proof.
intros Low(M&A&j&I&Fit)Row.
destruct(Yele s t array j a M A I Low Fit Row)as(_&Next&J).
split;[exact(YQ _ _ _ _ Row M)|split].
- unfold Ya;rewrite(QaO.Ybi(strlit "al_addrs")YIx eq_refl _ _ _ Row Logic.I);exact A.
- exists(j+1);split;[exact J|replace(j+1+1)with(j+2)by lia;exact Next].
Qed.
Local Lemma Yelj {F}(s u:state 64 F):
~lreach(Seq Ybvt Ybcr)s Ybvc u.
Proof.
intro At;destruct(lreach_seq _ _ _ _ _ At)as[(Bad&_)|[Left|(v&_&Right)]];[discriminate Bad| |].
all:match goal with P:lreach _ _ _ _|- _=>destruct(lreach_first _ _ _ _ P)as[(Bad&_)|(q&w&Edge&_)];[discriminate Bad|inversion Edge]end.
Qed.
Theorem Yelk {F}(s u:state 64 F)array(a:word 64):w2n a<w2n array ->Yelh s array ->lreach YTP s Ybvc u ->exists dst,eval u Y7T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros Low Init At.
change(lreach(While Ybvx YIx)s Ybvc u)in At.
assert(Step:forall(x y:state 64 F)r w,Yelh x array ->eval x Ybvx=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(YIx,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->Yelh y array).
{ intros x y r w Cur _ _ _ Row[->| ->].
- exact(Yeli(dec_clock x)y array a Low Cur Row).
- exfalso;exact(YfT YIx eq_refl _ _ _ Row). }
destruct(YdPM _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w& (M&A&j&I&Fit) &G&Nz&Row)];[discriminate Bad|].
rewrite address_row_code in Row.
destruct(lreach_dec _ _ _ _ _ _ _ Row)as[(Bad&_)|(acc&_&Body)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad&_)|[Here|(z&_&After)]];[discriminate Bad| |exfalso;exact(Yelj _ _ After)].
destruct(lreach_first _ _ _ _ Here)as[(_& ->)|(q&y&Edge&_)];[|inversion Edge].
set(en:=set_var(strlit "acc")acc(dec_clock x)).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en YuX(n2w j))by(apply Yat;[discriminate|exact I]).
exists(Ygr array(n2w(j+1))8);split.
- change(eval en Y7T=Some(ValWord(Ygr array(n2w(j+1))8)));cbn[Y7T eval extra.OPT_MMAP];rewrite Ae,(Ybe en _ _ _ Ie),word_add_n2w.
unfold Ygr;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite(Ybve _ _ Fit);lia.
Qed.
End Qb1s.
Module Qb1t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ Qaf SiteTracker QQ QN Qad QU Qbc Qaa Qao Qeq Qh0 Qb1r Qb1s QZw Qae Qab QmO QHG QaT QaN QtI Qc1 QbB QaL Qaw Qor Qdd Q4K QY6 QaO Qbw Qa4 QCE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qb0v Qb0i Qb0h Qb0e QAm Qcf Qa4 QCE QnD Qfl Qcl QcP Qax Qbg QGR Qbu QcG Qc4 QaS Qwa Q4K QbX Qy8 Qv6 Qbp QbI Qeu QF5 QiB.
Local Abbreviation body:=(before_mark Ym6(Ydg false)).
Definition Yell(p:prog 64):=match p with|Store(Op _[Var Local k;_])_=>bool_decide(k=strlit "al_addrs")|_=>false end.
Definition cut_builder:=before_mark Ym6 YXp.
Definition after_rows:=before_mark Ym6 YuZ.
Local Example cut_builder_code:cut_builder=Seq Ybvd(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YuX One(panLang.Const(n2w 0))(Seq YTP after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites Yell after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(Yu0(strlit "al_addrs"))Yell body=Some(DecCall(strlit "al_addrs")One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(YaG Yell Qb0i.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array(a:word 64):mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->lreach cut_builder en Ybvc u ->exists dst,eval u Y7T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad&_)|[Left|(v&Put&Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad&_)|(q&w&Edge&_)];[discriminate Bad|inversion Edge]. }
pose proof(Yeld en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YCp _ D)as(_&Limit);pose proof(YQ _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad&_)|(nkeys&V&Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad&_)|(idx&V&Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- eapply(Yelk _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact A]].
+exists 0;split;[apply YaS|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ Yell Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.
Local Lemma listed_lexical {F}(m u:state 64 F):code m=Yh ->reached body m Ybvc u ->lreach body m Ybvc u.
Proof.
intros Cm R;destruct(YNo _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(YDu no_mark clean clean_calls _ _ _ _(YP _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _ Cm _ _ Rp)as Cs.
pose proof(Yer Yell clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU Yell clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0(a:word 64):mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->w2n a<w2n h0 ->reached body m Ybvc u ->exists dst,eval u Y7T=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u(proj1 M)Site)as Lex.
destruct cut_binding as(args&B).
destruct(YeaM _ _ _ _ m u _ B Lex eq_refl)as(mid&Before&Rest).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(Yph YegD body m mid _(w2n h0)tracked_observer_checked(proj1 M)body_floor_checked ltac:(exists h0;split;[exact H|lia])At eq_refl)as(hp&Heap&Lo&Hi).
destruct(Yl0 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&Sh&Tail)];[discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val hp(proj1 Mm)eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in*.
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply YaS)ltac:(lia)Tail)as(dst&Val&Range).
exists dst;split;[exact Val|lia].
Qed.
Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->Yd0(before_mark Yegx(Ydg false))m(frozen bo arr pl rows n bs cells m h0)Ybvc.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qbg.reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof(Yeh0 m _ _ u At)as Site.
unfold Ybvc in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u Y7T)as[[[dst]| | ]|]eqn:A in Run;destruct(eval u(panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;try solve[injection Run as _<-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _<-;[|exact Live].
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d&E&Range).
change(eval u Y7T=Some(ValWord dst))in A;rewrite A in E;injection E as<-.
exact(Qdd.stores_above _ _ _ _ _ Range W a Low).
Qed.
End Qb1t.
Module Qb1u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QFg Qb0e Qjn Qb0i Qaf Qb0h Qb0v Qcf Qao Qb0f QCE Qb1t Qbu Qbe QaN Qkh Qkg Qb0w Qbg QsL Qbp.
Definition Yelm:=Eval vm_compute in before_mark Ylp Yeb.
Definition Yeln:=Eval vm_compute in YefQ prefix_leaf Ylp Yelm.
Definition environment_store q:=match q with panLang.Store a _=>Yeg4 a||Yell q|_=>false end.
Definition Yelo f:=Yefg f||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "keccak256").
Example checked_environment_message_spine:forallb(YefO prefix_leaf(fun f=>YefK f||Yelo f))(spine_pieces Ylp Yelm)=true/\
forallb(fun q=>negb(YefN q) ||environment_store q)Yeln=true/\
first_mark Ylp Yeb=Some YjI.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Environment.
Context {F:Type}(start e:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Variable h:word 64.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells e h).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
Theorem Yelp a:mapped start ->(exists c,cells c) ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->inv e ->Yo e h ->w2n h<=w2n Yz ->
(forall q,List.In q Yeln ->environment_store q=true ->Yd0 Yelm e P q) ->
(forall q f args,List.In q Yeln ->(f=strlit "memcpy" \/f=strlit "keccak256") ->YN q f args ->YcF Yelm e P q f args) ->P a.
Proof.
intros M Cells At Path Ie H0 Limit Stores Writers.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct checked_environment_message_spine as(Check&Only&_).
assert(Ok:spine_ok Yelm e P Ylp Yelm).
{ apply(YefR Yelm e P(frozen_same bo arr pl rows n bs cells e h)prefix_leaf _ Ylp _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YefK q)eqn:Ro.
+intros u r v A Pu E _;apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(Ydq YefK YefL q Ro u v r(YP _ _(proj1 Mm)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YefK f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YP _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(YefL f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold Yelo in Cal;destruct(Yefg f)eqn:Alloc.
*intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
pose proof(reached_byte_order _ _ _ _ Rloc)as Bu.
assert(Family:List.In f YefX).
{ unfold Yefg in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[YefX map List.In];tauto. }
destruct(Yeff u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
pose proof(YDW bo arr pl rows n bs cells e h u Mu Bu Pu)as Cu.
pose proof Cu as(_&_& (hu&Hu&_&Hi) &_).
destruct(Yeg2 u t f args b ls rt ret hu Alloc Mu Enter Run Hu Hi)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YIa;apply(Yeg0 bo arr pl rows n bs cells e h Ie H0 u t hu Cu Hu);[| |exact Grow|exact Low|exact Keys].
-- exact(YQ _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
-- rewrite Byte;exact Bu.
*apply(Writers q f args In);[|exact Here];cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;exact Cal. }
apply(Yegy Yelm e P Ylp(frozen_frame bo arr pl rows n bs cells e h)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)YjI a _ e Path(reached_root _ _)Ok).
apply YIa;split;[exact Mm|split;[reflexivity|split;[exists h;split;[exact H0|lia]|split]]];intros;reflexivity.
Qed.
End Environment.
End Qb1u.
Module Qb1v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QFg Qb0e Qjn Qb0i Qaf Qb0h Qb0v Qcf Qao Qb0f QCE Qb1t Qbu Qbe QaN Qkh Qkg Qb0w Qbg QsL Qbp.
Import alignment.
Import Qb1u QZ SiteTracker QcA Qc1 QcG Qc4 Qdx Qeu Qax Qbp Qdd QoM Qad Qaw QbI QEA Qxx Qbu QA0 QdN.
Local Abbreviation body:=Yelm.
Example environment_clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_floor_checked:YC0 body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yh.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yz.
Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Yeg4 a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YNo _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(YDu no_mark clean clean_calls _ _ _ _(YP _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _ Cm _ _ Rp)as Cs.
pose proof(Yer Yeg5 clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU Yeg5 clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
cbn[Yeg5]in Mk;congruence.
Qed.
Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Yeg4 a=true ->exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yeg3 f=true ->exists hp,Yo s hp/\w2n h0<=w2n hp<=w2n Yz).
{ intros y sh f args tl s Ls Tf.
destruct(Yph YegD body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u environment_fresh_checked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yeg8 env a Fq)as[(x& -> &In)|(x&w& -> &In&Fc)].
- destruct(Ok _ In)as(p&Lp&Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p&Lp&Lo&Hi).
assert(Off:Yyo x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))by(cbn[Yyo];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(Yae5 x _ _ u p Off Lp)|].
rewrite Yq;[lia|change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.
Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:mapped m ->YkJ bo arr pl rows n bs cells m ->Yeg4 a=true ->Yd0 body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst&A&Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _<-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
End Qb1v.
Module Qb1w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QFg Qb0e Qjn Qb0i Qaf Qb0h Qb0v Qcf Qao Qb0f QCE Qb1t Qbu Qbe QaN Qkh Qkg Qb0w Qbg QsL Qbp.
Import alignment.
Import Qb1u QZ.
Import Qb0h Qb0i Qb0e Qb0f QCE Qzj SiteTracker QcA Qc1 QcG Qc4 Qdx Qeu Qax Qbp Qdd QoM Qad Qaw QbI QEA Qxx Qbu QA0 QdN Qag QagN Qasp QaP QeA QfH Qzk Qcd Qb0t Qpm Qbb Qan QaZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import Q2B Qb1v Qzj Qca.
Local Abbreviation body:=Yelm.
Example sponge_keys_kept:forallb(fun k=>forallb(Qag.entry_ok k Yegh)(functions guestAst) &&keeps_key k Yegh body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Y40 body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yh.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yz.
Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YNo _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y40 p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(YDu no_mark Y40 call_clean_calls _ _ _ _(YP _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Y40 f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _ Cm _ _ Rp)as Cs.
pose proof(Yer call_mark Y40 call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU call_mark Y40 call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma writer_dest_fresh q f args u x:reached body m q u ->YN q f args ->Y7h f args=Some x ->memb x call_names=true ->exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yz.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yeg3 f=true ->exists hp,Yo s hp/\w2n h0<=w2n hp<=w2n Yz).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(Yph YegD body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yegn body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.
End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yz.
Hypothesis Im:YkJ bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:Yb5 m st pad YG.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c&Hc&Rd);exact(Yefz bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YG<=w2n a.
Proof. intros(c&Hc&Rd);exact(Sponge c a Hc Rd). Qed.
 
Lemma reached_sponge q u:reached body m q u ->Yb5 u st pad YG.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yal _ _ Cs body m q u(proj1 Mm)Bs At)as(_&Gs).
destruct(Yal _ _ Cp body m q u(proj1 Mm)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
 
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->Yega d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Lemma frozen_memcpy_site q args:Yegp q=true ->YN q(strlit "memcpy")args ->memcpy_index_ok q args ->YcF body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(Yegi u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yegc map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj1(Yegs q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yego in Sh;destruct(Yega d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:Y7h(strlit "memcpy")(d::rest)=Some x)by(unfold Y7h;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(Yegj u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base&Room&Fit);split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(Yegr Yegg _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells u t Cu).
- exact(YQ _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
Lemma frozen_keccak_site q args:Yegp q=true ->YN q(strlit "keccak256")args ->YcF body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(Yegi u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yegc map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yegs q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y7h(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(reached_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yegk u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YG)with 2701132496 in Ab;lia)ltac:(intros vs o Av N2;rewrite(Yegt u x a1 a2 p vs o Lx Av N2);split;[change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])Run)as Keep.
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_keccak256,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(Yegr Yegg _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells u t Cu).
- exact(YQ _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
End FrozenWriters.
End Qb1w.
Module Qb1x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ Qaf SiteTracker QQ QN Qad QU Qbc Qaa Qao Qeq Qh0 Qb1r Qb1s QZw Qae Qab QmO QHG QaT QaN QtI Qc1 QbB QaL Qaw Qor Qdd Q4K QY6 QaO Qbw Qa4 QCE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qb0v Qb0i Qb0h Qb0e QAm Qcf Qa4 QCE QnD Qfl Qcl QcP Qax Qbg QGR Qbu QcG Qc4 QaS Qwa Q4K QbX Qy8 Qv6 Qbp QbI Qeu QF5 QiB Qb1u Qb1v Qjn QFg Qb1t.
Local Abbreviation body:=Yelm.
Definition cut_builder:=before_mark Ylp YXp.
Definition after_rows:=before_mark Ylp YuZ.
Local Example cut_builder_code:cut_builder=Seq Ybvd(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YuX One(panLang.Const(n2w 0))(Seq YTP after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites Yell after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(Yu0(strlit "al_addrs"))Yell body=Some(DecCall(strlit "al_addrs")One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(YaG Yell Qb0i.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array(a:word 64):mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->lreach cut_builder en Ybvc u ->exists dst,eval u Y7T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad&_)|[Left|(v&Put&Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad&_)|(q&w&Edge&_)];[discriminate Bad|inversion Edge]. }
pose proof(Yeld en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YCp _ D)as(_&Limit);pose proof(YQ _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad&_)|(nkeys&V&Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad&_)|(idx&V&Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- eapply(Yelk _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact A]].
+exists 0;split;[apply YaS|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ Yell Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.
Local Lemma listed_lexical {F}(m u:state 64 F):code m=Yh ->reached body m Ybvc u ->lreach body m Ybvc u.
Proof.
intros Cm R;destruct(YNo _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(YDu no_mark clean clean_calls _ _ _ _(YP _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _ Cm _ _ Rp)as Cs.
pose proof(Yer Yell clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU Yell clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0(a:word 64):mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->w2n a<w2n h0 ->reached body m Ybvc u ->exists dst,eval u Y7T=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u(proj1 M)Site)as Lex.
destruct cut_binding as(args&B).
destruct(YeaM _ _ _ _ m u _ B Lex eq_refl)as(mid&Before&Rest).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(Yph YegD body m mid _(w2n h0)tracked_observer_checked(proj1 M)environment_floor_checked ltac:(exists h0;split;[exact H|lia])At eq_refl)as(hp&Heap&Lo&Hi).
destruct(Yl0 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&Sh&Tail)];[discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val hp(proj1 Mm)eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in*.
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply YaS)ltac:(lia)Tail)as(dst&Val&Range).
exists dst;split;[exact Val|lia].
Qed.
Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->Yd0 body m(frozen bo arr pl rows n bs cells m h0)Ybvc.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qbg.reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof At as Site.
unfold Ybvc in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u Y7T)as[[[dst]| | ]|]eqn:A in Run;destruct(eval u(panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;try solve[injection Run as _<-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _<-;[|exact Live].
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d&E&Range).
change(eval u Y7T=Some(ValWord dst))in A;rewrite A in E;injection E as<-.
exact(Qdd.stores_above _ _ _ _ _ Range W a Low).
Qed.
Example remaining_environment_store:filter(fun q=>environment_store q&&negb(Yeg5 q))Yeln=[Ybvc].
Proof. vm_compute;reflexivity. Qed.
Theorem environment_stores {F}(m:state 64 F)h bo arr pl rows n bs cells:mapped m ->Yo m h ->w2n h<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->forall q,List.In q Yeln ->environment_store q=true ->Yd0 body m(frozen bo arr pl rows n bs cells m h)q.
Proof.
intros M H L I q Member Store;destruct(Yeg5 q)eqn:Fresh.
- destruct q;try discriminate Fresh;exact(Qb1v.frozen_fresh_store m h(proj1 M)H L bo arr pl rows n bs cells _ _ M I Fresh).
- assert(Only:List.In q(filter(fun q=>environment_store q&&negb(Yeg5 q))Yeln)).
{ apply filter_In;split;[exact Member|rewrite Store,Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[<-|[]];exact(ordinary_listed_store m h bo arr pl rows n bs cells M H L I).
Qed.
End Qb1x.
Module Qb1y.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c.
Import Q4P Q6p SiteTracker Qds QtO Qeq Qor QaT QHG Q2B Qb0i Qkh Qb0u QF5 QAm QaO Qbc.
Import QnD Qa4 Qb0v Qb0e QCE QG Qca QiB Qc1 Qae QtI QmO Qb0w Qbu Qb0x Qb1u Qb1v Qb1w Qb1x Qjn QFg.
Local Abbreviation body:=Yelm.
Definition cut_key_tail:=before_mark Ylp Ybwh.
Definition cut_key_fields:=before_mark Ylp YOG.
Example copy_binding:exists args,binding_before_sites(Yu0(strlit "al_keys"))Yeh5 body=Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Ybwb YX1)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites Yeh5 cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yz ->lreach cut_key_tail en(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwZ keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(k&V&Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(mid&SetI&After)]];[destruct high;discriminate Bad| |].
{ pose proof(Yeh6 _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(YcY _ _ _ _ SetI)as(iv&_& ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad&_)|[Loop|(z&_&Tail)]];[destruct high;discriminate Bad| |].
- eapply(Yeh8 en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact A]]|split]].
+exists 0;split;[apply Yat;[discriminate|apply YaS]|unfold YbwZ;change heapEnd with 33806089704;change(w2n Yz)with 2952790016 in Fit;lia].
+reflexivity.
- pose proof(Yeh6 _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->reached body m(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwZ keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args&B).
destruct(YeaM _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid&Before&Rest).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(Yph YegD body m mid _(w2n h0)tracked_observer_checked(proj1 M)environment_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys&Ptr&_&Fit).
destruct(Yl0 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YQ _ _ _ _ Run Mm)|apply YaS|exact Fit|exact Tail].
Qed.
Example ordinary_copy_sites:filter Yeh9 Yeln=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->List.In q Yeln ->YN q(strlit "memcpy")args ->Qb1w.memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Yeh9 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeh9 Yeln))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high& ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys&k&Keys&K&Room).
exact(YehA u keys k high vs dv nv Keys K Room V A N).
Qed.
Import Qzj QHT QiB Qb0e Qb0h Qkg Qbg.
Example environment_shapes:forallb Yegp Yeln=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yelq {F}(start e a:state 64 F)h bo arr pl rows n bs cells st pad:mapped start ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->Yo e h ->w2n h<=w2n Yz ->(exists c,cells c) ->YkJ bo arr pl rows n bs cells e ->
(forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n YG<=w2n x) ->Yb5 e st pad YG ->frozen bo arr pl rows n bs cells e h a.
Proof.
intros M At Path H L Cells Ie Sp Lay;pose proof(path_mapped _ _ _ _ M At)as Me.
apply(Yelp start e bo arr pl rows n bs cells h a M Cells At Path Ie H L).
- exact(environment_stores e h bo arr pl rows n bs cells Me H L Ie).
- intros q f args Member[->| ->]Here;pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q)in Good;try exact Member.
+exact(Qb1w.frozen_memcpy_site e h bo arr pl rows n bs cells Me H L Ie q args Good Here(ordinary_copy_indices e h q args Me H L Member Here)).
+exact(Qb1w.frozen_keccak_site e h bo arr pl rows n bs cells Me H L Ie Sp st pad Lay q args Good Here).
Qed.
End Qb1y.
Module Qb1z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 Qb1m Qib QmQ Qd4.
Definition Yelr {F}(s:state 64 F)bs low:=forall row tab,List.In row(block_rows++[YaF]) ->Yj s bs(record_offset row)=Word tab ->low<=w2n tab.
Lemma Yels {F}(s:state 64 F)bs rows items low:List.Forall2(YaR s bs)rows items ->
(forall row tab,List.In row rows ->Yj s bs(record_offset row)=Word tab ->low<=w2n tab) ->forall item,List.In item items ->low<=w2n(Yx item).
Proof.
intros P;induction P as[|row item more rest(Slot&_)Rel IH];intros Bound q In;[contradiction|].
destruct In as[<-|Next];[apply(Bound row _(or_introl eq_refl)(proj2 Slot))|].
apply IH;[intros r t Member;apply(Bound r t(or_intror Member))|exact Next].
Qed.
Theorem Yelt {F}(s:state 64 F)hp bs pl rows n bo arr cell low:Yo s hp ->YbR s bo arr pl rows n bs cell ->low<=w2n pl ->w2n bs<=w2n bo ->Yelr s bs low ->forall dst,catalog_read_word s hp bs pl rows n bo arr cell dst ->low<=w2n dst.
Proof.
intros Hp C Pl Bs Headers dst Read.
pose proof C as((_&_&PEnd&_) & (idx&h&key&log0&hdr&tab0&_&_&_&_&_&_&_&Gap&Out&_) &Idx&_).
pose proof Idx as(hh&log&buf&items&r&Old&_&_&_&_&_&Rows&Group&_&_&Key&_&Order&Ready&_).
unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
destruct Out as(_&BoEnd&_).
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite Yq by lia;lia.
- destruct Off as[->| ->];rewrite Yq by lia;lia.
- unfold YB in Inside;lia.
- pose proof(YtY s hp q R b len Seg)as Bound;unfold YB in Inside.
assert(L:low<=w2n(Yx q));[|lia].
destruct Owner as[(j&k&its&Gr&Rw&In)|[Name|(tab&arrays&Slot& ->)]].
+exact(Yels s bs _ _ low Rw Headers q In).
+rewrite Key in Name;injection Name as E;rewrite<-E;lia.
+apply(Headers YaF tab);[apply in_or_app;right;now left|exact Slot].
- pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Directory)))))Address b len Piece);unfold YB in Inside;lia.
Qed.
Import QcK QfA Qff Qlg QG Qdw Qai QaM Qab Qaa Qaj Qbj Qaf QpT.
Lemma Yelu {F}(s t:state 64 F)bs low:
(forall off,off+8<=80 ->Yj t bs off=Yj s bs off) ->Yelr s bs low ->Yelr t bs low.
Proof.
intros Keep Floor r tab In Slot;apply(Floor r tab In);rewrite<-Keep;[exact Slot|].
apply in_app_or in In as[Old|[<-|[]]];[exact(YiG _ _ block_rows_checked _ Old)|reflexivity].
Qed.
End Qb1z.
Module Qb20.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qag Qaf Qaa Qah Qbr QaM Q4k QnD QFx Qan Qcd Qkc QFg.
Example ordinary_init_exclusion:forallb(YaG YeE before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b(s dest:state 64 F)p:code s=Yh ->YeE(Seq a b)=false ->excludes_site YeE before_digit_output_calls a=true ->YeE p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import QdD Qjg Qae.
Import Qaa.
Theorem Yelv {F}(s u:state 64 F)(target:prog 64)(last:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yeb u ->reached Yeb u target last ->Yb5 last Yc9 Yc8 YG.
Proof.
intros M Base Path More;set(p:=Yeb)in*.
assert(Mark:YeE p=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(before_ordinary_workspaces Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Y7u entry a b c M Base Mem Sha Sponge target last(Yn _ _ _ _ _ _ T3 More))as Layout.
exact Layout.
Qed.
Theorem Yelw {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yeb u ->Yb5 u Yc9 Yc8 YG.
Proof. intros M B R;exact(Yelv s u Yeb u M B R(reached_root _ _)). Qed.
Import Qb1y Qjn Qb1u QN3 Qa4 QaN Qb1z QiB Qzj Qca Qb0h.
Import QZ Qaq QY Qbg Qkg.
Theorem Yelx {F}(start e a:state 64 F)bo arr pl rows n bs cells:let inv:=YkJ bo arr pl rows n bs cells(F:=F)in
mapped start ->base_addr start=n2w sourceBase ->(exists c,cells c) ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->w2n YG<=w2n pl ->w2n bs<=w2n bo ->Yelr e bs(w2n YG) ->inv e ->exists mv,Yo a mv/\w2n mv<=w2n Yz/\inv a/\
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) /\
Yb5 a Yc9 Yc8 YG/\
(forall h,Yo e h ->w2n h<=w2n mv).
Proof.
intros inv M B Cells At Path Pl Bs Fl Ie.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(path_mapped _ _ _ _ Me R)as Ma;pose proof(reached_byte_order _ _ _ _ R)as Ba.
destruct(YbxA start e Yeb M B eq_refl At)as(h&H&_&L&_).
assert(Flo:forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n YG<=w2n x).
{ intros c x C Read;exact(Yelt e h bs pl rows n bo arr c _ H(proj2 Ie c C)Pl Bs Fl x Read). }
pose proof(Yelq start e a h bo arr pl rows n bs cells _ _ M At Path H L Cells Ie Flo(Yelw start e M B At))as Fa.
pose proof(Yefy bo arr pl rows n bs cells e h Cells Me Ie H a Ma Ba Fa)as Ia.
destruct(YDW bo arr pl rows n bs cells e h a Ma Ba Fa)as(_&_& (mv&Top&Grows&Lim) &Reads&_).
exists mv;split;[exact Top|split;[exact Lim|split;[exact Ia|split;[|split;[exact(Yelv start e YjI a M B At R)|]]]]].
2:{ intros hh HH;unfold Yo in HH,H;rewrite H in HH;injection HH as<-;exact Grows. }
assert(FaH:Yelr a bs(w2n YG)).
{ apply(Yelu e a bs _);[|exact Fl].
destruct Cells as(c&C);pose proof(proj2 Ie c C)as(_&_&(hh&log&buf&items&r&Old&_&_&_&_&_&_&_&_&Bounds&_) &_).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
intros off Fit;unfold Yj;apply(Reads c _ C);apply read_block;unfold YB;rewrite Yq by(pose proof(w2n_lt hh);lia);lia. }
intros c x C Read;exact(Yelt a mv bs pl rows n bo arr c _ Top(proj2 Ia c C)Pl Bs FaH x Read).
Qed.
End Qb20.
Module Qb21.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbP Qcs Qag Qan QdA QfX QQ Qab Qac Qao QJ Qbm QN Qqq QG Qae Qbo QAc Qad.
Open Scope N_scope.
Local Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family Ygj)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n hp ->evaluate(Ygj,s)=(None,t) ->exists top,table_heap_frame s t hp top/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:Ygg s).
{ exists hp;split;[exact Ptr|unfold YtC;change(w2n hp<=scratchStart)in Limit;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)B(Yvw start M B)
(Ygj,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&P&_&_&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")_ Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look.
destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms
ltac:(exists hp;split;[exact Ptr|lia])Body)as(other&Q&Size&Upper).
assert(Q':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Q).
unfold Yo in Q',P;rewrite Q' in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yar _ _ C(Ygj,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(YcaX s t hp Ms Ptr Limit Run);lia.
Qed.
End Qb21.
Module Qb22.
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
Import alignment.
Import Qac Qf4 Qip QbH Qbm Qb21 Qbo.
Theorem Yely {F}(s t:state 64 F)ret:mapped s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,Yo z hp ->aligned 3 hp ->w2n hp<=w2n Yz ->exists stop,table_heap_frame z t hp stop.
Proof.
intros Map Run;rewrite Yv1 in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Align Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqs _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpQ _(YsP(w2n hp))_(YbVk(w2n hp))Ygj eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
destruct(Yc5 b u(Some(strlit "a"))(strlit "acct_empty")_ Call)as(pc&ls' &rt&rv&z' & (vs&Args&Look&Nz) &Body&Frame&Local).
rewrite(proj1 M)in Look.
assert(Empty:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Empty in Look;destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate Look].
assert(Ali:@Y7c YER F(Yi guestFn_acct_empty)).
{ set(fns:=Yqn YMp(strlit "acct_new")).
refine(YpQ _ Y82 fns _(Yi guestFn_acct_empty)ltac:(vm_compute;reflexivity)).
exact(@YCP YER Y82 F YMp(strlit "acct_new")YbkA). }
destruct(Ali(set_locals ls'(dec_clock b))z' _ M(ex_intro _ hp(conj Hp Align))Body Logic.I)as(h&P&Al).
assert(P':Yo u h)by(change(Yo(Yl u)h);rewrite Frame;exact P).
unfold Yo in H,P';rewrite H in P';injection P' as<-.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exists stop;constructor;try assumption;try reflexivity.
+pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys.
specialize(Keys(strlit "bs") (or_introl eq_refl));apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yar _ _ C(Ygj,b)(proj1 M)Key _ _ Call).
+exact(Yar _ _(proj1 message_transaction_pointer) (Ygj,b)(proj1 M)eq_refl _ _ Call).
+intros a Below;apply(YcaX b u hp M Hp Hi Call);lia.
- exists hp;constructor;try assumption;try reflexivity;lia.
Qed.
End Qb22.
Module Qb23.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QaaU QaaR QaP QCL Q42 Qk0 Qab Qzz Qa0 QoM QcX Qaab Qb0j Qb0l Qb0k QDQ QaZ Q4g QeA QfH Q7m QTA Qb0m QaD5 Qb0n Qm7 Qa7k Qah Qmb Qb0o Qb0p Qcd Qb0q QXr QXq Qb0r QPU Qb0s QpB Qb0t.
Definition Yelz(aa top:word 64) (old:YyE):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n aa<=w2n a/\w2n a+8<=w2n top;holds:=fun m=>forall a,w2n aa<=w2n a ->w2n a+8<=w2n top ->m a=old a|}.
intros m m' Same H a Lower Upper;rewrite(Same a(conj Lower Upper));exact(H a Lower Upper).
Defined.
Import QaC QRn.
End Qb23.
Module Qb24.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QaaU QaaR QaP QCL Q42 Qk0 Qab Qzz Qa0 QoM QcX Qaab Qb0j Qb0l Qb0k QDQ QaZ Q4g QeA QfH Q7m Qb0m QaD5 Qb0n Qm7 Qa7k Qah Qmb Qb0o Qb0p Qcd Qb0q QXr QXq Qb0r QPU Qb0s QpB Qb0t Qb23 QaC QTA Qan.
Definition Yem0 {F}(start:state 64 F):=forall s aa ak hp,reached QG.entry_call start create_branch s ->Ya s(strlit "aa")aa ->Ya s(strlit "ak")ak ->Yo s hp ->Yd3X s aa ak hp ->forall vs pc ls rt result z,extra.OPT_MMAP(eval s)[loc "sender"]=Some vs ->lookup_code(code s)(strlit "get_account")vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->forall a,w2n aa<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory s a.
End Qb24.
Module Qb25.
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
Import QxK QAc Qc5 QbJ QaB Qdk QaS Qbe Qah Qay.
Definition Yem1(off:N):exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition Yem2:=panLang.Call(Some(None,None))(strlit "htab_set")[Yem1 8;loc "addr";Const(n2w 1)]:prog 64.
Definition Yem3:=[Yem1 16;loc "addr"].
Example sender_lookup_reads:arithmetic_reader 8(strlit "htab_get")=true.
Proof. vm_compute;reflexivity. Qed.
End Qb25.
Module Qb26.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QaaU QaaR QaP QCL Q42 Qk0 Qab Qzz Qa0 QoM QcX Qaab Qb0j Qb0l Qb0k QDQ QaZ Q4g QeA QfH Q7m Qb0m QaD5 Qb0n Qm7 Qa7k Qah Qmb Qb0o Qb0p Qcd Qb0q QXr QXq Qb0r QPU Qb0s QpB Qb0t Qb23 QaC QTA Qan.
Import Qb24 Qb25 Qqq QaH Qeo QaMY QaMb Qasp.
Lemma Yem4 {F}(s:state 64 F)ts off tab:FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->Yan s ts off tab ->eval s(Yem1 off)=Some(ValWord tab).
Proof.
intros Ptr[Dom W];unfold Yj in W;change(eval s(panLang.Load One(Yfs(strlit "ts")off))=Some(ValWord tab)).
cbn[eval];rewrite(YdC s _ ts off Ptr);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Yes|No];[rewrite W;reflexivity|contradiction].
Qed.
End Qb26.
Module Qb27.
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
Import QxK QAc Qc5 QbJ QaB Qdk QaS QaBR QaBK QJk QgQ QaBP Qou QaG Qa5 QaO QJ Qac QaMX QaCL Q8R QgZ QaH QuW Qos QaY QZv QaBN QaMY Qs6 Qdi QaP QjY Qeo QY.
Import alignment byte.
Import Qasp Qjl Qlu QaB8.
Definition Yem5(tab keys stride nodes key:word 64)(live:word 64->Prop)(a:word 64):Prop:=
(exists i,In i[0;8;32;40;56] /\a=(tab+n2w i)%w) \/
(exists j off,live j/\In off[8;16;24] /\a=YbQ nodes j(n2w off)) \/
(exists i,i<20/\a=byte_align(key+n2w i)%w) \/
(exists j i,live j/\i<20/\a=byte_align(YcMd keys stride j+n2w i)%w).
Definition Yem6 {F}(s:state 64 F)tab keys stride nodes root key live tag(accept:word 64->word 64->Prop):=Yan s tab 0(n2w 20) /\Yan s tab 8 stride/\Yan s tab 32 keys/\
Yan s tab 40 nodes/\Yan s tab 56 root/\Yq8 s nodes(n2w 160)live tag/\live root/\
forall leaf,live leaf ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->leaf<>n2w 0/\~Y7j s(YcMd keys stride leaf)key 20/\accept nodes leaf.
Lemma Yem7 {F}(s:state 64 F)tab keys stride nodes root key live tag accept:Yem6 s tab keys stride nodes root key live tag accept ->YcMe s tab key accept.
Proof. intros V;exists keys,stride,nodes,root,live,tag;exact V. Qed.
Lemma Yem8 {F}(s t:state 64 F)tab keys stride nodes root key live tag accept:memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yem5 tab keys stride nodes key live a ->memory t a=memory s a) ->Yem6 s tab keys stride nodes root key live tag accept ->Yem6 t tab keys stride nodes root key live tag accept.
Proof.
intros Dom Endian Keep(Size&Stride&Keys&Ns&Root&Order&Top&Member).
assert(Header:forall i v,In i[0;8;32;40;56] ->Yan s tab i v ->Yan t tab i v).
{ intros i v Listed[D W];split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|left;exists i;auto]]. }
assert(Nodes:forall j off,live j ->In off[8;16;24] ->memory t(YbQ nodes j(n2w off))=memory s(YbQ nodes j(n2w off))).
{ intros j off J O;apply Keep;right;left;exists j,off;auto. }
assert(Field:forall j off val,live j ->In off[8;16;24] ->YkP s nodes j off val ->YkP t nodes j off val).
{ intros j off val Live L[W D];split;[unfold Yft;rewrite Nodes by assumption;exact W|rewrite Dom;exact D]. }
assert(Tree:Yq8 t nodes(n2w 160)live tag).
{ intros j Live;destruct(Order j Live)as(V&B&Kids);split;[apply Field;[exact Live|cbn;tauto|exact V]|split;[exact B|]].
intros Diff;destruct(Kids Diff)as(l&h&L&H&Rest);exists l,h;split;[apply Field;[exact Live|cbn;tauto|exact L]|split;[apply Field;[exact Live|cbn;tauto|exact H]|exact Rest]]. }
assert(Query:forall i,i<20 ->Yhv t(key+n2w i)%w=Yhv s(key+n2w i)%w).
{ intros i Small;unfold Yhv,mem_load_byte;rewrite Dom,Endian,Keep;[reflexivity|right;right;left;exists i;auto]. }
assert(Walk:forall j leaf,lookup_path(Yt0 t nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf ->live j ->lookup_path(Yt0 s nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf).
{ intros j leaf Path;induction Path as[j Stop|j c leaf Go Step Path IH];intros J;[constructor;exact Stop|].
destruct(Order j J)as(_&Bound&Kids).
assert(Branch:tag j<>n2w 160)by(intro Eq;apply Go;right;exact Eq).
destruct(Kids Branch)as(l&h& [L _] & [H _] &Ll&Lh&_).
assert(Bits:w2n(tag j)/8<20).
{ change(w2n(tag j)<=160)in Bound;assert(w2n(tag j)<>160)by(intro Eq;apply Branch;rewrite<-(n2w_w2n(tag j)),Eq;reflexivity);lia. }
unfold Yt0,YcU in Step;rewrite Query in Step by exact Bits.
destruct(Yhv s(key+n2w(w2n(tag j)/8))%w)as[x|]eqn:X in Step;[|discriminate].
cbn[option_map]in Step;destruct(Y9u(w2n x) (w2n(tag j)mod 8))eqn:Bit in Step;unfold Ykl in Step;rewrite Nodes in Step by(exact J||cbn;tauto);unfold Yft in L,H;rewrite ?L,?H in Step;injection Step as<-.
all:eapply path_edge;[exact Go|unfold Yt0,YcU;rewrite X;cbn[option_map];rewrite Bit;unfold Ykl;rewrite L||rewrite H;reflexivity|apply IH;assumption]. }
unfold Yem6;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split;[exact Tree|split;[exact Top|]]]]]]].
intros j J Path;destruct(Member j J(Walk root j Path Top))as(NZ&Equal&Perm);split;[exact NZ|split;[|exact Perm]].
intros(i&x&y&Bound&X&Y&Diff);apply Equal;exists i,x,y;rewrite Query in Y by exact Bound.
unfold Yhv,mem_load_byte in X;rewrite Dom,Endian,Keep in X by(right;right;right;exists j,i;auto);auto.
Qed.
End Qb27.
Module Qb28.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QaaU QaaR QaP QCL Q42 Qk0 Qab Qzz Qa0 QoM QcX Qaab Qb0j Qb0l Qb0k QDQ QaZ Q4g QeA QfH Q7m Qb0m QaD5 Qb0n Qm7 Qa7k Qah Qmb Qb0o Qb0p Qcd Qb0q QXr QXq Qb0r QPU Qb0s QpB Qb0t Qb23 QaC QTA Qan.
Import Qb24 Qb25 QaH Qeo QaMY QaMb Qasp Qb26 Qqq Qb27 QaMa.
Definition Yem9 {F}(s:state 64 F) (key:word 64)(protect:word 64->Prop):=exists ts readtab overlay rk rs rn rr rl rt ok os on_ oroot ol ot,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yan s ts 8 readtab/\Yan s ts 16 overlay/\
Yem6 s readtab rk rs rn rr key rl rt(fun n i=>let lane:=YbQ n i(n2w 8)in memory s lane=Word(n2w 1) \/ ~protect lane/\lane<>(ts+n2w 16)%w/\~Yem5 overlay ok os on_ key ol lane) /\
Yem6 s overlay ok os on_ oroot key ol ot(fun _ _=>True).
Lemma YemA {F}(s en u:state 64 F)key(protect:word 64->Prop):mapped s ->mapped en ->Ya en(strlit "addr")key ->memory en=memory s ->globals en=globals s ->be en=be s ->Yem9 s key protect ->evaluate(Yem2,en)=(None,u) ->globals u=globals en/\(forall a,protect a ->memory u a=memory en a) /\
(forall args ls result z,extra.OPT_MMAP(eval u)Yem3=Some args ->lookup_code Yh(strlit "htab_get")args=Some(Yi guestFn_htab_get,(ls,Comb[One;One])) ->evaluate(Yi guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return result),z) ->exists value,result=panSem.RStruct[ValWord(n2w 1);value]).
Proof.
intros M Me Key Mem Globals Endian Pair Write.
destruct Pair as(ts&readtab&overlay&rk&rs&rn&rr&rl&rt_&ok&os&on_&oroot&ol&ot&Ts& [D8 W8] & [D16 W16] &Read&Overlay).
assert(Dom:memaddrs en=memaddrs s).
{ rewrite(proj2 Me);symmetry;exact(proj2 M). }
assert(Gts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord ts))by(rewrite Globals;exact Ts).
assert(R8:eval en(Yem1 8)=Some(ValWord readtab)).
{ apply(Yem4 en ts 8 readtab Gts);split;[rewrite Dom;exact D8|unfold Yj;rewrite Mem;exact W8]. }
destruct(evaluate_invariants _ _ _ _ Write)as(DomU&_&EndU&_).
destruct(YbE _ _ _ _ _ Write Logic.I)as(args&pc&ls&rt&val&z&A&L&SetRun&_& ->).
change(extra.OPT_MMAP(eval en)[Yem1 8;loc "addr";Const(n2w 1)]=Some args)in A;cbn[extra.OPT_MMAP]in A.
change(eval en(loc "addr")=Some(ValWord key))in Key;rewrite R8,Key in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetRun with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Read with Yem6 _ _ _ _ _ _ _ _ _ ?accept=>assert(View:Yem6 entry readtab rk rs rn rr key rl rt_ accept)by(apply(Yem8 s entry _ _ _ _ _ _ _ _ _ Dom Endian);[intros a _;exact(f_equal(fun m=>m a)Mem)|exact Read])end.
pose proof(Yem7 _ _ _ _ _ _ _ _ _ _ View)as Index.
destruct(YcMj entry z readtab key(Word(n2w 1))val _ Me eq_refl eq_refl eq_refl Index SetRun)as(G&nodes&leaf&Lane&New&Keep).
assert(Stable:forall a,protect a \/a=(ts+n2w 16)%w \/Yem5 overlay ok os on_ key ol a ->memory z a=memory s a).
{ intros a Watched;destruct(classical_dec(a=YbQ nodes leaf(n2w 8)))as[->|Apart].
- destruct Lane as[Old|(Low&Miss&Sep)];[exact(eq_trans New(eq_sym Old))|].
destruct Watched as[Pr|[E|Cell]];contradiction.
- rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem). }
split;[exact G|split].
- intros a Pr;rewrite Mem;apply Stable;left;exact Pr.
- intros qs qls result done_ QA QL Query.
set(after:=set_locals(locals en)z)in*.
assert(Over:Yem6 after overlay ok os on_ oroot key ol ot(fun _ _=>True)).
{ apply(Yem8 s after _ _ _ _ _ _ _ _ _(eq_trans DomU Dom)(eq_trans EndU Endian));[|exact Overlay].
intros a Cell;apply Stable;right;right;exact Cell. }
assert(R16:eval after(Yem1 16)=Some(ValWord overlay)).
{ apply(Yem4 after ts);[change(globals after)with(globals z);rewrite G;exact Gts|].
split;[rewrite DomU,Dom;exact D16|change(memory z(ts+n2w 16)%w=Word overlay);rewrite Stable by(right;left;reflexivity);exact W16]. }
change(extra.OPT_MMAP(eval after)[Yem1 16;loc "addr"]=Some qs)in QA;cbn[extra.OPT_MMAP]in QA.
change(eval after(loc "addr")=Some(ValWord key))in Key;rewrite R16,Key in QA;injection QA as<-.
assert(Fg:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in QL;rewrite Fg in QL;destruct(_&&_)%bool in QL;[injection QL as<-|discriminate QL].
lazymatch type of Query with evaluate(_,?st)=_=>apply(YcMg st done_ overlay key result(YQ _ entry _ _ SetRun Me)eq_refl eq_refl(Yem7 after _ _ _ _ _ _ _ _ _ Over)Query)end.
Qed.
Import Qb25 Qbe.
Theorem YemB {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->exists u vs ls rv z,evaluate(Yem2,s)=(None,u) /\extra.OPT_MMAP(eval u)Yem3=Some vs/\
lookup_code Yh(strlit "htab_get")vs=Some(Yi guestFn_htab_get,(ls,Comb[One;One])) /\
evaluate(Yi guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
(forall value,rv=panSem.RStruct[ValWord(n2w 1);value] ->ret=value/\Yy t=Yy u).
Proof.
intros C Run;destruct(YaD Yem2 _ _ _ _ eq_refl Run)as(u&Write&Read).
destruct(Ybb _ _ _ _ _ _ _ _ Read)as(vs&pc&ls&rt&rv&z&last&A&L&Get&Tail& ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Write)C)as Cu;rewrite Cu in L.
assert(Fn:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists u,vs,ls,rv,z;split;[exact Write|split;[exact A|split;[exact L|split;[exact Get|]]]].
intros value ->.
pose proof(YbV 8(strlit "htab_get")sender_lookup_reads vs _ ls _ L(set_locals ls(dec_clock u))z _ Cu Get)as Data.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;destruct(_<=?_)in Tail;[injection Tail as -> <-|discriminate Tail];split;[reflexivity|exact Data].
Qed.
End Qb28.
Module Qb29.
Import finite_map alist.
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
Import alignment.
Import Qac Qf4 Qip QbH Qbm Qb21 Qbo QD1 Qb22 Qb28 Qca Qb25 Qb27 Qbg Qb0h Qjn QnD.
Definition YemC:=strlit "keccak_st"::strlit "keccak_pad"::YhC.
Example empty_keeps_creation_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family Ygj)YemC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YemD {F}(s t:state 64 F)ret args ls result z:mapped s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)[loc "addr"]=Some args ->lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) ->evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->forall k,List.In k YemC ->FLOOKUP(globals t)k=FLOOKUP(globals z)k.
Proof.
intros M Run A L Get k Member;rewrite Yv1 in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls' &rt&val&mid&last&Args&Look&Call&Tail& ->).
assert(vs=args)by congruence;subst vs;rewrite(proj1 M),L in Look;inversion Look;subst pc ls' rt.
change(evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Call;rewrite Get in Call;inversion Call;subst val mid.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqs _ _ _ _ Test)as[(flag&_&_&Ec)| ->];[|reflexivity].
pose proof empty_keeps_creation_globals as Keys;apply List.forallb_forall with(x:=k)in Keys;[|exact Member];apply Bool.andb_true_iff in Keys as(C&Good).
exact(Yar _ _ C(Ygj,b)(proj1(YQ _ _ _ _ Get M))Good _ _ Ec).
Qed.
Theorem YemE {F}(s t:state 64 F)ret key hp protect:mapped s ->Ya s(strlit "addr")key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yem9 s key protect ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz) /\
(forall a,protect a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall k,List.In k YemC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Key Hp Al Fit Pair Run.
destruct(Yely s t ret M Run)as(args&ls&r&z&A&L&Get&Post).
pose proof(YemD s t ret args ls r z M Run A L Get)as G.
cbn[extra.OPT_MMAP]in A;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in A;injection A as<-.
assert(Fo:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fo in L;destruct(_&&_)%bool in L;[injection L as<-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Addr:Ya en(strlit "addr")key)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YemB en z r(proj1 M)Get)as(u&qs&qls&rv&zq&Mark&QA&QL&Query&Hit).
destruct(YemA s en u key protect M M Addr eq_refl eq_refl eq_refl Pair Mark)as(Gu&Older&Found).
destruct(Found qs qls rv zq QA QL Query)as(value& ->).
destruct(Hit value eq_refl)as(_&Ez).
assert(Gz:globals z=globals s)by(exact(eq_trans(f_equal snd Ez)Gu)).
destruct(Post hp ltac:(unfold Yo;rewrite Gz;exact Hp)Al Fit)as(stop& [_ Top Al' Span _ _ _ _ End]).
split;[exists stop;auto|split].
- intros a Pr Lo;rewrite End by exact Lo;rewrite(f_equal fst Ez:memory z=memory u);exact(Older a Pr).
- intros k In;rewrite(G k In),Gz;reflexivity.
Qed.
Import Qzj Q2B QiB QJ.
Definition creation_watched {F}(m:state 64 F)h0 bs pl rows n bo arr(cells:word 64->Prop)(a:word 64):=w2n h0<=w2n a \/exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a.
Theorem YemF {F}(m u:state 64 F)h0 bo arr pl rows n bs cells minimum key:Yo m h0 ->YkJ bo arr pl rows n bs cells m ->Ya u(strlit "sender")key ->Yem9 u key(creation_watched m h0 bs pl rows n bo arr cells) ->YelF m h0 bo arr pl rows n bs cells u minimum.
Proof.
intros H0 Im Name Pair t b ls rt val(vs&Args&Look&Tick)Run Cut Mu Bu Pu hu Hu Au Lu.
cbn[extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key))in Name;rewrite Name in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Addr:Ya en(strlit "addr")key)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YemE en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top&Top&Al&Span) &W&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
pose proof(YDW bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Core.
assert(Low:w2n h0<=w2n hu).
{ destruct Core as(_&_& (h&Old&Range) &_);unfold Yo in Hu,Old;rewrite Hu in Old;injection Old as<-;lia. }
split.
- apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells u t Core).
+exact(YQ _ _ _ _ Run Mu).
+exact(eq_trans Bt Bu).
+exists top;split;[exact Top|lia].
+intros a Rd;destruct Rd as(c&C&R);apply(W a(or_intror(ex_intro _ c(conj C R)))).
pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 c a C R);lia.
+intros k K;exact(G k(or_intror(or_intror K))).
- split;[intros a Lo;apply(W a(or_introl Lo))|split;[exists top;auto|]].
exact(conj D(conj Bt(conj(G _(or_introl eq_refl))(G _(or_intror(or_introl eq_refl)))))).
Qed.
Lemma YemG {F}(u:state 64 F)key minimum x:mapped u ->Ya u(strlit "sender")key ->Yem9 u key(fun a=>a=x) ->YelG u minimum x.
Proof.
intros Mu Name Pair t b ls rt val(vs&Args&Look&Tick)Run Cut hu Hu Au Lu Below.
cbn[extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key))in Name;rewrite Name in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Addr:Ya en(strlit "addr")key)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YemE en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top&Top&Al&Span) &W&G).
exact(W x eq_refl Below).
Qed.
End Qb29.
Module Qb2A.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QY6 Q4K.
Lemma YemH {F}(s t:state 64 F):Ya s YuX(n2w 0) ->Ya s(strlit "nal")(n2w 0) ->evaluate(YTP,s)=(None,t) ->t=s.
Proof.
intros I Nal;change(evaluate(While Ybvx YIx,s)=(None,t) ->t=s).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybvy s 0 0 eq_refl eq_refl ltac:(lia)ltac:(vm_compute;reflexivity)I Nal);intros[= <-];reflexivity.
Qed.
Theorem YemI {F}(s t:state 64 F)array tab be key:Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w 0) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n array+8<=w2n tab ->follows_route YbwB YXp s YuZ t ->YNt t tab array 1.
Proof.
intros A Nl Be Cell Low Room Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst;match goal with E:evaluate(Ybvd,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(Ybvg s u tab array be key A Be Cell Room Low Put)as First.
destruct(Ybl _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst;lazymatch goal with E:evaluate(YTP,?st)=(None,?last)|-_=>assert(N:Ya st(strlit "nal")(n2w 0))by(apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]);rewrite(YemH st last(YaS _ _ _)N E);exact First end.
Qed.
Theorem YemJ {F}(s t:state 64 F)array be key:code s=Yh ->Yo s array ->w2n array<=w2n Yz ->Ya s(strlit "nal")(n2w 0) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->follows_route(binding_tail::YbwB)Yno s YuZ t ->YNt t(Yab array(n2w 8))array 1.
Proof.
intros C Hp Fit Nl Be Cell Low(q&u& [= <-] &Edge&Path).
destruct(Ybwm s u array 0 C Hp Fit Nl eq_refl Edge)as(A&Room&Lim&Mem&Gl&Lu).
apply(YemI u t array _ be key A);[unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Nl|rewrite Gl,FLOOKUP_UPDATE;exact Be|rewrite Mem;exact Cell|change(w2n array+8<=w2n(Yab array(n2w 8)))in Room;lia|exact Room|exact Path].
Qed.
End Qb2A.
Module Qb2B.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QY6 Q4K Qb2A.
Lemma YemK {F}(s t:state 64 F):Ya s(strlit "nal")(n2w 0) ->follows_route YbwB YXp s YuZ t ->Ya t(strlit "nkeys")(n2w 0).
Proof.
intros Nl Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst;match goal with E:evaluate(Ybvd,s)=(None,u) |- _=>pose proof E as Put end.
destruct(Ybl _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst;lazymatch goal with E:evaluate(YTP,?st)=(None,?last)|-_=>assert(N:Ya st(strlit "nal")(n2w 0))by(apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]);rewrite(YemH st last(YaS _ _ _)N E);apply Yat;[discriminate|apply YaS]end.
Qed.
Lemma YemL {F}(s t:state 64 F)array:code s=Yh ->Yo s array ->w2n array<=w2n Yz ->Ya s(strlit "nal")(n2w 0) ->follows_route(binding_tail::YbwB)Yno s YuZ t ->Ya t(strlit "nkeys")(n2w 0).
Proof.
intros C Hp Fit Nl(q&u& [= <-] &Edge&Path).
destruct(Ybwm s u array 0 C Hp Fit Nl eq_refl Edge)as(_&_&_&_&_&Lu).
apply(YemK u t);[unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Nl|exact Path].
Qed.
End Qb2B.
Module Qb2C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Q1c QY6 QmS Q1S Q7X QTA.
Local Opaque evaluate Yh.
Lemma YemM {F}(s t:state 64 F)tx records array tab n j total width tail:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YuX(n2w j) ->Ya s(strlit "nkeys")(n2w total) ->YR7 s tx records array tab n ->YNt s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->stored_widths(memory s)records j(width::tail) ->
(forall i,j<=i<j+1+list.LENGTH tail ->w2n(Yle records(n2w i))+8<=w2n array) ->evaluate(YIx,s)=(None,t) ->Ya t(strlit "nkeys")(n2w(total+width)) /\stored_widths(memory t)records(j+1)tail.
Proof.
intros T A I Count Rows Old J Room[(wordwidth&WordCell& <-)Widths]Region Run.
rewrite address_row_code in Run;destruct(YdV _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
destruct Rows as(C&Low&All);pose proof(Ybvv s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya3 _ _ _ _ Tail)as(z&Bump&Next).
destruct(YcY _ _ _ _ Bump)as(w&Sum& ->);destruct(YcY _ _ _ _ Next)as(w2&_& ->).
pose proof(All j J)as(_&key&Cell&KeyLow).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en YuX(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(Ygr records(n2w j)24))by apply YaS.
assert(Dst:eval en Y7T=Some(ValWord(Ygr array(n2w(j+1))8))).
{ cbn[Y7T eval extra.OPT_MMAP];rewrite Ae,(Ybe en _ _ _ Ie),word_add_n2w.
unfold Ygr;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybe en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(_&Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite Ybve in L by(pose proof(w2n_lt tab);lia);lia. }
assert(WidthCell:memory u(Ygr records(n2w j)24+n2w 16)%w=panSem.Word wordwidth).
{ unfold Ygr;rewrite<-WORD_ADD_ASSOC;change(memory u(Yle records(n2w j))=panSem.Word wordwidth);rewrite Below by(apply Region;lia);exact WordCell. }
destruct(Ybl _ _ _ _ Put)as(Lu&_).
assert(Acc:Ya u(strlit "acc")(Ygr records(n2w j)24))by(unfold Ya;rewrite Lu;exact Re).
assert(Nu:Ya u(strlit "nkeys")(n2w total))by(unfold Ya;rewrite Lu;apply Yat;[discriminate|exact Count]).
destruct(YA8 _ _ _ _ Sum)as(p&q&Left&Right& ->).
change(FLOOKUP(locals u)(strlit "nkeys")=Some(ValWord p))in Left;rewrite Nu in Left;injection Left as<-.
pose proof(Yme _ _ _ _(Ybe _ _ _(n2w 16)Acc)Right)as Observed;rewrite WidthCell in Observed;injection Observed as<-.
split.
- unfold Ya;rewrite Yb0c by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite<-word_add_n2w,n2w_w2n;reflexivity.
- apply(YbCC(memory s));[exact Widths|intros i B;apply Below,Region;lia].
Qed.
End Qb2C.
Module Qb2D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY QaN QdP Qds Qam QcV.
Import panProps.
Import Q1c QaO QY6 Qb2C QmS Q1S.
Local Opaque evaluate Yh.
Theorem YemN {F} tx records array tab n:forall ws j total(s t:state 64 F),Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YuX(n2w j) ->Ya s(strlit "nal")(n2w n) ->Ya s(strlit "nkeys")(n2w total) ->j+list.LENGTH ws=n ->w2n array+(n+1)*8<=w2n tab ->YR7 s tx records array tab n ->YNt s tab array(j+1) ->stored_widths(memory s)records j ws ->(forall i,j<=i<n ->w2n(Yle records(n2w i))+8<=w2n array) ->evaluate(YTP,s)=(None,t) ->Ya t(strlit "nkeys")(n2w(total+slots ws)).
Proof.
induction ws as[|width tail IH];intros j total s t T A I Nl Count Len Room Rows Old Widths Region Run;assert(J:j<=n)by lia;assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab);assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia);assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia);change(evaluate(While Ybvx YIx,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybvy s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run;
[assert(Nj:j=n)by(cbn[list.LENGTH]in Len;lia);rewrite Nj,N.ltb_irrefl in Run;cbn in Run;injection Run as<-;cbn[slots fold_right];rewrite N.add_0_r;exact Count|].
cbn[list.LENGTH]in Len;assert(Lt:j<n)by lia;rewrite(proj2(N.ltb_lt _ _)Lt)in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YIx,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfT YIx eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(YemM(dec_clock s)u tx records array tab n j total width tail T A I Count Rows Old Lt Room Widths ltac:(intros;apply Region;lia)Row)as(Nk&Wr).
destruct(Ybvw(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru&Bu&Iu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YIx eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaO.Ybi(strlit "al_addrs")YIx eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaO.Ybi(strlit "nal")YIx eq_refl _ _ _ Row Logic.I);exact Nl).
replace(total+slots(width::tail))with((total+width)+slots tail)by(unfold slots;cbn[fold_right];lia).
apply(IH(j+1)(total+width)u t Tu Au Iu Nu Nk ltac:(lia)Room Ru);[replace(j+1+1)with(j+2)by lia;exact Bu|exact Wr|intros i B;apply Region;lia|exact Run].
Qed.
End Qb2D.
Module Qb2E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Q1c QY6 QaX QJ Qbc QZw Qb2D QmS Q1S Q7X.
Theorem YemO {F}(s t:state 64 F)tx records array tab n be key ws:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->YR7 s tx records array tab n ->list.LENGTH ws=n ->stored_widths(memory s)records 0 ws ->
(forall i,i<n ->w2n(Yle records(n2w i))+8<=w2n array) ->follows_route YbwB YXp s YuZ t ->Ya t(strlit "nkeys")(n2w(slots ws)).
Proof.
intros T A Nl Be Cell Low Room Rows Len Widths Region Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
assert(Nwidth:list.LENGTH ws<=n)by lia;revert Len;inversion Edge;subst.
match goal with E:evaluate(Ybvd,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(Ybvg s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(_&Keep).
assert(Ru:YR7 u tx records array tab n)by(apply(Ybvu s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Wu:stored_widths(memory u)records 0 ws).
{ apply(YbCC(memory s));[exact Widths|intros j Bound;apply Keep;intro Eq;specialize(Region j ltac:(lia));rewrite Eq in Region;lia]. }
destruct(Ybl _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst;intro Len.
lazymatch goal with E:evaluate(YTP,?st)=(None,?last) |- _=>apply(YemN tx records array tab n ws 0 0 st last);[apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact T]]|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaS|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|apply Yat;[discriminate|apply YaS]|exact Len|exact Room|exact Ru|exact First|exact Wu|intros;apply Region;lia|exact E]end.
Qed.
Import Q0N QaXP Qau Qad Qae.
Theorem YemP {F}(s t:state 64 F)tx records array n be key:code s=Yh ->Yo s array ->w2n array<=w2n Yz ->(n+1)*8<dimword 64 ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->YR7 s tx records array array n ->
(n=0 \/(YcrS s tx/\Yj s tx 216=panSem.Word(n2w n))) ->follows_route(binding_tail::YbwB)Yno s YuZ t ->exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source(q&u& [= <-] &Edge&Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n/\slots ws<=92274688/\stored_widths(memory s)records 0 ws/\
forall i,i<n ->w2n(Yle records(n2w i))+8<=w2n array).
{ destruct Source as[->|[(p&count&ws&P&Q&Len&Bound&Stored& (h&fp&sp& (Heap&_) &_&_&Range) &_)Slot]].
- exists[];split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|intros;lia]]].
- unfold Yj in P;rewrite(proj1 Rows)in P;injection P as<-.
rewrite Slot in Q;injection Q as<-;unfold Yo in Hp;rewrite Hp in Heap;injection Heap as<-.
assert(Cast:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws&Len&Max&Widths&Region).
destruct(Ybwm s u array n C Hp Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
exists(slots ws);split;[|exact Max].
apply(YemO u t tx records array(Yab array(n2w((n+1)*8)))n be key ws);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold YR7 in*;rewrite Mem;destruct Rows as(H&R&All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I)as(B&k&Cell&K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End Qb2E.
Module Qb2F.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF.
Theorem YemQ {F}(s t:state 64 F)keys n:Ya s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->mapped s ->Yo s keys ->w2n keys<=w2n Yz ->follows_route(binding_tail::Ybwi)YuZ s YOG t ->Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n/\
(forall a,w2n a+8<=w2n keys ->memory t a=memory s a) /\exists stop,Yo t stop/\w2n keys+52*w2n n+8<=w2n stop<=w2n Yz.
Proof.
intros Nk Small M H Fit(q&u& [= <-] &Edge&Path).
destruct(Yma _ _ _ _ _ _ _ _ s u Ybws(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YA8 _ _ _ _ V)as(p&r&Prod&Eight& ->).
cbn[eval]in Eight;injection Eight as<-.
cbn[eval extra.OPT_MMAP]in Prod;rewrite Nk in Prod;injection Prod as<-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite<-(n2w_w2n n)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yo s h)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Call M).
assert(Cb:=proj1 Mb).
split;[unfold Ya;rewrite(Ymc Ybwi Ybwr Ybwh YOG(strlit "al_keys")b t(proj2 Ybws)eq_refl Cb Path);apply YaS|].
split;[unfold Ya;rewrite(Ymc Ybwi Ybwr Ybwh YOG(strlit "nkeys")b t(proj2 Ybws)eq_refl Cb Path);apply Yat;[discriminate|exact Nk]|].
split.
- intros a Low;rewrite(Ybwk b t keys Mb(YaS _ _ _)Fit Path a Low);exact(f_equal(fun mem=>mem a)Mem).
- pose proof(proj2 Ybws)as Route.
pose proof(YtK Ybwi Ybwr Ybwr Ybwh YOG b t Route eq_refl(proj1 Mb)Path)as Pre.
destruct(YfJ _ _ _ _ _ Pre)as(last&Run&Eq).
pose proof(Yar _ _ YbwJ(before_mark Ybwr Ybwh,b) (proj1 Mb)eq_refl _ _ Run)as Gl.
pose proof(f_equal snd Eq)as Et;change(globals last=globals t)in Et.
exists(Yab keys((n*n2w 52)+n2w 8)%w);split;[unfold Yo;rewrite<-Et;change(FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in Gl;rewrite Gl,G,FLOOKUP_UPDATE;reflexivity|specialize(Space Fit);rewrite Bytes in Space;lia].
Qed.
End Qb2F.
Module Qb2G.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QY6 Q4K QfE Qb2B Qb2E Qb2F QaXP.
Definition YemR {F}(start:state 64 F):=forall s array,reached QG.entry_call start Yno s ->Yo s array ->Ya s(strlit "nal")(n2w 0) \/exists n tx records be key,Ya s(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\Ya s(strlit "tx")tx/\
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=panSem.Word key/\w2n key+27<=w2n array/\
YR7 s tx records array array n/\YcrS s tx/\Yj s tx 216=panSem.Word(n2w n).
Theorem YemS {F}(start last:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YemR start ->reached QG.entry_call start YOG last ->exists keys k stop,Ya last(strlit "al_keys")keys/\Ya last(strlit "nkeys")(n2w k) /\
k<=92274688/\Yo last stop/\w2n keys+52*k+8<=w2n stop<=w2n Yz.
Proof.
intros M Base Inputs At.
destruct(YeG _ _ _ _ _ _ Ybws(proj1 M)At)as(s&Site&Path).
destruct(YeG _ _ _ _ _ _ address_array_route(proj1 M)Site)as(en&Origin&Route).
pose proof(YP _ _(proj1 M)_ _ Origin)as Cen.
destruct(Ybwp start en Yno M Base eq_refl Origin)as(array&H&Floor&Fit).
assert(Count:exists k,Ya s(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(Inputs en array Origin H)as[Zero|(n&tx&records&be&key&Nl&Small&Tx&Be&Cell&Low&Rows&Located)].
- exists 0;split;[exact(YemL en s array Cen H Fit Zero Route)|lia].
- exact(YemP en s tx records array n be key Cen H Fit Small Tx Nl Be Cell Low Rows(or_intror Located)Route). }
destruct Count as(k&Nkeys&Limit).
assert(Cast:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
destruct(transaction_array_heap start s YuZ M Base eq_refl Site)as(keys&Hp&_&Range&_).
destruct(YemQ s last keys(n2w k)Nkeys ltac:(rewrite Cast;change(dimword 64)with 18446744073709551616;lia)
(path_mapped _ _ _ _ M Site)Hp Range Path)as(Keys&Nk&_&stop&End&Extent).
exists keys,k,stop;rewrite Cast in Extent;auto.
Qed.
End Qb2G.
Module Qb2H.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB QaCo QaCq Qb0w Qtq.
Definition YemT(p:prog 64):=match p with|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=YDA) &&bool_decide(f=strlit "alloc")
|_=>false end.
Example precompile_floor_checks:forallb(YaG YemT YJx)(functions guestAst)=true/\
forallb(YaG YemT writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YemU {F} a b(s dest:state 64 F)p:code s=Yh ->YemT(Seq a b)=false ->excludes_site YemT YJx a=true ->YemT p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 precompile_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YemV {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YemT p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YemU Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YemU Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YemU YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Ynf YEk c(w2n YG)Cc _ YemT(proj2 precompile_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Lemma YemW:YtD=Ybch.
Proof. reflexivity. Qed.
Theorem YemX {F}(start sn:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtD sn ->Yo sn tab ->exists base,FLOOKUP(globals sn)YDA=Some(ValWord base) /\w2n base+360<=w2n tab.
Proof.
intros M B At H;rewrite YemW in At.
destruct(YbdW start sn M B At)as(base&P&hp&Top&R).
unfold Yo in H;rewrite H in Top;injection Top as<-;exists base;split;[exact P|lia].
Qed.
End Qb2H.
Module Qb2I.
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
Import Qfy Qb2H Qb0w Qtq QaCo QaCp QaCq Qfl Qag Qan Qcd Qrj QaB QQ QaS Qae QbI Qab Qahn ProtectedGlobal QyO.
Example before_aa_fork:forallb(YaG address_mark YPJ)(functions guestAst)=true/\
init_spine address_mark YPJ 13 Ypg=true/\
snd(split_sequence 13 Ypg)=Seq Y5v YC1/\address_mark YtD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YemY {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start YtD s ->exists u v ret last,reached QG.entry_call start YAu u/\evaluate(YAu,u)=(Some(panSem.Return ret),v) /\
globals last=globals v/\reached YC1 last YtD s/\code last=Yh.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_aa_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcz _ _ 13 Ypg main YtD s Closed C Spine Mark More)as(x&Prefix&To).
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
Lemma YemZ {F}(start u v:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu u ->evaluate(YAu,u)=(Some(panSem.Return ret),v) ->exists base,FLOOKUP(globals v)YDA=Some(ValWord base) /\w2n YG<=w2n base.
Proof.
intros M B At Run;pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite(Ya0i 2 YAu u)in Run;change(evaluate(Seq Ybd0(snd(split_sequence 2 YAu)),u)=(Some(panSem.Return ret),v))in Run.
destruct fork_effects as(P&Suf&Safe&Flow&Shape);rewrite Shape in Run.
destruct(YaD _ _ _ _ _ Flow Run)as(mid&Before&Rest).
destruct(YaD Ybd1 Ybd2 mid v ret eq_refl Rest)as(last&Alloc&Tail).
pose proof(YcRV 2 YAu u mid Before)as Into;rewrite Shape in Into.
assert(Site:reached QG.entry_call start Ybd1 mid).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ At Into)|apply seq_left_run]. }
destruct(YemV start mid Ybd1 M B eq_refl Site)as(base&Hp&Low&High).
assert(A:evaluate(Yls YDA 360,mid)=(None,last))by(rewrite evaluate_eqn in Alloc|-*;exact Alloc).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(Ysx mid last YDA 360 base(proj1 Mm)Hp High eq_refl A)as(_&_&_&G).
assert(Ptr:FLOOKUP(globals last)YDA=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
exists base;split;[|exact Low].
rewrite(Yar _ _(proj1(proj2(proj2 fork_site_checked)))(Ybd2,last) (proj1(YQ _ _ _ _ Alloc Mm))Safe _ _ Tail);exact Ptr.
Qed.
Theorem Yema {F}(start sn:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtD sn ->Yo sn tab ->exists base,FLOOKUP(globals sn)YDA=Some(ValWord base) /\w2n YG<=w2n base/\w2n base+360<=w2n tab.
Proof.
intros M B Site Hp.
destruct(YemY start sn(proj1 M)Site)as(u&v&ret&last&At&Run&G&Path&Cl).
destruct(YemZ start u v ret M B At Run)as(base&Ptr&Low).
destruct fork_site_checked as(_&_&Safe&Post).
assert(P:FLOOKUP(globals sn)YDA=Some(ValWord base))by(rewrite(proj2(Yal _ _ Safe _ _ _ _ Cl Post Path)),G;exact Ptr).
destruct(YemX start sn tab M B Site Hp)as(b&Pb&Hi);rewrite P in Pb;injection Pb as<-.
exists base;auto.
Qed.
Theorem Yemb {F}(start sn s1:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtD sn ->Yo sn tab ->reached YtD sn YKI s1 ->exists base,FLOOKUP(globals s1)YDA=Some(ValWord base) /\w2n YG<=w2n base/\w2n base+360<=w2n tab.
Proof.
intros M B At Hp To;destruct(Yema start sn tab M B At Hp)as(base&P&Bounds).
destruct(YemY start sn(proj1 M)At)as(u&v&ret&last&_&_&_&Path&C).
destruct fork_site_checked as(_&_&Safe&Post).
exists base;split;[|exact Bounds].
rewrite(proj2(Yal _ _ Safe _ _ _ _ C Post(Yn _ _ _ _ _ _ Path To))).
rewrite(proj2(Yal _ _ Safe _ _ _ _ C Post Path))in P;exact P.
Qed.
End Qb2I.
Module Qb2J.
Import Base Classical.
Import words.
Import panSem.
Import Qlo Qzj Qb0h Qca Qas Qdc Qae QJ Qad Qa9 Qcj QS0 QnF QaQ Qbd Qaq QgF QiB QQ.
Open Scope N_scope.
Theorem Yemc {F}(s t:state 64 F)hp bs pl rows n bo arr ws(cells:word 64->Prop):mapped s ->mapped t ->be t=be s ->Yo s hp ->cells ws ->YbR s bo arr pl rows n bs ws ->Yo0 s bs bo arr ->frozen bo arr pl rows n bs cells s hp t ->Yo0 t bs bo arr.
Proof.
intros M Mt Byte H Ws Cat Sep Fr.
destruct(YDW bo arr pl rows n bs cells s hp t Mt Byte Fr)as(_&_&_&Reads&_).
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Mt),(proj2 M);reflexivity).
destruct Cat as(_&_& (h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_) &_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
pose proof(ProofBatch0075.QS0.Yefl s t bs hp items ltac:(lia)Dom(fun a Inside=>Reads ws a Ws(read_block s hp bs pl rows n bo arr ws a Inside))Bind)as Bt.
assert(G:YdQ t hp(YDn bs pl rows n log bo arr buf)items).
{ apply(Yxd s t hp hp _ items Group(N.le_refl _)Dom Byte).
intros item b len a I Seg Cell;apply(Reads ws a Ws);eapply read_table;
[exact(proj1(proj1 Group item I))|exact Seg|exact Cell|left;exists log,buf,items;auto]. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(YuK t top hp bs _ xs items Slots Bt Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.
End Qb2J.
Module Qb2K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QFg Qb0e Qjn Qb0i Qaf Qb0h Qb0v Qcf Qao Qb0f QCE Qb1t Qbu Qbe QaN Qkh Qkg Qb0w Qbg QsL Qbp.
Import alignment.
Import Qb1u QZ.
Import Qb0h Qb0i Qb0e Qb0f QCE Qzj SiteTracker QcA Qc1 QcG Qc4 Qdx Qeu Qax Qbp Qdd QoM Qad Qaw QbI QEA Qxx Qbu QA0 QdN Qag QagN Qasp QaP QeA QfH Qzk Qcd Qb0t Qpm Qbb Qan QaZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import Q2B Qb1v Qzj Qca.
Local Abbreviation body:=Yelm.
Import Qb1y Qb1w Qb1x Qah Qbg Qb0h Qkg Qb0e Qb1t.
Section Words.
Context {F:Type}(m:state 64 F)(h st pad word:word 64).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h.
Hypothesis L0:w2n h<=w2n Yz.
Hypothesis Layout:Yb5 m st pad YG.
Hypothesis Above:w2n YG<=w2n word.
Hypothesis Below:w2n word+8<=w2n h.
Local Abbreviation P:=(fun t=>memory t word=memory m word).
Lemma word_same(u t:state 64 F):Yy t=Yy u ->P u ->P t.
Proof. intros E;cbv beta;rewrite(f_equal fst E:memory t=memory u);auto. Qed.
Lemma Yemd q args:Yegp q=true ->YN q(strlit "memcpy")args ->Qb1w.memcpy_index_ok m q args ->YcF body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(Yegi u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yegc map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj1(Yegs q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yego in Sh;destruct(Yega d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:Y7h(strlit "memcpy")(d::rest)=Some x)by(unfold Y7h;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(Yegj u t(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base&Room&Fit);split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
cbv beta;rewrite(Keep word Below);exact Pu.
Qed.
Lemma Yeme q args:Yegp q=true ->YN q(strlit "keccak256")args ->YcF body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(Yegi u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yegc map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yegs q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y7h(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(Qb1w.reached_sponge m Mm st pad Layout q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yegk u t _ b ls rt ret st pad(fun a=>a=word)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a ->;change(w2n YG)with 2701132496 in Above;lia)ltac:(intros vs o Av N2;rewrite(Yegt u x a1 a2 p vs o Lx Av N2);split;[change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])Run)as Keep.
cbv beta;rewrite(Keep word eq_refl);exact Pu.
Qed.
Lemma Yemf q:List.In q Yeln ->environment_store q=true ->Yd0 body m P q.
Proof.
intros Member Store;destruct q;try discriminate Store.
intros u r t At Pu Run Flow;pose proof(path_mapped _ _ _ _ Mm At)as Mu.
assert(Dest:exists dst,eval u e=Some(ValWord dst) /\w2n h<=w2n dst).
{ destruct(Yeg4 e)eqn:Fresh.
- exact(fresh_store_base m h(proj1 Mm)H0 L0 e e0 u At Fresh).
- assert(Only:List.In(panLang.Store e e0)(filter(fun q=>environment_store q&&negb(Yeg5 q))Yeln)).
{ apply filter_In;split;[exact Member|rewrite Store;cbn[Yeg5];rewrite Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[Eq|[]];injection Eq as<- <-.
exact(Qb1x.listed_store_above m u h word Mm H0 L0 ltac:(lia)At). }
destruct Dest as(dst&A&Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e0)as[val|];[|injection Run as _<-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
cbn[memory set_memory];rewrite(Qdd.stores_above _ _ _ _ _ Lo W word ltac:(lia));exact Pu.
Qed.
End Words.
Import Qbe Qbp QCE Qb0f Qb0i Qb0w Qb0v Qcf QaN Qc1 QcG QFg.
Definition Yemg q:=match q with|DecCall _ _ f _ _|Call _ f _=>negb(Yefg f) ||YegD q|_=>true end.
Example environment_allocators_tracked:forallb Yemg Yeln=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yemh {F}(m a:state 64 F)h st pad x:mapped m ->Yo m h ->w2n h<=w2n Yz ->Yb5 m st pad YG ->caller_path Ylp YjI a Yeb m ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory a x=memory m x.
Proof.
intros Mm H0 L0 Layout Path Above Below.
set(P:=fun t:state 64 F=>memory t x=memory m x).
destruct checked_environment_message_spine as(Check&Only&_).
assert(Ok:spine_ok Yelm m P Ylp Yelm).
{ apply(YefR Yelm m P(word_same m x)prefix_leaf _ Ylp _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YefK q)eqn:Ro.
+intros u r v A Pu E _;apply(word_same m x u v);[|exact Pu].
exact(Ydq YefK YefL q Ro u v r(YP _ _(proj1 Mm)_ _ A)E).
+apply(Yemf m h x Mm H0 L0 Above Below q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YefK f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YP _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(word_same m x u v);[|exact Pu].
exact(YefL f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold Yelo in Cal;destruct(Yefg f)eqn:Alloc.
*intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
assert(Family:List.In f YefX).
{ unfold Yefg in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[YefX map List.In];tauto. }
destruct(Yeff u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tracked:YegD q=true).
{ pose proof environment_allocators_tracked as E;apply List.forallb_forall with(x:=q)in E;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yemg]in E;rewrite Alloc in E;exact E. }
destruct(Yph YegD body m u q(w2n h)tracked_observer_checked(proj1 Mm)environment_floor_checked ltac:(exists h;split;[exact H0|lia])Rloc Tracked)as(hu&Hu&Low&High).
destruct(Yeg2 u t f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
unfold P in*;rewrite(Keep x ltac:(lia));exact Pu.
*pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q)in Good;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(Yemd m h x Mm H0 L0 Above Below q args Good Here(ordinary_copy_indices m h q args Mm H0 L0 In Here)).
-- exact(Yeme m h st pad x Mm H0 L0 Layout Above Below q args Good Here). }
apply(Yegy body m P Ylp
ltac:(intros s t E;unfold P;rewrite(f_equal(@memory _ _)E:memory t=memory s);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)YjI a _ m Path(reached_root _ _)Ok);reflexivity.
Qed.
End Qb2K.
Module Q61.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT.
Import QaM QRc Qah Qtx.
Lemma ordinary_lookup_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra cell directory floor:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Data Dom Byte L C;pose proof L as(Group&_).
pose proof Group as(h&_&_&H&A&Limit&_).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
assert(Stop:Yo t h)by(unfold Yo;now rewrite Gl).
destruct(active_catalog_older_frame s t h h bs pl rows n bo arr tx log buf cell directory floor M Group C H Stop A
ltac:(lia)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)ltac:(intros;rewrite Gl;reflexivity))as(Gt&Ct).
split;[|exact Ct].
exact(YZ0 s t bs pl rows n bo arr tx log buf extra h h L Gt H Stop(N.le_refl _)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Q61.
Module Q8x.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import extra.
Import panLang.
Import QHm Qtx Qqq Qfc Qbo QD1 Qav QT QgG QaB QbT QbJ.
Local Abbreviation account:= (Yi guestFn_get_account).
Theorem ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
forall b len a,extra b len ->YB b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycy bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yv1 in Run,At.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\
forall base len a,extra base len ->YB base len a ->memory mid a=memory b a).
{ destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb(fun _ _ _ _ _=>eq_refl)))].
assert(E:reached QG.entry_call start Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(YZ0 b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
intros base len a Own[_ EndA];specialize(Ext hp Hp base len Own);apply Keep;lia. }
destruct Transition as(Lm&Cm&Words);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
split;[exact Lt|split;[exact Ct|]];intros base len a Own A.
change(memory(Yl t)a=memory s a);rewrite Result.
exact(eq_trans(Words base len a Own A)(Saved base len a Own A)).
Qed.
End Q8x.
Module QW5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qbz Qd9 QaX Qbw QaN QQ Qdg Qab Qah QJ QG Qvh.
Open Scope N_scope.
Local Abbreviation check_body:=(Yi guestFn_check_transaction).
Local Definition Yemi(p:prog 64):bool:=match p with DecCall name One f[Var Local addr] (Dec next _ _ _)=>bool_decide(name=strlit "acct")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "sender")&&bool_decide(next=strlit "base_fee")
|_=>false end.
Definition Y9R:prog 64:=match prefix_target Yemi[strlit "sender"]check_body with|Some p=>p|None=>panLang.Skip
end.
Import extra.
Import Qax QaT QaM Qcl Qao QcP QN Qae Qad.
Import alignment.
Local Definition check_name:=strlit "check_transaction".
Local Definition check_call(f:funname):bool:=bool_decide(f=check_name).
Local Opaque Yh.
End QW5.
Module QOL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QQK Qcy QT Qag QaT Qa7 Qj5 Qbi Qcz Qdu Qaf QJ Qjg QN QG Qm2 Qii.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yd4 p then[]else
match p with|Seq a b|If _ a b=>preceding_calls a++preceding_calls b|While _ b|Dec _ _ _ b=>preceding_calls b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|Call _ f _=>[f]
|_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YcLs f)++tail)
|_,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Local Example witness_after_initialization:forallb(cut_entry Yd4 witness_read_suffix before_name)(functions guestAst)=true/\
Yfc Yd4 witness_read_suffix before_name QG.entry_call=true/\
Yfc Yd4 witness_read_suffix before_name after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example nibble_stable:keeps_key YaH Ys1 Yeo=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Theorem indexed_witness_nibble_order input ctxt initial k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start after_block_read s ->Ycvj s YaH 64.
Proof.
intros D start Visit.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc4 Yd4 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycx2 input ctxt initial k st D Before)as(bs&ptr&B&P&Fit).
pose proof(YP _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
Import QW5.
Local Definition sender_read(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.
Local Example sender_read_after_initialization:forallb(cut_entry Yd4 sender_read before_name)(functions guestAst)=true/\
Yfc Yd4 sender_read before_name QG.entry_call=true/\
Yfc Yd4 sender_read before_name Y9R=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yemj input ctxt initial k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start Y9R s ->Ycvj s YaH 64.
Proof.
intros D start Visit.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_read_after_initialization as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc4 Yd4 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycx2 input ctxt initial k st D Before)as(bs&ptr&B&P&Fit).
pose proof(YP _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QOL.
Module Q3D.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT.
Import QaM QRc Qah Qtx.
Import extra.
Import Q61 Q8x QW5 QOL QbI.
Local Abbreviation account:= (Yi guestFn_get_account).
Local Definition read_tail:=match Y9R with DecCall _ _ _ _ body=>body|_=>Skip end.
Local Example Yemk:Y9R=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]read_tail.
Proof. reflexivity. Qed.
Definition Ype bs pl rows n bo arr tx log buf b len:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\w2n bs<=w2n b.
Lemma Yeml {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr tx log buf(Ype bs pl rows n bo arr tx log buf)s.
Proof.
intros Group;split;[exact Group|].
destruct Group as(h&old&fresh&Ptr&_&_&_&_&_&_&Block&Tx&_&Gr&Range).
split.
- intros hp H b len[Owned Low];unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Range b len Owned).
- intros hp os fs H Bl Tr G q I b len c k[Owned Low]Seg;exact(proj2(proj1 G q I)b len c k Owned Seg).
Qed.
Local Example Yemm:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(account,One)).
Proof. vm_compute;reflexivity. Qed.
End Q3D.
Module Q2O.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qjs QdW QauC Qhz QbP Qig Qtx.
Import QPO QgF QmQ Qa3.
Import QHm QgJ Qau5 Qob Qvj QavE Q0O QLV Qbb Qvb QFo.
Import panLang.
Import QT Qeb QnK Qb3.
Local Abbreviation body:=(Yi guestFn_get_code).
Lemma Yemn {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra:let key:=YE bs in
Ycy bs pl rows n bo arr tx log buf extra s ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n key)52 ->Ycy bs pl rows n bo arr tx log buf extra t.
Proof.
intros key(Group&Bounds&Apart)Low End Gl Dom Byte Around.
split;[exact(Y4O s t bs pl rows n bo arr tx log _ Group Low End Gl Dom Byte Around)|].
split;[intros hp H;apply(Bounds hp);unfold Yo in*;now rewrite Gl in H|].
destruct Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range).
set(owns:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Bl':List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Around;left;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Around;right;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(G:YdQ t hp owns(old++fresh)).
{ apply(Yxd s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(_&Away).
specialize(Away key 64 b len(active_key_region bs pl rows n bo arr tx log _)Sg).
unfold YV in Away;apply Around;lia. }
intros h os fs H B T Items.
destruct(Yp3 t hp h bs tx _ _ old fresh os fs owns owns Bl' Tr' G B T Items)as(<- & <-).
exact(Apart hp old fresh Ptr Bl Tr Gr).
Qed.
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycy bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Yemo(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->layout t/\forall b len a,extra b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M Layout Own Bound Addr Run.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Ycz addr(record_key_size row)a ->exists b len,extra b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YB;rewrite(YnA addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YeaJ bs pl rows n bo arr tx log buf extra en fin false row(Yx item)addr(n2w 1)rv
Le Member Se Me T K V Fit Query Body)as(Lf&Keep).
split;[change(layout(Yl t));rewrite Exit;exact Lf|].
intros b len a R W;change(memory(Yl t)a=memory(Yl s)a).
rewrite Exit,<-Entry;exact(Keep b len a R W).
Qed.
Theorem Yemp(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->layout t/\forall b len a,extra b len ->YB b len a ->
(w2n a+8<=w2n addr \/w2n addr+52<=w2n a) ->memory t a=memory s a.
Proof.
intros M Layout Own Key Low Bound Run.
destruct(YeDX s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- split;[|intros;exact(f_equal(fun m=>m a)(f_equal fst Data))].
exact(Yemn s t bs pl rows n bo arr tx log buf extra Layout Low Bound(f_equal snd Data)Dom Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(Yemn s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(Yemo u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark)as(Lm&Keep).
split;[|intros b len a R W E;rewrite(f_equal fst Final:memory t=memory mid), (Keep b len a R W);exact(Around a E)].
exact(Yemn mid t bs pl rows n bo arr tx log buf extra Lm Low Bound(f_equal snd Final)Df Bf(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Code.
Import QRc Q3D QrH QbT Qa7 Qb7.
Theorem admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Ycy bs pl rows n bo arr tx log buf regions t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\
forall b len a,regions b len ->YB b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a.
Proof.
intros D start Out Site Cell Buf Early End Own Layout Scan Run.
pose proof Layout as(Group&_).
destruct(Yo7 input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Group as(_&_&_&_&_&_&_&_&Bs&_);rewrite Bs in Name;injection Name as<-.
pose proof(Yvg input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yemp bs pl rows n bo arr tx log buf regions s t rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout(Own ltac:(lia))Key ltac:(lia)ltac:(lia)Run)as(L&Keep).
destruct(YeGD bs pl rows n bo arr tx log buf cell dir floor Cell Buf Early End
input ctxt s0 k out s t rv D Out Site(conj Group Scan)Run)as(_&S).
exact(conj L(conj S Keep)).
Qed.
Theorem admission_get_code input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Ycy bs pl rows n bo arr tx log buf regions t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\
forall b len a,regions b len ->YB b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a.
Proof.
intros regions D start Out Site Cell Buf Early End.
apply(admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Cell Buf Early End).
intro Low;left;split;[apply active_key_region|exact Low].
Qed.
End Q2O.
Module Qb2L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ.
Import QFl QazC QcQ QWn.
Section StorageHeader.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma Yemq(s t:state 64 F) (in_block:bool)row tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,regular b len ->YB b len a ->memory t a=memory s a) /\
forall peer p a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->p<>tab ->YB p 88 a ->memory t a=memory s a.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YdQ s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Ycz key(record_key_size row)a ->exists b len,combined b len/\YB b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczR s t hp combined pre item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
split.
- intros b len x R W;apply(Keep b len x);[left;left;exact R|exact W].
- intros peer p x Mem Cell Diff InWord.
destruct(Ybn s tx _ _ peer Tx Mem)as(xs&q&ys&Eq& (_&Sl) &_).
change(Yj s tx(record_offset peer)=Word(Yx q))in Sl.
rewrite Sl in Cell;injection Cell as<-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite<-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yx q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto].
Qed.
Lemma Yemr(s t:state 64 F) (in_block:bool)row tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall storage,Yj s tx 32=Word storage ->
(if in_block then True else record_offset row<>32) ->Yj t tx 32=Word storage/\ Yj t storage 56=Yj s storage 56.
Proof.
intros Layout Member Slot M T K V Fit Covered Run storage Storage Other.
set(peer:=Build_record_table 32 20 24 8).
assert(Index:List.nth_error tx_rows 3=Some peer)by reflexivity.
pose proof(List.nth_error_In _ _ Index)as InPeer.
pose proof(proj1 Layout)as Group.
assert(Diff:storage<>tab).
{ destruct in_block.
- intros E;exact(Yebs s bs pl rows count bo arr tx log builder row peer tab storage Group Member InPeer Slot Storage(eq_sym E)).
- destruct(List.In_nth_error _ _ Member)as(i&I).
apply(Yebr s bs pl rows count bo arr tx log builder 3 i peer row storage tab Group Index I);[intro E;subst i;rewrite Index in I;injection I as<-;contradiction Other;reflexivity|exact Storage|exact Slot]. }
destruct Group as(h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&U&Gr&B).
destruct(Ybn _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj s tx 32=Word(Yx q))in Field;rewrite Storage in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yde s h q(Yx q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_&Limit).
destruct(Yemq s t in_block row tab key value ret Layout Member Slot M T K V Fit Covered Run)as(Regular&Peer).
split.
- unfold Yj;rewrite(Regular tx 72(tx+n2w 32)%w);[exact Storage|right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- apply(Peer peer storage _ InPeer Storage Diff).
rewrite Addr;unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End StorageHeader.
End Qb2L.
Module QTe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ.
Import QFl Qb2L QHm QcQ.
Section StorageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf storage:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation layout:= (Ycy bs pl rows count bo arr tx log buf extra).
Definition YhJ(s:state 64 F):=Yj s tx 32=Word storage/\Yd7 s storage.
Lemma Yems(s t:state 64 F)hp floor:layout s ->Yo s hp ->floor<=w2n tx ->w2n tx+72<=w2n storage ->YhJ s ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YhJ t.
Proof.
intros((h&os&fs&Hp&_&_&_&TxFit&_&_&_&Tr&_&Gr&_) &_)H Low Above(Sl&Rt)Old.
unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybn _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj s tx 32=Word(Yx q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yde s hp q(Yx q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_&Bound).
rewrite<-Addr in Bound. unfold YhJ,Yd7,Yj.
split;rewrite Old;first[exact Sl|exact Rt|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma Yemt(s t:state 64 F)hp:layout s ->Yo s hp ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YhJ t.
Proof. exact(Yems s t hp(w2n bs)). Qed.
Lemma Yemu(s t:state 64 F)addr ret:mapped s ->layout s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YhJ s ->YhJ t.
Proof.
intros M Layout Addr[Fit Query]Run(Sl&Rt).
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:layout ent)by(change(layout(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
assert(SlE:Yj ent tx 32=Word storage)by(change(Yj(Yl ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(Yemr bs pl rows count bo arr tx log buf extra ent fin true YaF(Yx item)addr(n2w 1)v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF&Root).
change(YhJ(Yl t));unfold YhJ,Yd7;rewrite Exit;split;[exact SlF|].
change(Yj fin storage 56=Word(n2w 0));rewrite Root;change(Yj(Yl ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
Lemma Yemv(s t:state 64 F)addr:mapped s ->layout s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->YhJ s ->YhJ t.
Proof.
intros M Layout Addr[Fit Query]Run(Sl&Rt).
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:layout ent)by(change(layout(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
assert(SlE:Yj ent tx 32=Word storage)by(change(Yj(Yl ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(Yemr bs pl rows count bo arr tx log buf extra ent fin false row(Yx item)addr(n2w 1)v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF&Root).
change(YhJ(Yl t));unfold YhJ,Yd7;rewrite Exit;split;[exact SlF|].
change(Yj fin storage 56=Word(n2w 0));rewrite Root;change(Yj(Yl ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
End StorageMarks.
End QTe.
Module Q7Q.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QbI QY Q3d QaM QaX Qbw QQ QJ QFJ QtF Qaig Qfh QaI Qas QG Qae Qvh Qay.
Import QU Qaw Qab Qad.
Open Scope N_scope.
Lemma Yemw {F}(s z:state 64 F):mapped s ->child_run YC8 s sender_body z ->
(forall hp,Yo s hp ->aligned 3 hp/\w2n hp<=w2n Yz) ->exists key stop,Yo s key/\Yo z stop/\Ya z(strlit "sender")key/\
aligned 3 key/\aligned 3 stop/\w2n key+24<=w2n stop<=w2n Yz/\
memory z=memory s/\globals z=globals s|+ (strlit "heap_ptr",ValWord stop).
Proof.
intros Ms Edge Bounds.
destruct(Yma[]YeUU _ _ _ _ _ sender_body s z
recovery_sender_route(proj1 Ms)Edge)as(pc&ls&rt&v&t& (vs&A&L&_) &Run& ->).
change(Some[ValWord(n2w 24)]=Some vs)in A;injection A as<-.
rewrite(proj1 Ms)in L;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(size&Val&Argument& ->);injection Val as<-.
destruct(YdU(set_locals ls(dec_clock s))t(n2w 24)v(proj1 Ms)Argument Run)as(key&Ptr&Room&Cap& -> &Mem&Glob).
change(Yo s key)in Ptr.
destruct(Bounds key Ptr)as(Align&Limit).
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
exists key,(Yab key(n2w 24));split;[exact Ptr|].
split.
- unfold Yo;change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab key(n2w 24)))).
rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- split.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact Align|split].
*unfold Yab;apply aligned_align.
*exact(conj(conj Room Cap)(conj Mem Glob)).
Qed.
End Q7Q.
Module QYj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon.
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo/\len=Yc6 bo arr.
Lemma receipt_gap_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n bo<=w2n arr ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s.
Proof.
intros Group Order Sep;split;[exact Group|split].
- destruct Group as(h&_&_&P&_&_&_&_&_&_&_&_&_&_&Bounds).
intros hp H b len[-> ->];unfold Yo in H,P;rewrite H in P;injection P as<-.
pose proof(Bounds bo 72 ltac:(left;right;right;right;left;left;right;left;auto)).
pose proof(Bounds arr 128 ltac:(left;right;right;right;left;left;right;right;auto)).
unfold Yc6;lia.
- intros h os fs H B T G item I b len c k[-> ->]Seg;exact(Sep h os fs B T G item I c k Seg).
Qed.
Lemma layout_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ycy bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros((hp&old&fresh&Ptr&_&_&_&_&_&_&B&T&_&G&_) &_&Apart)h os fs Bl Tr Group.
destruct(Yp3 s hp h bs tx _ _ old fresh os fs _ _ B T G Bl Tr Group)as(<- & <-).
intros item I c k Seg;exact(Apart hp old fresh Ptr B T G item I bo(Yc6 bo arr)c k(conj eq_refl eq_refl)Seg).
Qed.
Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->caller_path mark YC8 alloc(Ydg false)m ->lower<=clock m ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Ya1 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\
(forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\
forall extra,Ycy bs pl rows n bo arr tx log buf extra m ->Ycy bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf(pub&count&txs&rcs&Pub&Count&Fields&Lo&Sz&Hi)
(Out&_)Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st&Tail&St&Ms&BoName&After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_&Dom&W).
destruct Out as(h&sk&hdr&tab&Heap&_&_&Order& (Bo&_& (endhp&EndHp&Bound&Cap) &_) &_).
unfold Yo in EndHp;rewrite Heap in EndHp;injection EndHp as<-.
destruct(After h Heap)as(Older&Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yj st bo 24=Word txs).
{ unfold Yj;rewrite Older;[exact(eq_trans Slot W)|rewrite Yq by(pose proof(w2n_lt arr);lia);lia]. }
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs&Cs&Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf(Layout _(receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor
M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo)DomS SlotS Bs ltac:(lia)ltac:(lia)GapS Gs Cs)as(Ga&Ca&Keep&Lift).
split;[exact Ga|split;[exact Ca|]]. split;[|intros extra L;exact(Lift _(Layout _ L))]. intros hp a Hp Above End.
unfold Yo in Hp;rewrite Heap in Hp;injection Hp as<-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.
Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->caller_path mark YC8 alloc(Ydg false)m ->lower<=clock m ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Ya1 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\
forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words&_);exact(conj G(conj C Words)).
Qed.
Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->caller_path mark YC8 alloc(Ydg false)m ->lower<=clock m ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Ya1 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\
forall hp a,Yo m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]]. intros hp a H Lo Hi;exact(Words hp a H(or_intror Lo)Hi).
Qed.
Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->caller_path mark YC8 alloc(Ydg false)m ->lower<=clock m ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->cells c ->
(forall off,List.In off[48;56] ->Yj alloc pl off=Yj m pl off) /\
(forall off,List.In off[56;64] ->Yj alloc bo off=Yj m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap. intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_&_&Keep).
destruct Inv as((h&sk&hdr&tab&Hp&_&_&Order& (_&_& (endhp&EndHp&Bound&Cap) &_) &_) &Cats).
destruct(Cats c C)as((_&_&Pl&_) &_).
unfold Yo in EndHp;rewrite Hp in EndHp;injection EndHp as<-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply(Keep h _ Hp);rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QYj.
Module Qb2M.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo QbT Qdq QL6 Qaa Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst Ybf.
 
Import QtE QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ.
Definition Yemx(p:prog 64):=match p with panLang.Call _ f[]=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Definition Yemy:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Example fresh_after_block_record:forallb(cut_entry Yh2 Yemx Yvc)(functions guestAst)=true/\
Yfc Yh2 Yemx Yvc QG.entry_call=true/\
Yfc Yh2 Yemx Yvc Yemy=false/\
forallb(YaG Yemx QcG.writer_family)(functions guestAst)=true/\
excludes_site Yemx QcG.writer_family YtE=true/\
forallb(YaG Yemx YOx)(functions guestAst)=true/\excludes_site Yemx YOx Yp7=true/\
Yemx Yas=false/\Yemx(Seq Yp7 Ysj)=false/\Yemx Yemy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yemz {F}(start s t:state 64 F)lower bo off:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yemy s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->evaluate(Yemy,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(YdKD Yemx Yemy start s lower fresh_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
assert(A:Y8 s).
{ eapply(YkO Yemx start s Yemy lower);try eassumption;try reflexivity;try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp&fp&sp&Ptr&Ord);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yc5 s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yl t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDL en z v(bo+n2w off)%w Ms Exec hp fp sp Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Keep);exact Keep end.
Qed.
End Qb2M.
Module QRv.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qml QpH QaM Qb1L Q8h Qbp Qa4 Qdg QaN Q4M QahI Qb2M Qag Qcf Qah.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply Yn;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
Lemma YxT {F} mark target(u s:state 64 F)p q:mark(Seq p q)=false ->caller_path mark target u(Seq p q)s ->exists t,evaluate(p,s)=(None,t) /\caller_path mark target u q t.
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Import QeD.
End QRv.
Module Qb2N.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Import Qmw Qac QGR QTk QGG QP8 Qb1 Qar Qez QaN QeD Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QjF Qcf Qbp Qdq QN3 QFg Qw1 QHT QiB Qam QAm QnD Qa4 QCE QRv QaM.
Local Abbreviation full:=(Ydg false).
Local Abbreviation price_mark:=(Yfd "price").
Section Phases.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeaT bo arr pl rows n bs cells).
End Phases.
End Qb2N.
Module Q5D.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp.
Local Abbreviation price:= (Yfd "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks:first_before mark price(Ydg false)=Some YC8/\
spine_slot price(strlit "sender")sender_body=true/\
YlJ validation(before_mark price YehV)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem ordinary_admission_route_layout input ctxt s0 k m p lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->lower<=clock p ->caller_path price YfS p(Ydg false)m ->exists alloc key,caller_path mark YC8 alloc(Ydg false)m/\
Yo alloc key/\Ya p(strlit "sender")key/\
forall bs pl rows n bo arr tx log buf c dir floor extra,let regions:=YmS extra key in
w2n YG<=w2n bs ->w2n bs<=floor ->Ycy bs pl rows n bo arr tx log buf extra alloc ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n key/\query_owned regions key/\Ycy bs pl rows n bo arr tx log buf regions p/\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct admission_prefix_checks as(First&Slots&Read).
destruct(YwK mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YPw price YfS p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yemw _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>YejI start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(YxA _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YejK _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start YehV post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
pose proof(ordinary_recovery_from_binding input ctxt s0 k alloc key hp _ post lower D U P Rb Run
ltac:(pose proof(YaE _ _ _ _ E);lia)Ra Hkey Hptr Sender Al Ah Space Mem G)as Recover.
destruct(YfJ _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact Yadx).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Yf7 _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(Yn _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor extra regions SB Below Layout Scan.
destruct(Recover bs pl rows n bo arr tx log buf extra SB Layout)as(Q&L&Fit&Old&Sc).
destruct(ordinary_lookup_data post p bs pl rows n bo arr tx log buf(YmS extra key)c dir floor Mp(eq_trans(eq_sym Data)Kept)ltac:(rewrite(proj2(path_mapped _ _ _ _ M Rp));exact(eq_sym(proj2 Mp)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rp);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Post))L(Sc c dir floor Below Scan))as(Lp&Cp).
split;[exact Fit|split;[exact Q|split;[exact Lp|split;[exact Cp|]]]].
intros a Lo Hi;rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post);exact(Old a Lo Hi).
Qed.
Theorem ordinary_admission_route input ctxt s0 k m p lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->lower<=clock p ->caller_path price YfS p(Ydg false)m ->exists alloc key,caller_path mark YC8 alloc(Ydg false)m/\
Yo alloc key/\Ya p(strlit "sender")key/\
forall bs pl rows n bo arr tx log buf c dir floor,let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
w2n YG<=w2n bs ->w2n bs<=floor ->Ya1 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n key/\query_owned regions key/\Ycy bs pl rows n bo arr tx log buf regions p/\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Heap&Sender&Step).
exists alloc,key;split;[exact Head|split;[exact Heap|split;[exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Below Group Scan.
exact(Step bs pl rows n bo arr tx log buf c dir floor(Ype bs pl rows n bo arr tx log buf)SB Below(Yeml _ _ _ _ _ _ _ _ _ _ Group)Scan).
Qed.
Import Qb2N QFg Qa4.
End Q5D.
Module Qb2O.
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
Import QxK QAc Qc5 QbJ QaB Qdk QaS QaBR QaBK QJk QgQ QaBP Qou QaG Qa5 QaO QJ Qac QaMX QaCL Q8R QgZ QaH QuW Qos QaY QZv QaBN QaMY Qs6 Qdi QaP QjY Qeo QY.
Import alignment byte.
Import Qasp Qjl Qlu QaB8 Qb27 Q58 QaCV.
Fixpoint sender_bytes_match {F}(fuel:nat)(s:state 64 F)(stored key:word 64):bool:=match fuel with O=>true|S n=>sender_bytes_match n s stored key&&bool_decide(Yhv s(stored+n2w(N.of_nat n))%w=Yhv s(key+n2w(N.of_nat n))%w)end.
End Qb2O.
Module Qb2P.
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
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY QKb Qiv Qfh Qa3 Qs1 QaZu QaZg QIE QaI Qo0 Qcp QCD Qas Ql7 QXt QaJq QaP Qabi QCw Qkt Qbh Qb2O Qb27 QaMY Q4Y Q58.
Lemma Yen0 ks stride i:YcMd ks(n2w stride)i=Qlm.slot_address ks i stride.
Proof. unfold YcMd,Qlm.slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n i)at 1;rewrite word_mul_n2w;reflexivity. Qed.
End Qb2P.
Module Qb2Q.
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
Import QaC6 Q3w Q4Y Qlm QjY Qlu QaC5.
Theorem Yen1 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall j,j<size ->Yhv t(byte_offset(slot_address keys next stride)j)=Yhv s(byte_offset key j).
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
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
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yat;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->Yhv pre a=Yhv s a).
{ intros a Safe;change(Yhv z a=Yhv entry a);unfold Yhv,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom&_&End&_);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros j J.
change(Yhv fin(byte_offset(slot_address keys next stride)j)=Yhv s(byte_offset key j)).
rewrite(proj1(Ybay pre fin tab next size stride keys nodes order pos cap value key ret
Cp Tp(YaS _ _ _)Kp SR Sep Vp(YYe _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Tail)j J).
exact(Same _(NoAlias j J)).
Qed.
Import Q7Y Qx0 QeW QcQ QuW Qou QaBq Qac.
Lemma Yen2 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->forall j,j<size ->Yhv t(byte_offset(slot_address keys idx stride)j)=Yhv s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Head Ix Bound Layout Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,Key,V in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5F entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
pose proof(Yen1 entry z tab idx size stride keys nodes order pos cap value key val eq_refl SR Sep Outside M eq_refl eq_refl Head Ix Bound Layout Call)as Copy.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(YcO _ _ _ _ _ _ Tail)as(fin&Store&End).
pose proof(Ypj _ _ _ End)as EndState.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Lp:Ya pre(strlit "nl")idx)by apply YaS.
destruct(YbK pre fin _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp)Lp Store)as(_&_&Other).
intros j J;set(addr:=byte_offset(slot_address keys idx stride)j).
assert(Apart:byte_align addr<>(tab+n2w 56)%w).
{ destruct Layout as((Lo&NR&BoundO) &KLo&KN&PosBound&Width&_).
pose proof(N.mul_le_mono_r _ _ stride Ix);assert(Small:w2n keys+w2n idx*stride+j<dimword 64)by(pose proof(w2n_lt nodes);nia).
assert(Off:w2n addr=w2n keys+w2n idx*stride+j)by(unfold addr;apply Ybaz;lia).
intro E;apply(f_equal w2n)in E;unfold byte_align in E;rewrite w2n_align,Yq in E by(pose proof(w2n_lt nodes);lia).
change(w2n addr/8*8=w2n tab+56)in E;lia. }
change(Yhv u addr=Yhv s(byte_offset key j));rewrite EndState.
change(Yhv fin addr=Yhv entry(byte_offset key j));rewrite<- (Copy j J);fold addr.
unfold Yhv,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_);rewrite D,B,Other by exact Apart;reflexivity.
Qed.
Theorem Yen3 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall j,j<size ->Yhv t(byte_offset(slot_address keys idx stride)j)=Yhv s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Empty Head Ix Bound Layout Run.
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
destruct(evaluate(YrL,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydh st0 tab(n2w 0)idx cap stride)by(unfold Ydh,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdI st0 tab keys nodes order pos size stride cap)by(change(YdI z tab keys nodes order pos size stride cap);unfold YdI,Yan,Yj;rewrite Dom,Mem;exact Layout).
assert(Key0:Ya st0(strlit "key")key)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
intros j J;change(Yhv fin(byte_offset(slot_address keys idx stride)j)=Yhv s(byte_offset key j)).
rewrite(Yen2 st0 fin tab idx size stride keys nodes order pos cap value key ret Key0 SR Sep Outside(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R j J).
exact(YbaR st0 s _ Frame).
Qed.
Import QqE Qly Qasp QeW Qs6 QaMY QaBK Qb2P Q3d.
Theorem Yen4 {F}(s t:state 64 F)tab idx stride keys nodes order pos cap value key ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->idx<>n2w 0 ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos 20 stride cap ->
(forall j,j<20 ->Y1U tab order cap(byte_align(byte_offset key j))) ->w2n key+20<=dimword 64 ->
(w2n(slot_address keys idx stride)+20<=w2n key \/w2n key+20<=w2n(slot_address keys idx stride)) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ye9m t tab keys(n2w stride)nodes idx key/\memory t(YbQ nodes idx(n2w 8))=value.
Proof.
intros M T K V Nz Empty Head Ix Bound Layout Out Fit Sep Run.
pose proof Layout as((Hdr&NR&Lim) &_).
assert(Away:forall j,j<20 ->byte_align(byte_offset key j)<>(tab+n2w 64)%w).
{ intros j J Eq;specialize(Out j J);rewrite Eq in Out;unfold Y1U in Out.
rewrite Yq in Out by(pose proof(w2n_lt nodes);lia);lia. }
pose proof(Yen3 s t tab idx 20 stride keys nodes order pos cap value key ret K Fit Sep Away M T V Empty Head Ix Bound Layout Run)as Copied.
destruct(YbWi s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)as(_& (_&_&_&_&_&Len&Str&Ks&Ns&_) &_&Root&Tree&_).
split;[|exact(Yblw s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)].
split;[exact Len|split;[exact Str|split;[exact Ks|split;[exact Ns|split;[exact Root|split;[exact(proj1(Tree idx eq_refl))|split;[exact Nz|]]]]]]].
intros(j&x&y&J&X&Y&Ne);rewrite Yen0 in X.
change(Yhv t(byte_offset(slot_address keys idx stride)j)=Some x)in X;rewrite(Copied j J)in X.
assert(Same:Yhv t(byte_offset key j)=Yhv s(byte_offset key j)).
{ unfold Yhv,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);rewrite D,B,
(YbcM s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run _(Out j J));reflexivity. }
change(Yhv t(byte_offset key j)=Some y)in Y;rewrite Same in Y;congruence.
Qed.
Import QcC Qeb QaQ Qc2.
Theorem Yen5 {F}(s t:state 64 F)tx tab top key owns:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 8 tab ->YzE s top tab 20 24 owns ->w2n top<=w2n key ->aligned 3 key ->w2n key+20<=dimword 64 ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->exists ks ns,Ye9m t tab ks(n2w 24)ns(n2w 1)key/\
memory t(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1) /\globals t=globals s/\
forall a,w2n a+8<=w2n tab \/w2n top<=w2n a ->memory t a=memory s a.
Proof.
intros M Ts Slot(ks&ns&ord&half&Layout&Head&Empty&Min&Ak&An&Ao&End&_)Low Align Fit Addr Run.
destruct(Ylk s t 8 "addr" tx tab key(proj1 M)Ts Slot Addr Run)as(en&fin&ret&T&K&V&En&Body&Exit).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite En;exact M).
assert(L:YdI en tab ks ns ord(n2w 0)20 24 cap)by(change(YdI(Yl en)tab ks ns ord(n2w 0)20 24 cap);rewrite En;exact Layout).
assert(H:Ydh en tab(n2w 0)(n2w 1)cap 24)by(change(Ydh(Yl en)tab(n2w 0)(n2w 1)cap 24);rewrite En;exact Head).
assert(E:Yd7 en tab)by(change(Yd7(Yl en)tab);rewrite En;exact Empty).
pose proof Layout as((Lo&NR&Lim) &Base&KN&_).
assert(Out:forall j,j<20 ->Y1U tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,YzB by lia.
apply aligned_w2n in Align;change(w2n key mod 8=0)in Align;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite YzB by(pose proof(w2n_lt ns);unfold cap in*;lia);unfold cap in*;lia. }
destruct(Yen4 en fin tab(n2w 1)24 ks ns ord(n2w 0)cap(Word(n2w 1))key ret
Me T K V ltac:(discriminate)E H ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)L Out Fit(or_introl Sep)Body)as(View&Lane).
destruct(YbWi en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap(Word(n2w 1))ret
Me T V E H ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)L Body)as(G&_).
exists ks,ns;split;[change(Ye9m(Yl t)tab ks(n2w 24)ns(n2w 1)key);rewrite Exit;exact View|].
split;[change(memory(Yl t)(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite Exit;exact Lane|].
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-En;exact G|].
intros a Bound;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-En.
apply(YbcM en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap(Word(n2w 1))ret Me T V E H
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)L Body);unfold Y1U;lia.
Qed.
End Qb2Q.
Module Qb2R.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon.
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo/\len=Yc6 bo arr.
Import QYj Qb2Q QcC Qc2 QaW Qd4 QaQ QbQ QgK QaH Qbf Qjn Qc1 Qc4 QcG.
Definition Y8F {F}(s:state 64 F)(tx h:word 64):=exists fence:word 64,w2n tx+72<=w2n h/\ forall off,List.In off[8;16] ->exists tab stop,Yan s tx off tab/\w2n tx+72<=w2n tab/\
w2n tab+88<=w2n stop/\w2n stop<=w2n h/\(if off=?8 then w2n stop<=w2n fence else w2n fence<=w2n tab) /\YzE s stop tab 20 24 Yz8.
Lemma Yen6 {F}(s t:state 64 F)tx h:memaddrs t=memaddrs s ->(forall a,w2n tx<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->Y8F s tx h ->Y8F t tx h.
Proof.
intros D Keep(fence&Top&Rows);exists fence;split;[exact Top|intros off Member].
destruct(Rows off Member)as(tab&stop& [Dom Slot] &Low&Cap&End&Ordered&Empty).
assert(O:off<=16)by(destruct Member as[<-|[<-|[]]];lia).
exists tab,stop;split;[split;[rewrite D;exact Dom|unfold Yj;rewrite Keep;[exact Slot|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]]|].
split;[exact Low|split;[exact Cap|split;[exact End|split;[exact Ordered|]]]].
apply(YNJ s t stop stop tab 20 24 Yz8 Empty(N.le_refl _)D).
intros j J;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yen7 {F}(start pre m:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->exists tx h,FLOOKUP(globals m)(strlit "ts")=Some(ValWord tx) /\Yo m h/\Y8F m tx h.
Proof.
intros M B At Run;destruct(YcPh start pre m M B At Run)as(tx&h&Ts&Hp&Al&Span&Rows).
destruct Rows as(r&e&LowR& (Sr&REnd&R) &EndR&o&f&LowO& (So&OEnd&O) &EndO&_).
assert(Lo:w2n tx+72<=w2n(Yab tx(n2w 72)))by(apply(proj1(YeCp tx 72 ltac:(change(w2n Yz)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia)))).
exists tx,h;split;[exact Ts|split;[exact Hp|exists e;split;[lia|]]].
intros off[<-|[<-|[]]].
- exists r,e;exact(conj Sr(conj(N.le_trans _ _ _ Lo LowR)(conj REnd(conj EndR(conj(N.le_refl _)R))))).
- exists o,f;assert(L:w2n tx+72<=w2n o)by lia;exact(conj So(conj L(conj OEnd(conj EndO(conj LowO O))))).
Qed.
Theorem Yen8 {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->caller_path mark YC8 alloc(Ydg false)m ->lower<=clock m ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->exists h key,Yo m h/\Yo alloc key/\w2n h<=w2n key/\Y8F alloc tx h.
Proof.
intros FreshSite Fresh M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(Yen7 start pre m M B FreshSite Fresh)as(tx0&h&G0&Hp&Rows).
pose proof Group as(_&_&_&_&_&_&_&_&_&G&_);rewrite G0 in G;injection G as<-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx0 log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_&_&Keep).
pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof Group as(hm&_&_&Hm&_&Limit&_);unfold Yo in Hm;rewrite Hp in Hm;injection Hm as<-.
destruct(Yph(mark_bind "sender" "alloc")_ m alloc YC8(w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)ltac:(exists h;split;[exact Hp|lia])R eq_refl)as(key&Hk&Low&_).
exists h,key;split;[exact Hp|split;[exact Hk|split;[exact Low|]]].
apply(Yen6 m alloc tx0 h(YbD _ _ _ _ R));[intros a Lo Hi;apply(Keep h a Hp);lia|exact Rows].
Qed.
Import Q5D Q61 QFl Q7D.
Theorem Yen9 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->lower<=clock p ->caller_path(Yfd "price")YfS p(Ydg false)m ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->exists key h,Ya p(strlit "sender")key/\aligned 3 key/\w2n key+20<=dimword 64/\
w2n h<=w2n key/\FLOOKUP(globals p)(strlit "ts")=Some(ValWord tx) /\Y8F p tx h.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Hp&Sender&Transfer).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(Yen8 start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor Site Fresh
M(Yae _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(h&k0&H&Hk&Lh&Rows).
unfold Yo in Hk;rewrite Hp in Hk;injection Hk as<-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M(Yae _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(G&C&_).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((hh&sk&hdr&tab&_&_&_&Ord&_) &_);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit& [KeyFit _] &L&Sc&Words).
destruct G as(hp&os&fs&Top&Al&Limit&BsFit&_);unfold Yo in Top;rewrite Hp in Top;injection Top as<-.
pose proof L as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
exists key,h;split;[exact Sender|split;[exact Al|split;[exact KeyFit|split;[exact Lh|split;[exact Ts|]]]]].
apply(Yen6 alloc p tx h);[|intros a Lo Hi;apply Words;lia|exact Rows].
rewrite(YbD _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
symmetry;exact(YbD _ _ _ _(cut_path_reaches _ _ _ _ _ Head)).
Qed.
End Qb2R.
Module Q9X.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Local Abbreviation check:= (Yi guestFn_check_transaction).
Local Abbreviation acct:= (Yi guestFn_get_account).
Definition checked_account_tail:=match Y9R with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example YeAV:Y9R=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example YenA:prefix_target(Yfd "acct")[strlit "sender"]check=Some Y9R/\
arithmetic_prefix(Yfd "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YenB input ctxt s0 k s t lower key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
FLOOKUP(locals next)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Ycy bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\
forall b len a,regions b len ->YB b len a ->memory next a=memory s a.
Proof.
intros D start U P At Run Cut Sender.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct YenA as(Prefix&Pure).
destruct(YgK _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjU _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemj input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite YeAV in Sub,Seen.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[change(FLOOKUP(locals seen)(strlit "sender")=FLOOKUP(locals s)(strlit "sender"));exact(Slots _(or_introl eq_refl))|].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx KeyFit High Q Layout Scan.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
split;[exact Lm|split;[exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)|]].
intros b len a I A;change(memory mid a=memory s a).
rewrite(Keep b len a I A);change(memory seen a=memory s a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
Qed.
End Q9X.
Module Qb2S.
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
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QaaU QaaR QaP QCL Q42 Qk0 Qab Qzz Qa0 QoM QcX Qaab Qb0j Qb0l Qb0k QDQ QaZ Q4g QeA QfH Q7m Qb0m QaD5 Qb0n Qm7 Qa7k Qah Qmb Qb0o Qb0p Qcd Qb0q QXr QXq Qb0r QPU Qb0s QpB Qb0t Qb23 QaC QTA Qan.
Import Qb24 Qb25 QaH Qeo QaMY QaMb Qasp Qb26 Qqq Qb27 QaMa Qb28.
Theorem YenC {F}(s:state 64 F)tx readtab overlay key rk rs rn ri ok os on_ oi protect:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 8 readtab ->Yan s tx 16 overlay ->Ye9m s readtab rk rs rn ri key ->memory s(YbQ rn ri(n2w 8))=Word(n2w 1) ->Ye9m s overlay ok os on_ oi key ->Yem9 s key protect.
Proof.
intros Ts Read Overlay Vr Mark Vo.
destruct(Ye9n s overlay ok os on_ oi key(fun _ _=>True)Vo Logic.I)as(oks&ost&onodes&oroot&ol&ot&Over).
set(accept:=fun(n i:word 64)=>let lane:=YbQ n i(n2w 8)in
memory s lane=Word(n2w 1) \/ ~protect lane/\lane<>(tx+n2w 16)%w/\~Yem5 overlay oks ost onodes key ol lane).
destruct(Ye9n s readtab rk rs rn ri key accept Vr(or_introl Mark))as(ks&st&nodes&root&live&tag&R).
exists tx,readtab,overlay,ks,st,nodes,root,live,tag,oks,ost,onodes,oroot,ol,ot.
exact(conj Ts(conj Read(conj Overlay(conj R Over)))).
Qed.
Import Qeb Qac.
Theorem YenD {F}(s t:state 64 F)tx tab ks ns key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 8 tab ->Ye9m s tab ks(n2w 24)ns(n2w 1)key ->memory s(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1) ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->globals t=globals s/\ forall a,memory t a=memory s a.
Proof.
intros M Ts Slot View Lane Addr Run.
destruct(Ylk s t 8 "addr" tx tab key(proj1 M)Ts Slot Addr Run)as(en&fin&ret&T&K&V&En&SetRun&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite En;exact M).
assert(R:Ye9m en tab ks(n2w 24)ns(n2w 1)key)by(change(Ye9m(Yl en)tab ks(n2w 24)ns(n2w 1)key);rewrite En;exact View).
assert(Stored:memory en(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1))by(change(memory(Yl en)(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite En;exact Lane).
destruct(YcMk en fin tab key(Word(n2w 1))ret Me T K V(Ye9n en tab ks(n2w 24)ns(n2w 1)key _ R Stored)SetRun)as(G&W).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-En;exact G|].
intros a;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-En;exact(W a).
Qed.
End Qb2S.
Module Qb2T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Qb2R Qb2Q Qb25 Qasp Qb28 Qeb Qb22 Q9X Qqq Q8x Qeo Qbf QcC QbQ QaQ.
Definition YC9 {F}(s:state 64 F)tx key:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab overlay stop ks ns,Yan s tx 8 tab/\Yan s tx 16 overlay/\
Ye9m s tab ks(n2w 24)ns(n2w 1)key/\
memory s(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1) /\
w2n overlay+88<=w2n stop/\w2n stop<=w2n key/\YzE s stop overlay 20 24 Yz8.
Theorem YenE {F}(s t:state 64 F)tx key h:mapped s ->Ya s(strlit "addr")key ->aligned 3 key ->w2n key+20<=dimword 64 ->w2n h<=w2n key ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Y8F s tx h ->evaluate(Yem2,s)=(None,t) ->YC9 t tx key.
Proof.
intros M Addr Al Fit Low Ts(boundary&Top&Tables)Run.
destruct(Tables 8(or_introl eq_refl))as(tab&endr& [Dr Sr] &Rlo&Rcap&Rend&MidR&R).
destruct(Tables 16(or_intror(or_introl eq_refl)))as(overlay&endo& [Do So] &Olo&Ocap&Oend&MidO&O).
change(w2n endr<=w2n boundary)in MidR;change(w2n boundary<=w2n overlay)in MidO.
destruct(Yen5 s t tx tab endr key _ M Ts(conj Dr Sr)R ltac:(lia)Al Fit Addr Run)as(ks&ns&View&Lane&G&Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[rewrite G;exact Ts|exists tab,overlay,endo,ks,ns].
assert(Hdr:forall off,off<=64 ->Yj t tx off=Yj s tx off).
{ intros off Bound;unfold Yj;apply Keep;left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
split;[split;[rewrite D;exact Dr|rewrite Hdr by lia;exact Sr]|].
split;[split;[rewrite D;exact Do|rewrite Hdr by lia;exact So]|].
split;[exact View|split;[exact Lane|split;[exact Ocap|split;[lia|]]]].
apply(YNJ s t endo endo overlay 20 24 Yz8 O(N.le_refl _)D).
intros j J;unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt endo);lia);lia.
Qed.
End Qb2T.
Module Qb2U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Qb2R Qb2Q Qb25 Qasp Qb28 Qeb Qb22 Q9X Qqq Q8x Qeo Qbf QcC QbQ QaQ Qb2S Qb2T QDk QiQ.
Definition YenF tx key tab ks ns overlay(a:word 64):=a=(tx+n2w 8)%w \/a=(tx+n2w 16)%w \/Ye9l tab ks(n2w 24)ns(n2w 1)key a \/a=YbQ ns(n2w 1)(n2w 8) \/exists j,j<=80/\a=(overlay+n2w j)%w.
Lemma YenG {F}(s t:state 64 F)tx key:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall tab ks ns overlay,Yan s tx 8 tab ->Yan s tx 16 overlay ->Ye9m s tab ks(n2w 24)ns(n2w 1)key ->forall a,YenF tx key tab ks ns overlay a ->memory t a=memory s a) ->YC9 s tx key ->YC9 t tx key.
Proof.
intros G D E Keep(Ts&tab&overlay&stop&ks&ns&R&O&View&Lane&End&Low&Empty).
specialize(Keep tab ks ns overlay R O View).
split;[rewrite G;exact Ts|exists tab,overlay,stop,ks,ns].
destruct R as[Dr Sr];destruct O as[Do So].
split;[split;[rewrite D;exact Dr|unfold Yj;rewrite Keep by(left;reflexivity);exact Sr]|].
split;[split;[rewrite D;exact Do|unfold Yj;rewrite Keep by(right;left;reflexivity);exact So]|].
split;[apply(Ye9o s t _ _ _ _ _ _ D E);[intros a C;apply Keep;right;right;left;exact C|exact View]|].
split;[rewrite Keep by(right;right;right;left;reflexivity);exact Lane|split;[exact End|split;[exact Low|]]].
apply(YNJ s t stop stop overlay 20 24 Yz8 Empty(N.le_refl _)D).
intros j J;unfold Yj;apply Keep;right;right;right;right;exists j;auto.
Qed.
Lemma YenH {F}(s t:state 64 F)tx key:mapped s ->Ya s(strlit "addr")key ->YC9 s tx key ->evaluate(YdZ 8 "addr",s)=(None,t) ->YC9 t tx key.
Proof.
intros M A S Run;pose proof S as(Ts&tab&overlay&stop&ks&ns&R&_&V&Lane&_).
destruct(YenD s t tx tab ks ns key M Ts R V Lane A Run)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
apply(YenG s t tx key ltac:(rewrite G;reflexivity)D E);[intros;apply W|exact S].
Qed.
End Qb2U.
Module Qb2V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ.
Import QFl Qb2U Qb2T Qasp Qeo Qnt QaMY Q4Y.
Import lemmas.
Import QaH Qaw Qeo QZ Qdi QnQ Qiv Qkt QaP Qlm QdO QgZ.
Lemma YenI {F}(s:state 64 F)h item ks ns key x:YaB s h item ->Yau item=20 ->table_stride item=24 ->Ye9m s(Yx item)ks(n2w 24)ns(n2w 1)key ->Ye9l(Yx item)ks(n2w 24)ns(n2w 1)key x \/x=YbQ ns(n2w 1)(n2w 8) ->YD2 item x \/Ycz key 20 x.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&Shape)Size Str V Cell.
set(a:=table_arrays_at item)in*;set(cap:=YcX a)in*.
assert(Ix:1<=cap)by(unfold cap,YcX;lia).
assert(L:exists pos,YdI s(Yx item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (Lo&Room&Lim) &KL&KN&_&_&_&_& [_ K] & [_ N] &_).
destruct V as(_&_& [_ K'] & [_ N'] &_);rewrite K in K';injection K' as<-;rewrite N in N';injection N' as<-.
assert(Node:forall j,j<=24 ->YD2 item(YbQ(array_nodes a)(n2w 1)(n2w j))).
{ intros j J;exists(array_nodes a),((cap+1)*32);split;[right;right;left;auto|].
assert(W:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold YB;rewrite(Yri(array_nodes a) (n2w 1) (n2w j)cap ltac:(pose proof(w2n_lt(array_order a));lia)ltac:(exact Ix)ltac:(rewrite W;lia)),W.
change(w2n(n2w 1:word 64))with 1;lia. }
destruct Cell as[[(off&Off& ->)|[->|(j&J& [->| ->])]]| ->].
- left;exists(Yx item),88;split;[left;auto|].
assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
unfold YB;rewrite Yq by(pose proof(w2n_lt(array_nodes a));lia);lia.
- left;apply Node;lia.
- left;exists(array_keys a),((cap+1)*24);split;[right;left;split;[reflexivity|rewrite Str;reflexivity]|].
destruct(Yblm(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia)Ix
ltac:(pose proof(w2n_lt(array_nodes a));lia))as(_&Words).
apply Words;exists j;split;[exact J|unfold YcMd;rewrite(proj1 WORD_ADD_0);reflexivity].
- right;exists j;auto.
- left;apply Node;lia.
Qed.
Section Peers.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Definition YenJ(s:state 64 F)x:=forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp regular(old++fresh) ->exists b len,((b=tx/\len=72) \/extra b len \/exists q,List.In q fresh/\Yau q=20/\YZ q b len) /\YB b len x.
Theorem YenK(s t:state 64 F)tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->Yj s bs(record_offset YaF)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall x,YenJ s x ->memory t x=memory s x.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Slot M T K V(Fit&Covered)Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YdQ s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b&len&Own&Word).
destruct(Ybn s bs _ old YaF Block ltac:(apply in_or_app;right;left;reflexivity))as(pre&item&post& -> & ([D Field] &Size&Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Lst:(pre++item::post)++fresh=pre++item::(post++fresh))by(rewrite<-app_assoc;reflexivity).
rewrite Lst in Unique,Full.
destruct(YczR s t hp combined pre item(post++fresh)key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c&n&E&C);exists c,n;split;[left;right;exact E|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(_&_&_&_&_&_&Keep).
apply(Keep b len x);[|exact Word].
destruct Own as[R|[E|(q&Q&_&Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
apply in_or_app;right;apply in_or_app;right;exact Q.
Qed.
Lemma YenL(s:state 64 F)key tab ks ns overlay:w2n tx+72<dimword 64 ->query_owned extra key ->Yan s tx 8 tab ->Yan s tx 16 overlay ->Ye9m s tab ks(n2w 24)ns(n2w 1)key ->forall x,YenF tx key tab ks ns overlay x ->YenJ s x.
Proof.
intros Fit[_ Query] [_ Read] [_ Over]View x Cell hp old fresh H Block Tx Group.
assert(Record:forall j,j<=64 ->exists b len,
((b=tx/\len=72) \/extra b len \/exists q,In q fresh/\Yau q=20/\YZ q b len) /\
YB b len(tx+n2w j)%w).
{ intros j J;exists tx,72;split;[left;auto|].
unfold YB;rewrite Yq by lia;lia. }
destruct Cell as[->|[->|[C|[C|C]]]];[apply Record;lia|apply Record;lia| | |].
1,2:destruct(Ybn s tx _ fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& ([_ Slot] &Bytes&Stride));change(Yj s tx 8=Word(Yx item))in Slot;rewrite Read in Slot;injection Slot as EqTab;assert(I:In item fresh)by(rewrite Eq;apply in_elt);destruct(proj1 Group item(in_or_app _ _ _(or_intror I)))as(Ready&_);rewrite EqTab in View;try rewrite EqTab in C;destruct(YenI s hp item ks ns key x Ready Bytes Stride View ltac:(first[left;exact C|right;exact C]))as[(b&len&Seg&W)|Q];
[exists b,len;split;[right;right;exists item;repeat split;assumption|exact W]|destruct(Query x Q)as(b&len&E&W);exists b,len;split;[right;left;exact E|exact W]].
destruct C as(j&J& ->).
destruct(Ybn s tx _ fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& ([_ Slot] &Bytes&Stride)).
change(Yj s tx 16=Word(Yx item))in Slot;rewrite Over in Slot;injection Slot as ->.
assert(I:In item fresh)by(rewrite Eq;apply in_elt).
assert(Seg:YZ item(Yx item)88)by(left;auto).
destruct(proj1 Group item(in_or_app _ _ _(or_intror I)))as(Ready&_).
destruct(Yde s hp item _ _ Ready Seg)as(_&Bound).
exists(Yx item),88;split;[right;right;exists item;repeat split;assumption|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YenM(s t:state 64 F)key ret:Ycy bs pl rows count bo arr tx log buf extra s ->mapped s ->Ya s(strlit "addr")key ->query_owned extra key ->YC9 s tx key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YC9 t tx key.
Proof.
intros L M A Q S Run.
pose proof L as((hp&old&fresh&Ptr&Al&Limit&BsFit&TxFit&Bs&Ts&Block&_) &_).
destruct(Ybn s bs _ old YaF Block ltac:(apply in_or_app;right;left;reflexivity))as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&v&addr&Entry&Exit&Bind&T&K&V&Body).
unfold Ya in A,Bind;rewrite A in Bind;injection Bind as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Le:Ycy bs pl rows count bo arr tx log buf extra en)by(change(Ycy bs pl rows count bo arr tx log buf extra(Yl en));rewrite Entry;exact L).
assert(Fe:Yj en bs 72=Word(Yx item))by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
refine(YenG s t tx key _ D E _ S).
- change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(YoX en fin hp v Me Pe Al Limit Body));right;left;reflexivity.
- intros tab ks ns overlay R O View x Cell.
change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
apply(YenK en fin(Yx item)key(n2w 1)v Le Fe Me T K V Q Body).
change(YenJ(Yl en)x);rewrite Entry.
apply(YenL(Yl s)key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell).
Qed.
End Peers.
End Qb2V.
Module Qb2W.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qjs QdW QauC Qhz QbP Qig Qtx.
Import QPO QgF QmQ Qa3.
Import QHm QgJ Qau5 Qob Qvj QavE Q0O QLV Qbb Qvb QFo.
Import panLang.
Import QT Qeb QnK Qb3.
Local Abbreviation body:=(Yi guestFn_get_code).
Import Q2O QTe Qb2L QcQ Qb2V Qb2U Qb2T Qf6 QnQ Qcj QoX Qd4 QaW Qb2S Qb28 Qasp Qb2Q QcC Qly Qw0 Qdi QdO Qlm QazC Qkt Qeo Qaw QgZ QaMY Q4Y.
Definition YenN {F}(s:state 64 F)tx key:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab ks ns,Yan s tx 8 tab/\Ye9m s tab ks(n2w 24)ns(n2w 1)key/\
memory s(YbQ ns(n2w 1)(n2w 8))=Word(n2w 1).
Definition Y4n {F}(s:state 64 F)tx key:=YenN s tx key/\exists tab ks ns,Yan s tx 16 tab/\Ye9m s tab ks(n2w 24)ns(n2w 1)key.
Lemma YenO {F}(s:state 64 F)tx key protect:Y4n s tx key ->Yem9 s key protect.
Proof.
intros((Ts&r&ks&ns&Sr&V&Lane) &o&ok&onode&So&O).
exact(YenC s tx r o key ks(n2w 24)ns(n2w 1)ok(n2w 24)onode(n2w 1)protect Ts Sr So V Lane O).
Qed.
Section Overlay.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row:= (Build_record_table 16 20 24 32).
Lemma YenP(s t:state 64 F)tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->Yj s tx 16=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall readtab ks ns,Yan s tx 8 readtab ->Ye9m s readtab ks(n2w 24)ns(n2w 1)key ->
(forall x,Ye9l readtab ks(n2w 24)ns(n2w 1)key x \/x=YbQ ns(n2w 1)(n2w 8) ->memory t x=memory s x) /\(forall off,off<=64 ->Yj t tx off=Yj s tx off).
Proof.
intros L;pose proof(proj1 L)as Active;destruct L as((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart).
intros Slot M T K V(Fit&Covered)Run readtab ks ns Read View.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YdQ s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
set(readrow:=Build_record_table 8 20 24 32).
destruct(Ybn s tx _ fresh readrow Tx(or_introl eq_refl))as(xs&q&ys&ReadList& ([_ ReadSlot] &Bytes&Stride)).
change(Yj s tx 8=Word(Yx q))in ReadSlot;rewrite(proj2 Read)in ReadSlot;injection ReadSlot as EqRead.
assert(Iq:In q fresh)by(rewrite ReadList;apply in_elt).
destruct(proj1 Group q(in_or_app _ _ _(or_intror Iq)))as(Ready&_).
assert(Diff:readtab<>tab).
{ apply(Yebr s bs pl rows count bo arr tx log builder 0%nat 1%nat readrow row readtab tab
Active eq_refl eq_refl ltac:(discriminate) (proj2 Read)Slot). }
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fresh row Tx Member)as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yj s tx 16=Word(Yx item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(YczR s t hp combined(old++pre)item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c&n&E&C);exists c,n;split;[left;right;exact E|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(_&_&_&_&_&_&Keep).
split.
- intros x Cell;rewrite EqRead in View;try rewrite EqRead in Cell.
destruct(YenI s hp q ks ns key x Ready Bytes Stride View Cell)as[(b&len&Seg&W)|Q].
+apply(Keep b len x);[right;exists q;split;[|exact Seg]|exact W].
rewrite Eq in Iq;apply in_app_or in Iq as[Aq|[Same|Bq]].
*apply in_or_app;left;apply in_or_app;right;exact Aq.
*subst q;congruence.
*apply in_or_app;right;exact Bq.
+destruct(Covered x Q)as(b&len&E&W);apply(Keep b len x);[left;right;exact E|exact W].
- intros j J;unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YenQ(s t:state 64 F)tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->YC9 s tx key ->aligned 3 key ->Yj s tx 16=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y4n t tx key.
Proof.
intros Group(Ts&readtab&overlay&top&rk&rn&Read&Over&View&Lane&EndO&Low&O)KeyAlign Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as<-.
destruct(O)as(ks&ns&ord&half&Layout&Head&Empty&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*;pose proof(proj1 Q)as Fit.
pose proof Layout as((Lo&NR&Lim) &Base&KN&_).
assert(Out:forall j,j<20 ->Y1U tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,YzB by lia.
apply aligned_w2n in KeyAlign;change(w2n key mod 8=0)in KeyAlign;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite YzB by(pose proof(w2n_lt ns);unfold cap in*;lia);unfold cap in*;lia. }
destruct(Yen4 s t tab(n2w 1)24 ks ns ord(n2w 0)cap(Word value)key ret
M T K V ltac:(discriminate)Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Layout Out Fit(or_introl Sep)Run)as(Ov&Value).
destruct(YenP s t tab key value ret Group Slot M T K V Q Run readtab rk rn Read View)as(Keep&Header).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
pose proof Group as((hp&old&fresh&Ptr&A&Limit&_) &_).
destruct(YoX s t hp ret M Ptr A Limit Run)as(Globals&_).
split.
- split;[rewrite Globals by(right;left;reflexivity);exact Ts|exists readtab,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(Ye9o s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ks,ns;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|exact Ov].
Qed.
End Overlay.
End Qb2W.
Module Qb2X.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qjs QdW QauC Qhz QbP Qig Qtx.
Import QPO QgF QmQ Qa3.
Import QHm QgJ Qau5 Qob Qvj QavE Q0O QLV Qbb Qvb QFo.
Import panLang.
Import QT Qeb QnK Qb3.
Local Abbreviation body:=(Yi guestFn_get_code).
Import Q2O QTe Qb2L QcQ Qb2V Qb2U Qb2T Qf6 QnQ Qcj QoX Qd4 QaW Qb2S Qb28 Qasp Qb2Q QcC Qly Qw0 Qdi QdO Qlm QazC Qkt Qeo Qaw QgZ QaMY Q4Y Qb2W QaMa Qnt QRc QaD.
Section Carry.
Context {F:Type}(bs pl rows count bo arr tx log buf key:word 64).
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation solo:= (YmS(fun _ _=>False)key).
Local Abbreviation peer:= (YenJ bs pl rows count bo arr tx log buf solo(F:=F)).
Lemma YenR(s:state 64 F)j:w2n tx+72<dimword 64 ->j<=64 ->peer s(tx+n2w j)%w.
Proof.
intros Fit J hp old fresh Ptr Bl Tr Gr;exists tx,72;split;[left;auto|].
unfold YB;rewrite Yq by lia;lia.
Qed.
Lemma YenS(s:state 64 F)off tab ks ns x:In(Build_record_table off 20 24 32)tx_rows ->Yan s tx off tab ->Ye9m s tab ks(n2w 24)ns(n2w 1)key ->query_owned solo key ->Ye9l tab ks(n2w 24)ns(n2w 1)key x \/x=YbQ ns(n2w 1)(n2w 8) ->peer s x.
Proof.
intros Member[_ Slot]View[_ Query]C hp old fresh Ptr Bl Tr Gr.
destruct(Ybn s tx _ fresh _ Tr Member)as(xs&q&ys&Eq& ([_ Field] &Bytes&Stride)).
change(Yj s tx off=Word(Yx q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In q fresh)by(rewrite Eq;apply in_elt).
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&_).
rewrite Addr in View,C.
destruct(YenI s hp q ks ns key x Ready Bytes Stride View C)as[(b&len&Seg&W)|Q].
- exists b,len;split;[right;right;exists q;auto|exact W].
- destruct(Query x Q)as(b&len&E&W);exists b,len;split;[right;left;exact E|exact W].
Qed.
Lemma YenT(s t:state 64 F):w2n tx+72<dimword 64 ->query_owned solo key ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,peer s x ->memory t x=memory s x) ->Y4n s tx key ->Y4n t tx key.
Proof.
intros Fit Q G D E Keep((Ts&r&rk&rn& [Dr Sr] &Vr&Lane) &o&ok&onode& [Do So] &Vo).
assert(Frame:forall j tab ks ns,In(Build_record_table j 20 24 32)tx_rows ->j<=64 ->Yan s tx j tab ->Ye9m s tab ks(n2w 24)ns(n2w 1)key ->Yan t tx j tab/\
Ye9m t tab ks(n2w 24)ns(n2w 1)key/\
memory t(YbQ ns(n2w 1)(n2w 8))=memory s(YbQ ns(n2w 1)(n2w 8))).
{ intros j tab ks ns Member J Slot View.
pose proof(YenS s j tab ks ns)as Geo.
split;[split;[rewrite D;exact(proj1 Slot)|unfold Yj;rewrite Keep by(apply YenR;assumption);exact(proj2 Slot)]|].
split;[apply(Ye9o s t _ _ _ _ _ _ D E);[intros x C;apply Keep;apply(Geo x Member Slot View Q(or_introl C))|exact View]|].
apply Keep;apply(Geo _ Member Slot View Q(or_intror eq_refl)). }
destruct(Frame 8 r rk rn(or_introl eq_refl)ltac:(lia) (conj Dr Sr)Vr)as(Sr' &Vr' &L).
destruct(Frame 16 o ok onode(or_intror(or_introl eq_refl))ltac:(lia) (conj Do So)Vo)as(So' &Vo' &_).
split;[split;[rewrite G;exact Ts|exists r,rk,rn;split;[exact Sr'|split;[exact Vr'|congruence]]]|exists o,ok,onode;auto].
Qed.
Theorem YenU(s:state 64 F)(extra:word 64->N->Prop)hp:Ycy bs pl rows count bo arr tx log buf extra s ->Yo s hp ->extra key 24 ->w2n log+YJ<=w2n tx ->w2n tx<=w2n key ->forall x,peer s x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YJ).
Proof.
intros((h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Hp Own Before After x Geo.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(Geo hp old fresh Hp Bl Tr Gr)as(b&len&Owner&Lo&End).
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Yde s hp q b len Ready Seg)as(_&Bound).
assert(Away:YV log YJ b len).
{ apply Sep;[left;unfold Ybq;right;right;right;left;right;auto|exact Seg]. }
unfold YV in Away;lia.
Qed.
End Carry.
End Qb2X.
Module Qb2Y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qjs QdW QauC Qhz QbP Qig Qtx.
Import QPO QgF QmQ Qa3.
Import QHm QgJ Qau5 Qob Qvj QavE Q0O QLV Qbb Qvb QFo.
Import panLang.
Import QT Qeb QnK Qb3.
Local Abbreviation body:=(Yi guestFn_get_code).
Import Q2O QTe Qb2L QcQ Qb2V Qb2U Qb2T Qf6 QnQ Qcj QoX Qd4 QaW Qb2S Qb28 Qasp Qb2Q QcC Qly Qw0 Qdi QdO Qlm QazC Qkt Qeo Qaw QgZ QaMY Q4Y Qb2W QaMa Qnt QRc QaD Qb2X.
Definition YenV {F}(live:bool)(s:state 64 F)tx key:=if live then Y4n s tx key else YC9 s tx key.
Lemma YenW {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra hp key live:Ycy bs pl rows count bo arr tx log buf extra s ->Yo s hp ->extra key 24 ->aligned 3 key ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YenV live s tx key ->YenV live t tx key.
Proof.
intros((h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Hp Own Al G D E Keep Phase.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
set(solo:=YmS(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply YejJ;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,YenJ bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b&len&Owner&Lo&End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(Yde s hp q b len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia. }
destruct live.
- exact(YenT bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(YenG s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(YenL bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End Qb2Y.
Module Qb2Z.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qjs QdW QauC Qhz QbP Qig Qtx.
Import QPO QgF QmQ Qa3.
Import QHm QgJ Qau5 Qob Qvj QavE Q0O QLV Qbb Qvb QFo.
Import panLang.
Import QT Qeb QnK Qb3.
Local Abbreviation body:=(Yi guestFn_get_code).
Import Q2O QTe Qb2L QcQ Qb2V Qb2U Qb2T Qf6 QnQ Qcj QoX Qd4 QaW Qb2S Qb28 Qasp Qb2Q QcC Qly Qw0 Qdi QdO Qlm QazC Qkt Qeo Qaw QgZ QaMY Q4Y Qb2W QaMa Qnt QRc QaD Qb2X Qb2Y.
Lemma YenX {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:Ycy bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory t x=memory s x) ->YenV live s tx key ->YenV live t tx key.
Proof.
intros((h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=YmS(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply YejJ;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,YenJ bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b&len&Owner&Lo&End);apply(Keep hp Hp).
2:{ destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(Yde s hp q b len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia. }
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Yde s hp q b len Ready Seg)as(B&Top).
assert(Prefix:YV(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold Ybq;right;right;right;right;right;auto|exact Seg]. }
unfold YV in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
destruct live.
- exact(YenT bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(YenG s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(YenL bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End Qb2Z.
Module Qb2a.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QaN Qcf Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM QaeN QQ8 Qlk QRb QagL QnD Qbp Qa4 QqZ QcP Qcl QfY QagK QbE QbB QAm Qax.
Local Abbreviation body:=(before_mark Ym6(Ydg false)).
Import Qb0u Qml Q5i Q6Z Qau Qah9 QPL QwB QF5 QaUv Qaa QpH Q4M Qb0v Qb0f Qb0h Q2B Qb0i Qb0e QagN QCE QG Qca Qzj QaU QGR Qon Qag QaK Q4k Qbg Q6z Q8h QiB QA0 Qbu Qw1.
Local Abbreviation body_aa:=(before_mark Yegx(Ydg false)).
Import QuX QdK QiA.
Definition YenY:=Eval vm_compute in fwd_iter 16[strlit "calculate_blob_gas_price"].
Definition YenZ f:=memb f YenY.
End Qb2a.
Module Qb2b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Qb2a QuX Q2B QcO Qbi Qkh QaT Qsh Qa7 QrH Qag QbT Qany QAR.
Local Abbreviation body:=(YrI).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Local Example keep_names:Yege YenZ names body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_admission_price input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->w2n bs<=floor ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\
forall a,w2n bs<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(Ycsh input ctxt s0 k st D Visit)as(owner&ws&B&W&Space).
pose proof Layout as(Group&_).
pose proof Group as(h&_&_&H&A&Limit&_&_&Bs&_).
rewrite(proj2(Yal _ _(proj1 Qsh.block_pointer_after_init)_ _ _ _ Cs(proj2 Qsh.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as<-.
assert(Ws:FLOOKUP(globals s)Yhy=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ workspace_table_checked Yeo st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)by(intros a Above;exact(YeR2 start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold Yege in Ok;rewrite List.forallb_forall in Ok;specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yar _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:Yo t h)by(unfold Yo;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Grp:Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yd4u s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))Dom Byte(fun a L _=>High a L)). }
split;[exact(YZ0 s t bs pl rows n bo arr tx log buf extra h h Layout Grp H Ht(N.le_refl _)Dom Byte(fun a L _=>High a L))|].
split;[|exact High].
exact(scan_catalog_above_block s t bs pl rows n bo arr tx log buf cell dir floor h h Ms Group Scan Floor H Ht A ltac:(lia)Dom Byte(fun a L _=>High a L)(fun nm I=>Names nm(or_intror I))).
Qed.
End Qb2b.
Module Qb2c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YOF allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_admission_suffix_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):let pair:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yas out(Yi guestFn_get_code)u ->mapped u ->Ycy bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yi guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YB b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory v a=memory u a) ->watch v) ->
(forall u v r,reached checked_account_tail s YrI u ->evaluate(YrI,u)=(Some(panSem.Return r),v) ->Ycy bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros pair D start Out Site Floor Cell Buf Early End Own DataWatch CodeWatch PriceWatch Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(Ycy bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(DataWatch u v(f_equal(@memory _ _)Fr)W)]. }
assert(Calls:YlF checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yi guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code_regions input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Cell Buf Early End Own L Scan Exec)as(Lz&Cz&Words);exact(conj Lz(conj Cz(CodeWatch en z val Inner Me L W Exec Words))).
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrI,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);exact(conj Lz(conj Cz(PriceWatch en z val Seen Exec L Keep W))).
- rewrite Cu in Look;pose proof(YbV 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);exact(conj Lz(conj Cz(DataWatch en z(f_equal fst Data)W))). }
apply(Frame(Yl t)t eq_refl).
refine(Y2V _ s pair(proj1 Ms)YOF allowed Calls _ _ checked_tail s t _(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply Ydti;exact(YcsU checked_account_tail s pair p Sp).
Qed.
Theorem ordinary_admission_suffix_words input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->Ycy bs pl rows n bo arr tx log buf regions t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\
forall b len a,regions b len ->YB b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Cell Buf Early End Own Run L C.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YB b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory v a=memory s a).
apply(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A(or_intror Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Words W b len a O A Lo Hi.
rewrite(Words a Lo);exact(W b len a O A Lo Hi).
- exact Run.
- exact(conj L(conj C(fun _ _ _ _ _ _ _=>eq_refl))).
Qed.
Theorem ordinary_admission_suffix_calls(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yas out(Yi guestFn_get_code)u ->mapped u ->Ycy bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yi guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v r,reached checked_account_tail s YrI u ->evaluate(YrI,u)=(Some(panSem.Return r),v) ->Ycy bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Init.
refine(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End _ DataWatch _ PriceWatch Run Init).
- intro Low;left;split;[apply QgJ.active_key_region|exact Low].
- intros u v r R Mu L W Exec _;exact(CodeWatch u v r R Mu L W Exec).
Qed.
Theorem ordinary_admission_suffix_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yas out(Yi guestFn_get_code)u ->mapped u ->Ycy bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yi guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v,Ycy bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Initial.
exact(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key
D Out Site Floor Cell Buf Early End DataWatch CodeWatch(fun u v r _ _ L Keep W=>PriceWatch u v L Keep W)Run Initial).
Qed.
End Qb2c.
Module Q9D.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5.
Local Abbreviation check:= (Yi guestFn_check_transaction).
Local Example check_decl:FLOOKUP Yh(strlit "check_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(check,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yena {F}(s:state 64 F)vs pc ls rt:code s=Yh ->extra.OPT_MMAP(eval s)YaeK=Some vs ->lookup_code(code s)(strlit "check_transaction")vs=Some(pc,(ls,rt)) ->FLOOKUP ls(strlit "sender")=FLOOKUP(locals s)(strlit "sender").
Proof.
intros Code;unfold YaeK;cbn[extra.OPT_MMAP eval loc].
destruct(FLOOKUP(locals s)(strlit "tx"))as[x|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "sender"))as[y|];[|discriminate].
intros[= <-]Look;unfold lookup_code in Look;rewrite Code,check_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate];reflexivity.
Qed.
Theorem Yenb input ctxt s0 k out p e lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YfS p ->caller_path YeE Yeb e YfS p ->lower<=clock e ->exists bound en z value,child_run YfS p YsR bound/\
caller_path YeE Yeb e YsR bound/\
reached Yas out check en/\evaluate(check,en)=(Some(panSem.Return value),z) /\lower<=clock z/\
Yl en=Yl p/\Yl bound=Yl z/\
FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender") /\
FLOOKUP(locals bound)(strlit "sender")=FLOOKUP(locals p)(strlit "sender").
Proof.
intros D start Out Site Path Cut.
destruct(YPw YeE Yeb e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsR eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yh)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yaj p _ _ _ _ _ _ _ _ C check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(Yena p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
eexists;exists en,z,value;exact(conj Edge(conj Tail(conj Here(conj Run(conj(N.le_trans _ _ _ Cut Time)(conj eq_refl(conj eq_refl(conj Slot eq_refl)))))))).
Qed.
End Q9D.
Module Qb2d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qag QT Qjg Qii Qa7.
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Import QHm QTe QavA.
Theorem ordinary_optional_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr storage rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ tx storage s ->YhJ tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycy bs pl rows n bo arr tx log buf extra(F:=HostMemory.HostMemory)).
set(Scan:=fun u=>withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell directory floor(F:=HostMemory.HostMemory)).
refine(proj2(proj2(owned_catalog_optional_observer extra(fun u=>Layout u/\Scan u/\YhJ tx storage u)_ _ _ s t addr rv Ms(conj L(conj C Empty))Q Addr _ Run))).
- intros u v Frame(Lu&Cu&E);split;[change(Layout(Yl v));rewrite Frame;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(YhJ tx storage(Yl v));rewrite Frame;exact E.
- intros u v a Mu(Lu&Cu&E)Qu A Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a Mu Lu Cu A Qu Mark)as(Lv&Cv&_).
exact(conj Lv(conj Cv(Yemv bs pl rows n bo arr tx log buf storage extra u v a Mu Lu A Qu Mark E))).
- intros u v a r Mu(Lu&Cu&E)Qu A Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a r Mu Lu Cu A Qu Mark)as(Lv&Cv&_).
exact(conj Lv(conj Cv(Yemu bs pl rows n bo arr tx log buf storage extra u v a r Mu Lu A Qu Mark E))).
- intros u v r Here(Lu&Cu&E)Body Time.
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehF Here));exact Nib. }
pose proof(Yn _ _ _ _ _ _ At Here)as Full.
destruct(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D Full Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&_).
split;[exact Lv|split;[exact Cv|]].
pose proof Lu as((h&_&_&Hp&_&High&_) &_).
apply(Yemt bs pl rows n bo arr tx log buf storage extra u v h Lu Hp Low Above E).
intros x Lo End;apply(YjW u v x r(YP _ _(proj1 M)_ _ Full));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v h nib x lower r D Full Hp High End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End Qb2d.
Module Qb2e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import extra.
Import panLang.
Import QHm Qtx Qqq Qfc Qbo QD1 Qav QT QgG QaB QbT QbJ.
Local Abbreviation account:= (Yi guestFn_get_account).
Import Q8x QTe Qb2d QbB.
Theorem ordinary_account_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr storage rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ tx storage s ->YhJ tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycy(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yv1 in Run,At.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(ordinary_optional_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr storage v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time Low Above Empty)as Ez.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time)as(Lz&Cz&_).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
change(YhJ tx storage(Yl t));rewrite Result;change(YhJ tx storage mid).
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Ez].
assert(E:reached QG.entry_call start Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
exact(Yemt bs pl rows n bo arr tx log buf storage extra b mid hp Lb Ptr Low Above Ez(fun a _ H=>Keep a H)).
Qed.
End Qb2e.
Module Qb2f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QuU.
Local Abbreviation mark:=(Yfd "acct").
Definition second_account_site:=match first_before mark YeE YsR with Some q=>q|None=>Skip end.
Definition Ypl:=match second_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example shape_checks:first_before mark YeE YsR=Some second_account_site/\
arithmetic_prefix mark YsR=true/\spine_slot mark(strlit "sender")YsR=true/\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Ypl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb2e QTe QcQ.
Theorem Yenc input ctxt s0 k out p e lower key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YsR p ->caller_path YeE Yeb e YsR p ->lower<=clock e ->Ya p(strlit "sender")key ->exists bound,reached YsR p Ypl bound/\
caller_path YeE Yeb e Ypl bound/\
Ya bound(strlit "sender")key/\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Ycy bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\
(forall b len a,regions b len ->YB b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ tx storage p ->YhJ tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(YwK mark YeE _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YPw YeE Yeb e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypl eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yi guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEv input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+intros storage Below Above Empty.
assert(Ee:YhJ tx storage en).
{ change(YhJ tx storage s);unfold YhJ,Yd7,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End Qb2f.
Module Qb2g.
Import alignment.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc QFg Qb20 Qb29 Qb28 Qjn Qb2G Qb1y Qae Qaq Qb2I Q4k Qb0h QiB Qbg Qa4 Qb0w QCE QN3 QaN Qbp Qbc Qb1z Qau Qai QFl QRc Qb2Y Qb2Z Qb2W Qb2K QvJ QSq Qb2T Qb2f Qag Qkg.
Example environment_sender_slots:spine_slot YeE(strlit "sender")Ypl=true/\
spine_slot Ylp(strlit "sender")Yeb=true/\
keeps_key(strlit "ts")YAa Yeb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yend {F}(start e a u:state 64 F)bs pl rows count bo arr tx log buf key(mv:word 64)extra:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->reached YjI a YOB u ->
(forall h,Yo e h ->w2n h<=w2n mv) ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->Ycy bs pl rows count bo arr tx log buf extra e ->extra key 24 ->aligned 3 key ->w2n YG<=w2n bs ->w2n bs<=w2n key ->Ya e(strlit "sender")key ->Y4n e tx key ->Ya u(strlit "sender")key/\Y4n u tx key.
Proof.
intros M B At Path Site Bound Sender Keep Layout Own Al Floor Key Name Present.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ R Site)as All.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(path_mapped _ _ _ _ Me All)as Mu.
destruct environment_sender_slots as(_&Slot&Ts).
split;[unfold Ya;rewrite Sender,(YxA _ _ _ _ _ _ Path Slot);exact Name|].
apply(YenX e u bs pl rows count bo arr tx log buf extra key true Layout Own Al Key);[| | | |exact Present].
- exact(proj2(Yal _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me)Ts All)).
- rewrite(proj2 Mu);exact(eq_sym(proj2 Me)).
- exact(Qbg.reached_byte_order _ _ _ _ All).
- intros h H x Above Below.
pose proof Layout as((hp&old&fresh&Ptr&_&Lim&_) &_).
unfold Yo in Ptr;pose proof H as H';unfold Yo in H';rewrite H' in Ptr;injection Ptr as<-.
rewrite(Keep x ltac:(change(w2n YG)with 2701132496 in Floor;lia)ltac:(pose proof(Bound h H);lia)).
exact(Yemh e a h _ _ x Me H Lim(Yelw start e M B At)Path ltac:(lia)Below).
Qed.
End Qb2g.
Module Qb2h.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax QaX Qbw Qbj Qao Qjn Qb0w Qb0v QvJ.
Section Route.
Variable mark:prog 64->bool.
Variable allowed:funname->bool.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Fixpoint binding_route_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],DecCall _ _ f _ q=>mark p&&allowed f&&excludes_site mark allowed q|seq_first::r,Seq a b=>negb(mark p) &&excludes_site mark allowed b&&binding_route_check r a|seq_second::r,Seq a b=>negb(mark p) &&excludes_site mark allowed a&&binding_route_check r b|declaration_tail::r,Dec _ _ _ b=>negb(mark p) &&binding_route_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(mark p) &&allowed f&&binding_route_check r b|_,_=>false end.
Theorem Yene {F} ds:forall p(s w:state 64 F)q,binding_route_check ds p=true ->code s=Yh ->reached p s q w ->mark q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[binding_route_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(Yfi _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaU _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(Yfi _ _ _ _ C Step)as Ct.
destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaU _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
End Route.
Definition Yenf:=binding_tail::List.repeat seq_second 7.
Example address_table_check:forallb(YaG Yegw YAa)(functions guestAst)=true/\
binding_route_check Yegw YAa Yenf YjI=true/\Yegw YtD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yeng {F}(a sn:state 64 F):code a=Yh ->reached YjI a YtD sn ->follows_route Yenf YjI a YtD sn.
Proof.
destruct address_table_check as(Closed&Path&Mark);intros C R.
exact(Yene _ _ Closed _ _ _ _ _ Path C R Mark).
Qed.
End Qb2h.
Module Qb2i.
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
Import QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa.
Definition Yenh key(p:prog 64):option(word 64*exp 64):=match p with|Store(Op asm.Add[Var Local k;Const off])rhs=>if decide(k=key)then Some(off,rhs)else None|_=>None end.
Lemma Yeni key p off rhs:Yenh key p=Some(off,rhs) ->p=Store(increment key off)rhs.
Proof.
destruct p;try discriminate;intros Found;unfold Yenh in Found.
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v eqn:? in Found;try discriminate end;try(destruct(decide _)as[->|]in Found;[|discriminate]);injection Found as<- <-;unfold increment;congruence.
Qed.
Fixpoint record_store_prefix(n:nat)(key:mlstring)(bytes:N)(mark:prog 64->bool)(p:prog 64):option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>if mark p then None else match Yenh key put with Some(off,_)=>if w2n off<?bytes then record_store_prefix rest key bytes mark tail else None|None=>None end|_=>None end end.
Theorem Yenj {F} n key bytes mark p tail:record_store_prefix n key bytes mark p=Some tail ->forall(s cut:state 64 F)base a,mapped s ->Ya s key base ->w2n a<w2n base ->w2n base+bytes<dimword 64 ->evaluate(before_mark mark p,s)=(None,cut) ->exists u,reached p s tail u/\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s/\globals u=globals s/\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[record_store_prefix];intros Found s cut base a M K Low Fit Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yenh key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya3 _ _ _ _ Run)as(mid&Put&Rest).
pose proof(Yeni _ _ _ _ Id)as ->.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yq;lia).
destruct(Yelc _ _ _ _ _ a None M(Ybe s _ _ w K)ltac:(rewrite D;lia)Put)as(L&G&W).
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
destruct(IH _ Found mid cut base a(YQ _ _ _ _ Put M)Km Low Fit Rest)as(u&Site&E&Lu&Gu&Wu).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
End Qb2i.
Module Qb2j.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qc6 Qgg Qbd QY QT QvC QQ Qab QJ Qoy QaI Qav4 QN Qaq QgH QaA QU Qiv Qbh Qas QaQ Qae Qa3 Qfh QaW Qad.
Open Scope N_scope.
Import Qcp QeQ Qxx QiV Qau QjS.
Import panProps.
Local Opaque evaluate Yh.
Import panLang.
Import SourceSemantics.
Import Qav Qaj QG Qaf Qaa QvS Qc8 Qch Quk Qam Qdg QaX Qbw QbG Qaw.
Local Opaque guestAst.
Local Definition fields(p:prog 64):=match p with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
End Qb2j.
Module Qb2k.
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
Import QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QN3 QaN.
Theorem Yenk {F} early late p q:first_before early late p=Some q ->forall(s t:state 64 F),evaluate(before_mark late p,s)=(None,t) ->exists u last,caller_path early q u p s/\evaluate(before_mark late q,u)=(None,last) /\memory t=memory last/\clock t=clock last.
Proof.
induction p;intros Found st0 t Run;cbn[first_before]in Found;match type of Found with context[if ?v then _ else _]=>destruct v eqn:Here in Found end;try solve[injection Found as<-;exists st0,t;split;[apply at_mark;exact Here|auto]].
all:match type of Found with context[if ?v then _ else _]=>destruct v eqn:Late in Found end;try discriminate Found.
all:cbn[before_mark]in Run;rewrite Late in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
- destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(before_mark late p,_))as[r z]eqn:Tail;injection Run as -> <-.
destruct(IHp Found _ _ Tail)as(u&last&Path&End&M&T).
exists u,last;split;[eapply after_dec;eassumption|auto].
- rewrite fix_clock_evaluate in Run;destruct(evaluate(p1,st0))as[[r|]z]eqn:A;[discriminate Run|].
destruct(IHp2 Found _ _ Run)as(u&last&Path&End&M&T).
exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock st0=?0)eqn:C;[discriminate Run|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(pc,_))as[[r|]mid]eqn:R;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
match type of Run with context[evaluate(before_mark late p,?st)]=>destruct(evaluate(before_mark late p,st))as[o z]eqn:Tail end.
injection Run as -> <-;destruct(IHp Found _ _ Tail)as(u&last&Path&End&M&T).
exists u,last;split;[eapply after_bind;[exact Here|exists vs;auto|exact R|exact X|exact Y|exact Path]|auto].
all:repeat split;assumption.
Qed.
End Qb2k.
Module Qb2l.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N Q6p QaGF QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc Qcf QaGC Qcd QGs Q7O Q8T Q9a Qa0 Qxx Qb2i.
Definition Yenl:=match YYW with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qb2l.
Module Qb2m.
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
Import QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa QbE QaL Qb2i QaX Qbw.
Theorem Yenm {F} n key bytes mark p tail:record_store_prefix n key bytes mark p=Some tail ->forall(s u:state 64 F)base,follows_route(List.repeat seq_second n)p s tail u ->mapped s ->Ya s key base ->w2n base+bytes<dimword 64 ->locals u=locals s/\globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
revert p;induction n as[|n IH];intros p;cbn[record_store_prefix];intros Found s u base Path M K Fit.
- destruct Path as(_& ->);auto.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yenh key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
destruct Path as(q&mid& [= <-] &Edge&Tail).
apply seq_child_cases in Edge as[(Eq& ->)|(Eq&Put)];[exact(IH _ Found s u base Tail M K Fit)|].
pose proof(Yeni _ _ _ _ Id)as Shape;subst p1.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yq;lia).
destruct(Ybl _ _ _ _ Put)as(Loc&Glob).
assert(Km:Ya mid key base)by(unfold Ya;rewrite Loc;exact K).
destruct(IH _ Found mid u base Tail(YQ _ _ _ _ Put M)Km Fit)as(L&G&Dom&Byte&Older).
destruct(evaluate_invariants _ _ _ _ Put)as(D0&_&B0&_).
split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]].
intros cell Low;rewrite Older by exact Low.
exact(proj2(proj2(Yelc _ _ _ _ _ cell None M(Ybe s _ _ w K)ltac:(rewrite D;lia)Put))).
Qed.
Import SourceSemantics.
Import Qb2j Qb2l Qdg Qae Qap Qad Qau Qcp QeQ Qa3 Qbh QaI Qas Qaq Qch Qaj Qab.
End Qb2m.
Module Qb2n.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qjn QaX QafC Qb1q QY QZ Qaf QJ QQ Qaj Qa4 Qae Qao QU QcX Qb0w.
Open Scope N_scope.
Local Definition not_store(p:prog 64):=match p with Store _ _=>false|_=>true end.
Local Lemma Yenn {F}(l:list(N*exp 64))k ds(s t:state 64 F)target mv cell:not_store k=true ->mapped s ->Ya s(strlit "m")mv ->
(forall off e,List.In(off,e)l ->w2n cell<w2n mv+off<dimword 64) ->follows_route(List.repeat seq_second(List.length l)++ds)(seq_stores l k)s target t ->exists u,mapped u/\locals u=locals s/\memory u cell=memory s cell/\follows_route ds k u target t.
Proof.
revert s;induction l as[|[o e]l IH];intros s K M Msg Bounds Path.
- exists s;auto.
- cbn[List.length List.repeat List.app seq_stores]in Path.
assert(Diff:Y3C o e<>seq_stores l k).
{ destruct l as[|[j val]l];cbn[seq_stores];[intros<-;discriminate K|discriminate]. }
destruct(route_after_seq _ _ _ _ _ _ Path Diff)as(mid&Put&Rest).
destruct(Bounds o e(or_introl eq_refl))as(Lo&Hi).
destruct(Yelc _ _ _ _ _ cell None M(Ybe s _ _(n2w o)Msg)ltac:(rewrite Yxq by exact Hi;exact Lo)Put)as(L&G&Word).
destruct(IH mid K(YQ _ _ _ _ Put M)ltac:(unfold Ya;rewrite L;exact Msg)
(fun off rhs In=>Bounds off rhs(or_intror In))Rest)as(u&Mu&Loc&Keep&End).
exists u;split;[exact Mu|split;[congruence|split;[congruence|exact End]]].
Qed.
Local Definition Yeno:=List.firstn 3 YelN.
Local Definition Yenp:=List.skipn 4 YelN.
Local Definition after_target:=seq_stores Yenp YtD.
Local Definition Yenq:=Y3C 24(YKF 152).
Local Example YcvY:YZV=seq_stores Yeno(Seq Yenq after_target).
Proof. vm_compute;reflexivity. Qed.
Theorem Yenr {F}(s sn:state 64 F)mv tx r:mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "tx")tx ->w2n tx+160<=w2n mv ->w2n mv+176<dimword 64 ->Yj s tx 152=Word r ->follows_route(List.repeat seq_second 7)YZV s YtD sn ->Yj sn mv 24=Word r.
Proof.
intros M Msg Tx Fit Limit Cell Route.
assert(Old:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yxq;lia).
assert(Field:w2n(mv+n2w 24)%w=w2n mv+24)by(apply Yxq;lia).
rewrite YcvY in Route.
destruct(Yenn Yeno(Seq Yenq after_target) (seq_second::List.repeat seq_second 3)s sn YtD mv(tx+n2w 152)%w eq_refl M Msg ltac:(intros off e I;cbn[Yeno YelN List.firstn List.In]in I;destruct I as[E|[E|[E|[]]]];injection E as<- <-;lia)Route)as(u&Mu&Lu&Older&Rest).
destruct(route_after_seq _ _ _ _ _ _ Rest ltac:(discriminate))as(v&Put&Tail).
assert(MuMsg:Ya u(strlit "m")mv)by(unfold Ya;rewrite Lu;exact Msg).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
destruct(Y7X u v 24(YKF 152)mv Put MuMsg(fun val Ev=>Yg4 _ _ _ Ev))as(w&Eval&_&Stored&_&Lv&_).
pose proof(Yme u _ _ _(Ybe u _ _(n2w 152)Tu)Eval)as W.
rewrite Older in W;unfold Yj in Cell;rewrite Cell in W;injection W as<-.
destruct(Yenn Yenp YtD[]v sn YtD mv(mv+n2w 24)%w eq_refl(YQ _ _ _ _ Put Mu)ltac:(unfold Ya;rewrite Lv;exact MuMsg)ltac:(intros off e In;cbn[Yenp YelN List.skipn List.In]in In;destruct In as[E|[E|[E|[]]]];injection E as<- <-;lia)Tail)as(last&_&_&Same&_& ->).
unfold Yj;rewrite Same;exact Stored.
Qed.
End Qb2n.
Module Qb2o.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qb2n Qjn QaX QaL QafC Qb1q QY QZ Qaf QJ QQ Qaj Qa4 Qae Qao QU QcX Qb0w.
Open Scope N_scope.
Import lemmas.
Local Definition Yens:=seq_stores(List.skipn 2 YelN)YtD.
Local Example environment_fields:YZV=Seq(Y3C 0(Var Global(strlit "be")))(Seq(Y3C 8(Var Local(strlit "te")))Yens).
Proof. reflexivity. Qed.
Theorem Yent {F}(s sn:state 64 F)mv te:mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "te")te ->w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)YZV s YtD sn ->Yj sn mv 8=Word te.
Proof.
intros M Msg Te Room Route;rewrite environment_fields in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(b&First&Next).
destruct(route_after_seq _ _ _ _ _ _ Next ltac:(discriminate))as(c&Put&Rest).
pose proof(proj1(Ybl _ _ _ _ First))as L.
assert(Mb:mapped b)by exact(YQ _ _ _ _ First M).
assert(Bm:Ya b(strlit "m")mv)by(unfold Ya;rewrite L;exact Msg).
assert(Bt:Ya b(strlit "te")te)by(unfold Ya;rewrite L;exact Te).
destruct(Y7X b c 8(Var Local(strlit "te"))mv Put Bm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Bt in Eval;injection Eval as<-;eauto))as(w&Val&_&Field&_&Lc&_).
cbn[eval]in Val;rewrite Bt in Val;injection Val as<-.
assert(Off:w2n(mv+n2w 8)%w=w2n mv+8)by(apply Yxq;lia).
destruct(Qb2n.Yenn(List.skipn 2 YelN)YtD[]c sn YtD mv(mv+n2w 8)%w eq_refl(YQ _ _ _ _ Put Mb)ltac:(unfold Ya;rewrite Lc;exact Bm)ltac:(intros o e In;cbn[YelN List.skipn List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;lia)Rest)as(last&_&_&Same&_& ->).
unfold Yj;rewrite Same;exact Field.
Qed.
End Qb2o.
Module Qb2p.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qb2n Qjn QaX QaL QafC Qb1q QY QZ Qaf QJ QQ Qaj Qa4 Qae Qao QU QcX Qb0w.
Open Scope N_scope.
Import lemmas.
Local Definition after_sender:=seq_stores(List.skipn 3 YelN)YtD.
Local Example sender_fields:YZV=Seq(Y3C 0(Var Global(strlit "be")))(Seq(Y3C 8(Var Local(strlit "te")))
(Seq(Y3C 16(Var Local(strlit "sender")))after_sender)).
Proof. reflexivity. Qed.
Theorem Yenu {F}(s sn:state 64 F)mv sender:mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "sender")sender ->w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)YZV s YtD sn ->Yj sn mv 16=Word sender.
Proof.
intros M Msg Sender Room Route;rewrite sender_fields in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(b&First&Next).
destruct(route_after_seq _ _ _ _ _ _ Next ltac:(discriminate))as(c&Second&Tail).
destruct(route_after_seq _ _ _ _ _ _ Tail ltac:(discriminate))as(d&Put&Rest).
pose proof(proj1(Ybl _ _ _ _ First))as Lb.
pose proof(proj1(Ybl _ _ _ _ Second))as Lc.
assert(Mc:mapped c)by exact(YQ _ _ _ _ Second(YQ _ _ _ _ First M)).
assert(Cm:Ya c(strlit "m")mv)by(unfold Ya;rewrite Lc,Lb;exact Msg).
assert(Cs:Ya c(strlit "sender")sender)by(unfold Ya;rewrite Lc,Lb;exact Sender).
destruct(Y7X c d 16(Var Local(strlit "sender"))mv Put Cm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Cs in Eval;injection Eval as<-;eauto))as(w&Val&_&Field&_&Ld&_).
cbn[eval]in Val;rewrite Cs in Val;injection Val as<-.
assert(Off:w2n(mv+n2w 16)%w=w2n mv+16)by(apply Yxq;lia).
destruct(Qb2n.Yenn(List.skipn 3 YelN)YtD[]d sn YtD mv(mv+n2w 16)%w eq_refl(YQ _ _ _ _ Put Mc)ltac:(unfold Ya;rewrite Ld;exact Cm)ltac:(intros o e In;cbn[YelN List.skipn List.In]in In;destruct In as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-;lia)Rest)as(last&_&_&Same&_& ->).
unfold Yj;rewrite Same;exact Field.
Qed.
End Qb2p.
Module Qb2q.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qc5 Qdg Q2J Qa4 Qzz QaX QafC QaL QQ Qb1q Qaf QU QZ QY Qaj Qak QT.
Open Scope N_scope.
Local Definition Yenv:=match YYW with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition Yenw:=match Y8z with Seq _ q=>q|_=>Skip end.
Local Definition Yenx offset rhs:prog 64:=Store(message_slot offset)rhs.
Local Example fields_to_gas:Yenv=Seq(Yenx 0(Var Global(strlit "be")))(Seq(Yenx 8(loc "te"))
(Seq(Yenx 16(loc "sender"))(Seq(Yenx 24(panLang.Load One(increment(strlit "tx")(n2w 152))))Ybdf))).
Proof. reflexivity. Qed.
Local Example gas_to_address:Ybdf=Seq(Yenx 40(loc "mgas"))(Seq(Yenx 48(loc "reservoir"))
(Seq(Yenx 56(panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w 160))))Yenw)).
Proof. reflexivity. Qed.
Local Opaque Ybdf Yenv evaluate.
Theorem Yeny {F}(s sn:state 64 F)mv gas:mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "mgas")gas ->w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)Yenv s Yenw sn ->Yj sn mv 40=Word gas/\
forall bank,Ya s(strlit "reservoir")bank ->Yj sn mv 48=Word bank.
Proof.
intros M Msg Gas Room Route;rewrite fields_to_gas in Route.
do 4(let u:=fresh "after" in let put:=fresh "put" in let rest:=fresh "rest" in
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(first[discriminate|rewrite gas_to_address;discriminate]))as(u&put&rest);let L:=fresh "same_locals" in pose proof(proj1(Ybl _ _ _ _ put))as L;let Mt:=fresh "mapped_next" in pose proof(YQ _ _ _ _ put M)as Mt;clear M Route;rename Mt into M;rename rest into Route).
rewrite gas_to_address in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(v&Put40&Tail).
destruct(route_after_seq _ _ _ _ _ _ Tail ltac:(discriminate))as(w&Put48&Last).
assert(Diff:forall e,Yenx 56 e<>Yenw)by(intros e;unfold Yenw,Y8z;discriminate).
destruct(route_after_seq _ _ _ _ _ _ Last(Diff _))as(z&Put56&Done).
change(Yenw=Yenw/\ z=sn)in Done;destruct Done as[_ End];subst sn.
lazymatch type of M with mapped ?u=>assert(Ptr:Ya u(strlit "m")mv)by(unfold Ya in*;congruence);assert(G:Ya u(strlit "mgas")gas)by(unfold Ya in*;congruence)end.
destruct(local_store_frame _ _ _ _ _ 40 Ptr G Put40)as(Lv&Field40&_).
assert(V:Ya v(strlit "m")mv)by(unfold Ya;now rewrite Lv).
pose proof(YQ _ _ _ _ Put40 M)as Mv.
assert(Eq:forall i,i<=56 ->w2n(mv+n2w i)%w=w2n mv+i)by(intros;apply Yq;lia).
destruct(Yelc _ _ _ _ _(mv+n2w 40)%w None Mv(Ybe v _ _(n2w 48)V)ltac:(rewrite !Eq by lia;lia)Put48)as(Lw&_&Keep40).
assert(W:Ya w(strlit "m")mv)by(unfold Ya;now rewrite Lw).
assert(Keep:forall i,i<56 ->Yj z mv i=Yj w mv i).
{ intros i Bound;exact(proj2(proj2(Yelc w z _ _(mv+n2w 56)%w(mv+n2w i)%w None(YQ _ _ _ _ Put48 Mv) (Ybe w _ _(n2w 56)W)ltac:(change(w2n(mv+n2w i)%w<w2n(mv+n2w 56)%w);rewrite !Eq by lia;lia)Put56))). }
split;[rewrite Keep by lia;unfold Yj;rewrite Keep40;exact Field40|].
intros bank B;rewrite Keep by lia.
assert(Bv:Ya v(strlit "reservoir")bank)by(unfold Ya in*;congruence).
exact(proj1(proj2(local_store_frame _ _ _ _ _ 48 V Bv Put48))).
Qed.
End Qb2q.
Module Qb2r.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc5 Q6l QaCs Q2J Qa4 QcV Qdg Qbw QaX QJ QU QN QT QG Qaa Qaf QbB QcA.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition Yenz:=YNY(binding_tail::List.repeat seq_second 4)Yadr.
Definition before_message:=spine_route Yenz Ybdh.
Example budget_to_constructor:unique_route(declaration_tail::binding_tail::before_message)Yenz Ybdb YYW/\
slot_route(strlit "mgas")before_message Ybdh=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yeo0:=spine_route Yenz launch_tail.
Example tail_slots:before_message=declaration_tail::Yeo0/\
slot_route(strlit "execution_gas")Yeo0 launch_tail=true/\
slot_route(strlit "mgas")Yeo0 launch_tail=true/\
slot_route(strlit "reservoir")Yeo0 launch_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qb2r.
Module Qb2s.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc5 Q6l QaCs Q2J Qa4 QcV Qdg Qbw QaX QJ QU QN QT QG Qaa Qaf QbB QcA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb2r.
Theorem Yeo1 {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start YYW s ->exists reg bank available,Ya s(strlit "mgas")reg/\Ya s(strlit "reservoir")bank/\
Ya s(strlit "execution_gas")available/\w2n reg+w2n bank=w2n available/\w2n reg<=16777216.
Proof.
intros C At.
pose proof(proj1 budget_to_constructor)as Whole.
destruct(YeG _ _ _ _ _ _ Whole C At)as(en&Ren&Path).
destruct(Ybdk start en C Ren)as(intrinsic&minimum&Intrinsic&Max).
change(follows_route(declaration_tail::binding_tail::before_message)Ybdb en YYW s)in Path.
destruct Path as(q&b& [= <-] &BindBudget&Steps).
change(child_run(Dec(strlit "regular_budget")One(sub(Const(n2w 16777216))(RField 0(loc "intrinsic")))Ybdg)en Ybdg b)in BindBudget.
assert(BoundBudget:forall w,Ya b(strlit "regular_budget")w ->w2n w<=16777216).
{ intros w Named;inversion BindBudget;subst.
match goal with E:eval en _=Some _|- _=>cbn[sub loc eval extra.OPT_MMAP]in E;rewrite Intrinsic in E;change(Some(ValWord(n2w 16777216-intrinsic)%w)=Some val)in E;injection E as<- end.
unfold Ya in Named;cbn[set_var set_locals locals]in Named;rewrite FLOOKUP_UPDATE in Named;injection Named as<-.
rewrite word_sub_w2n by(apply WORD_LS;exact Max);change(16777216-w2n intrinsic<=16777216);lia. }
pose proof(proj2 Whole)as Plan.
change(unique_route(binding_tail::before_message)Yenz Ybdg YYW)in Plan.
rewrite(proj1 tail_slots)in Plan,Steps.
assert(R:reached QG.entry_call start Ybdg b)by(eapply reached_child;eassumption).
destruct Steps as(q&u& [= <-] &Min&p&v& [= <-] &Bank&Next).
pose proof(YP _ _ C _ _ R)as Cb.
destruct(Yma _ _ _ _ _ _ _ _ _ _ Plan Cb Min)as(pc&ls&rt&val&z& (vs&Args&Lookup&_) &Run& ->).
cbn[extra.OPT_MMAP loc eval]in Args.
destruct(FLOOKUP(locals b)(strlit "regular_budget"))as[budget|]eqn:Budget;[|discriminate].
destruct(FLOOKUP(locals b)(strlit "execution_gas"))as[free|]eqn:Free;[injection Args as<-|discriminate].
rewrite Cb in Lookup;change(strlit "min")with(Yad7 true)in Lookup.
pose proof Lookup as Shapes;unfold lookup_code in Shapes;rewrite Yad8 in Shapes.
destruct(_&&_)%bool eqn:S in Shapes;[|discriminate].
apply andb_true_iff in S as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x aa xx Sh0 More];subst;inversion More as[|a y aa yy Sh1 End];subst.
destruct(Yfh budget(eq_sym Sh0))as[cap ->];destruct(Yfh free(eq_sym Sh1))as[available ->].
set(reg:=YRA true cap available)in*.
pose proof(Yad9 true cap available _ _ _(dec_clock b)z val Lookup Run)as ->.
set(u:=set_var(strlit "mgas")(ValWord reg)(set_locals(locals b)z))in*.
assert(G:Ya u(strlit "mgas")reg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "execution_gas")available)by(unfold u,Ya;rewrite YgA by discriminate;exact Free).
change(child_run(Dec(strlit "reservoir")One(sub(loc "execution_gas")(loc "mgas"))launch_tail)u launch_tail v)in Bank.
inversion Bank;subst.
assert(Bv:eval u(sub(loc "execution_gas")(loc "mgas"))=Some(ValWord(available-reg)%w)).
{ cbn[sub loc eval extra.OPT_MMAP];rewrite A,G;reflexivity. }
match goal with E:eval u _=Some val|- _=>rewrite Bv in E;injection E as<- end.
set(v:=set_var(strlit "reservoir")(ValWord(available-reg)%w)u)in*.
assert(Cv:code v=Yh)by(unfold v,u;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cb)).
destruct(proj2 tail_slots)as(Sa&Sg&Sb).
assert(Read:forall key,slot_route key Yeo0 launch_tail=true ->FLOOKUP(locals s)key=FLOOKUP(locals v)key)by(intros key Kept;exact(Ymc Yeo0 Yenz launch_tail YYW key v s(proj2(proj2 Plan))Kept Cv Next)).
assert(Reg:Ya s(strlit "mgas")reg)by(unfold Ya;rewrite(Read _ Sg);unfold v;rewrite YgA by discriminate;exact G).
assert(Limit:w2n reg<=16777216).
{ refine(N.le_trans _ _ _ _(BoundBudget cap Budget));unfold reg;rewrite YadA;apply N.le_min_l. }
assert(Le:w2n reg<=w2n available)by(unfold reg;rewrite YadA;apply N.le_min_r).
exists reg,(available-reg)%w,available;split;[exact Reg|split].
- unfold Ya;rewrite(Read _ Sb);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite(Read _ Sa);unfold v;rewrite YgA by discriminate;exact A|].
rewrite word_sub_w2n by(apply WORD_LS;exact Le);lia.
Qed.
End Qb2s.
Module Qb2t.
Import alignment.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc QFg Qb20 Qb29 Qb28 Qjn Qb2G Qb1y Qae Qaq Qb2I Q4k QiB Qbg Qa4 Qb0w QCE QN3 QaN Qbp Qbc Qb1z Qau Qai QFl QRc Qb2Y Qb2Z Qb2W Qb2K QvJ QSq Qb2T Qb2f Qag Qkg QcA Qam Qb2h Qb2m QaNd Qb2i Qb0f Qb0h QBM QbQ Qal8 QZ.
Example message_stores_checked:Qb2i.record_store_prefix 7(strlit "m")176(fun _=>false)YZV=Some YtD.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeo2 {F}(s t:state 64 F)k f args tail hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yefg f=true ->
(forall ls rt,~QJ.entry_call s f args tail ls rt) ->child_run(DecCall k One f args tail)s tail t ->exists pc ls rt ret z,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\t=set_var k ret(set_locals(locals s)z) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\
exists top,Yo t top/\w2n hp<=w2n top<=w2n Yz.
Proof.
intros M H L Af Different Edge;destruct(YcSm _ _ _ _ _ _ _ _ Edge)as[(ls&rt&Bad&_)|(pc&ls&rt&ret&z&E&Run&_& ->)].
{ exfalso;exact(Different _ _ Bad). }
destruct(Yeg2 s z f args pc ls rt ret hp Af M E Run H L)as(Grow&Low&_).
exists pc,ls,rt,ret,z;exact(conj E(conj Run(conj eq_refl(conj Low Grow)))).
Qed.
Import Qb2n QY Qb2o Qb2p Qb2q Qb2s QaCs.
Lemma Yeo3 {F}(a sn s1:state 64 F)mv tab:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
((forall gas,Ya a(strlit "mgas")gas ->Yj s1 mv 40=Word gas) /\
(forall gas reservoir,Ya a(strlit "mgas")gas ->Ya a(strlit "reservoir")reservoir ->Yj s1 mv 40=Word gas/\Yj s1 mv 48=Word reservoir)) /\
(forall sender,Ya a(strlit "sender")sender ->Yj s1 mv 16=Word sender) /\
(forall te,Ya a(strlit "te")te ->Yj s1 mv 8=Word te) /\
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(Yeng a sn(proj1 M)At)as(cont&bound& [= <-] &Binds&Tail).
change(follows_route(List.repeat seq_second 7)YZV bound YtD sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]YZV)a YZV bound)in Binds.
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]YZV ls rt).
{ intros ls rt(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Yeo2 a bound(strlit "m")(strlit "msg_new")[]YZV mv M H Lim eq_refl Diff Binds)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Run& -> &Older&top&Top&Grow&Max).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt& ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Run M)).
destruct(Yenm 7(strlit "m")176(fun _=>false)YZV YtD message_stores_checked b sn mv Tail Mb
ltac:(apply YaS)ltac:(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))as(Lsn&Gsn&_&_&Low).
unfold Yo in Htab;rewrite Gsn in Htab;change(Yo z tab)in Htab.
unfold Yo in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(YelM mv(n2w 176));change(w2n(n2w 176:word 64))with 176;change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yo z top)in Top;unfold Yo in Top;rewrite Htab in Top;injection Top as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YGU 20 32)YKI ls rt).
{ intros ll rr(vv&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Yeo2 sn s1(strlit "aa")(strlit "htab_new")(YGU 20 32)YKI tab Ms ltac:(unfold Yo;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)as(pc2&ls2&rt2&ret2&z2&_&_&E2&Old2&_).
split.
{ assert(Stored:forall gas,Ya a(strlit "mgas")gas ->Yj sn mv 40=Word gas/\
forall bank,Ya a(strlit "reservoir")bank ->Yj sn mv 48=Word bank).
{ intros gas Gas.
assert(G:Ya b(strlit "mgas")gas)by(unfold Ya,b;rewrite YgA by discriminate;exact Gas).
destruct(Yeny b sn mv gas Mb ltac:(apply YaS)G
ltac:(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia)Tail)as(Regular&Bank).
split;[exact Regular|intros bank Reserve;apply Bank;unfold Ya,b;rewrite YgA by discriminate;exact Reserve]. }
assert(Keep:forall field,field<=48 ->Yj s1 mv field=Yj sn mv field).
{ intros field Fld;unfold Yj;apply Old2;rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
split;[intros gas G;rewrite Keep by lia;exact(proj1(Stored gas G))|].
intros gas bank G B;rewrite !Keep by lia;exact(conj(proj1(Stored gas G))(proj2(Stored gas G)bank B)). }
split.
{ intros sender Sender;unfold Yj;rewrite(Old2(mv+n2w 16)%w ltac:(rewrite Yq by(pose proof(w2n_lt tab);lia);lia)).
refine(Yenu b sn mv sender Mb ltac:(apply YaS)_ _ Tail).
- unfold Ya,b;rewrite YgA by discriminate;exact Sender.
- change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros te Te;unfold Yj;rewrite(Old2(mv+n2w 8)%w ltac:(rewrite Yq by(pose proof(w2n_lt tab);lia);lia)).
refine(Yent b sn mv te Mb ltac:(apply YaS)_ _ Tail).
- unfold Ya,b;rewrite YgA by discriminate;exact Te.
- change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros tx r Tx Fit Cell;unfold Yj;rewrite(Old2(mv+n2w 24)%w ltac:(rewrite Yq by(pose proof(w2n_lt tab);lia);lia)).
refine(Yenr b sn mv tx r Mb ltac:(apply YaS)_ Fit _ _ Tail).
- unfold Ya,b;rewrite YgA by discriminate;exact Tx.
- change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- unfold Yj;rewrite(Older(tx+n2w 152)%w ltac:(rewrite Yq by(pose proof(w2n_lt mv);lia);lia));exact Cell. }
split;[rewrite E2,YgA by discriminate;change(FLOOKUP(locals sn)(strlit "tx")=FLOOKUP(locals a)(strlit "tx"));rewrite Lsn;unfold b;rewrite YgA by discriminate;reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Lemma Yeo4 {F}(a sn s1:state 64 F)mv tab:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(forall sender,Ya a(strlit "sender")sender ->Yj s1 mv 16=Word sender) /\
(forall te,Ya a(strlit "te")te ->Yj s1 mv 8=Word te) /\
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M Hp Max At Edge Tab;exact(proj2(Yeo3 a sn s1 mv tab M Hp Max At Edge Tab)). Qed.
Theorem Yeo5 {F}(a site:state 64 F)mv gas reservoir:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->Ya a(strlit "mgas")gas ->Ya a(strlit "reservoir")reservoir ->YelS a site mv ->Yj site mv 40=Word gas/\Yj site mv 48=Word reservoir.
Proof.
intros M H L Gas Reserve Header.
split;[apply(Header 40(Word gas)ltac:(lia))|apply(Header 48(Word reservoir)ltac:(lia))];intros sn s1 tab At Edge Tab;destruct(proj2(proj1(Yeo3 a sn s1 mv tab M H L At Edge Tab))gas reservoir Gas Reserve);assumption.
Qed.
Theorem Yeo6 {F}(start a site:state 64 F)mv:code start=Yh ->mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached QG.entry_call start YjI a ->YelS a site mv ->exists reg bank available,Yj site mv 40=Word reg/\Yj site mv 48=Word bank/\
Ya a(strlit "execution_gas")available/\w2n reg+w2n bank=w2n available/\w2n reg<=16777216.
Proof.
intros C M H L Origin Header.
destruct(Yeo1 start a C Origin)as(reg&bank&available&G&B&A&Sum&Cap).
destruct(Yeo5 a site mv reg bank M H L G B Header)as(Reg&Bank).
exists reg,bank,available;exact(conj Reg(conj Bank(conj A(conj Sum Cap)))).
Qed.
Lemma Yeo7 {F}(a sn s1:state 64 F)mv tab:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(forall te,Ya a(strlit "te")te ->Yj s1 mv 8=Word te) /\
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(Yeo4 a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma Yeo8 {F}(a site:state 64 F)mv sender:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->Ya a(strlit "sender")sender ->YelS a site mv ->Yj site mv 16=Word sender.
Proof.
intros M Hp Max Sender Header;apply(Header 16(Word sender)ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(Yeo4 a sn s1 mv tab M Hp Max At Edge Htab)sender Sender).
Qed.
Lemma Yeo9 {F}(a sn s1:state 64 F)mv tab:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(Yeo7 a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma YeoA {F}(a sn s1:state 64 F)mv tab:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(Yeo9 a sn s1 mv tab M H L At Edge Tab)). Qed.
End Qb2t.
Module Qb2u.
Import alignment.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc QFg Qb20 Qb29 Qb28 Qjn Qb2G Qb1y Qae Qaq Qb2I Q4k QiB Qbg Qa4 Qb0w QCE QN3 QaN Qbp Qbc Qb1z Qau Qai QFl QRc Qb2Y Qb2Z Qb2W Qb2K QvJ QSq Qb2T Qb2f Qag Qkg Qb2h Qb2m QaNd Qb2i Qb0f Qb0h QBM QbQ Qal8 QZ QY Qb2t.
Import extra.
Definition YeoB {F}(s:state 64 F)(tab r:word 64):=
(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->memaddrs u=memaddrs s ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s x) ->eval u(YKF 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab).
Definition YeoC {F}(s:state 64 F)(tab:word 64):=exists r,YeoB s tab r.
Theorem YeoD {F}(a sn s1:state 64 F)mv tab tx key:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->Ya a(strlit "tx")tx ->aligned 3 tx ->w2n YG<=w2n tx ->w2n tx+160<=w2n mv ->Yj a tx 152=panSem.Word key ->(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n tx) ->YeoB s1 tab key.
Proof.
intros M H L At Edge Tab Tx Al Floor Fit Old Bounds.
destruct(YeoA a sn s1 mv tab M H L At Edge Tab)as(Names&Room&Keep).
assert(Off:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yq;pose proof(w2n_lt mv);lia).
change(w2n YG)with 2701132496 in Floor,Bounds.
split;[|intros Nz;destruct Bounds as[Z|[Lo Hi]];[contradiction|lia]].
intros u Name Dom Words.
assert(D:memaddrs u(tx+n2w 152)%w).
{ rewrite Dom,(proj2(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))).
apply(Ydk9 tx 152);[unfold sourceBase;lia|reflexivity|change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in L;lia|exact Al]. }
cbn[YKF eval extra.OPT_MMAP];rewrite Name,Names,Tx.
change(mem_load One(tx+(n2w 152+n2w 0))%w(memaddrs u)(memory u)(structs u)=Some(ValWord key)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[|contradiction].
rewrite(Words(tx+n2w 152)%w ltac:(lia)ltac:(lia)),(Keep(tx+n2w 152)%w ltac:(lia));unfold Yj in Old;rewrite Old;reflexivity.
Qed.
Definition YTC {F}(e:state 64 F):=exists tx key h,Ya e(strlit "tx")tx/\aligned 3 tx/\w2n YG<=w2n tx/\Yo e h/\
w2n tx+160<=w2n h/\Yj e tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n tx).
Example environment_tx_slot:spine_slot Ylp(strlit "tx")Yeb=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeoE {F}(e:state 64 F)(key:word 64):=
(key=n2w 0 \/sourceBase<=w2n key) /\
forall tx,Ya e(strlit "tx")tx ->Yj e tx 152=panSem.Word key.
Theorem YeoF {F}(start e a sn s1:state 64 F)mv tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->Yo a mv ->w2n mv<=w2n Yz ->
(forall h,Yo e h ->w2n h<=w2n mv) ->YTC e ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->YeoC s1 tab/\
YelQ s1 mv(YeoE e).
Proof.
intros M B At Path H Lim Bound(tx&key&h&Tx&Al&Floor&Old&Room&Cell&K)Sn Edge Tab.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(Bound h Old)as Grow.
assert(Named:Ya a(strlit "tx")tx).
{ unfold Ya;rewrite(YxA _ _ _ _ _ _ Path environment_tx_slot);exact Tx. }
assert(Value:Yj a tx 152=panSem.Word key).
{ unfold Yj in*;rewrite(Yemh e a h _ _ _ Me Old ltac:(lia)
(Yelw start e M B At)Path);[exact Cell| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ Me R)as Ma.
pose proof(YeoD a sn s1 mv tab tx key Ma H Lim Sn Edge Tab Named Al Floor ltac:(lia)Value K)as W.
split;[exists key;exact W|].
exists key;split;[exact(proj1(Yeo9 a sn s1 mv tab Ma H Lim Sn Edge Tab)tx key Named ltac:(lia)Value)|].
split;[exact(proj1 W s1 eq_refl eq_refl(fun x _ _=>eq_refl))|].
split;[|intros other No;unfold Ya in Tx,No;rewrite Tx in No;injection No as<-;exact Cell].
destruct K as[Z|[Above _]];[now left|right;change(w2n YG)with 2701132496 in Above;unfold sourceBase;lia].
Qed.
Theorem YeoG {F}(start e a sn s1:state 64 F)mv tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->Yo a mv ->w2n mv<=w2n Yz ->
(forall h,Yo e h ->w2n h<=w2n mv) ->YTC e ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->YeoC s1 tab.
Proof.
intros M B At Path H Lim Bound Seed Sn Edge Tab.
exact(proj1(YeoF start e a sn s1 mv tab M B At Path H Lim Bound Seed Sn Edge Tab)).
Qed.
End Qb2u.
Module QRk.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qag Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc QFg Qb20 Qb29 Qb28 Qjn Qb2G Qb1y Qae Qaq Qb2I Q4k Qb0h Qkg QiB Qbg Qa4 Qb0w QCE QN3 QaN Qbp Qbc Qb1z Qau Qai.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YB(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab).
Definition warming_key_count {F}(a:state 64 F):=exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a/\warming_listed_rows a.
Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YB(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YKF 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)).
Example ordinary_message_cuts:first_before Ylp Ym6(Ydg false)=Some YjI/\
first_before YeE Ylp(Ydg false)=Some Yeb.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb2J Qlo Qzj QOb Qb2K Qb2g QvJ Qag Qca QFE Qb2u Qb2t QY.
Definition warming_origin {F}(e site:state 64 F)(msg:word 64):=exists a,caller_path Ylp YjI a Yeb e/\
reached YjI a YcP site/\ mapped a/\ Yo a msg/\
w2n msg<=w2n Yz/\ (forall h,Yo e h ->w2n h<=w2n msg) /\
YelS a site msg/\ YelT a site msg/\
exists reg bank available,Yj site msg 40=Word reg/\Yj site msg 48=Word bank/\
Ya a(strlit "execution_gas")available/\w2n reg+w2n bank=w2n available/\w2n reg<=16777216.
Definition YeoH {F}(e site:state 64 F):=forall fence,Yo e fence ->YTC e ->exists msg first,Ya site(strlit "m")msg/\YMk site msg fence first/\YelR site msg(YeoE e) /\warming_origin e site msg.
Definition YeoI {F}(e site:state 64 F):=
(exists eh top,Yo e eh/\Yo site top/\w2n eh<=w2n top<=w2n Yz) /\
reached Yeb e YcP site/\memaddrs site=memaddrs e/\be site=be e/\
forall key,key=strlit "ts" \/List.In key YhC ->FLOOKUP(globals site)key=FLOOKUP(globals e)key.
End QRk.
Module Qcu.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qaz QA4 QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ Qbd QNG QiS Qoy Qa9 QeI Q1J QaI Qfq QgB QajJ Qby.
Import Qb1 Qcm Qbs Qcj Qea QlH QRk Qan QgT Qca.
Lemma YeoJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
assert(O:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
specialize(Apart _ _ _ _ O Seg);unfold YV in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
apply Keep;unfold sourceBase in*;lia.
Qed.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Definition Yax {F}(sc:state 64 F):=forall bs tx,FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) ->Yb1 sc tx/\
(forall spec,List.In spec tx_rows ->Yf1 sc tx spec) /\YcG sc bs.
Lemma YeoK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->YeoI s t ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->Yax s ->Yax t.
Proof.
intros Group((hp&stop&H&P&Le&Top) &_&Dom&Byte&Globals)Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite(Globals _(or_intror(or_introl eq_refl)))in B.
rewrite(Globals _(or_introl eq_refl))in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(YhK s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybn s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YeoJ s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YeoJ s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qcu.
Module Qb2v.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas QaI Ql7 Qa3 Qatq Qh3 Qcj Qbh Qb3 QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP.
Open Scope N_scope.
Import QFF Qcp Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qme.
Theorem YeoL {F}(s t:state 64 F)hp owns r rows key value ret:YaP s hp r ->Yc1 s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycz key(Yau r)cell ->exists b n,Ym0 owns rows b n/\YB b n cell) ->w2n key+Yau r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdD r new=r \/w2n hp<=w2n(array_keys new)) /\YaP t stop(YdD r new) /\Yc1 t stop owns(YdD r new::rows) /\
forall b n a,Ym0 owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yaw(Ym0 owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ym0 owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(Ycw _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Q:YoU(Yx r)hp(array_keys a0)(array_nodes a0)(array_order a0)
(YcX a0)(table_stride r)key(Yau r)).
{ apply Yblj;[unfold YkF in Width;lia|exact(proj1(proj2(proj2(proj2(proj2 Lay)))))|exact Fit| |].
- intros x W;destruct(Query x W)as(b&n&O& [_ End]);pose proof(Safe b n O);lia.
- intros x W;destruct(Query x W)as(b&n&O&Own).
destruct(proj1(Yfk _ _)Full b n O)as(A&B&C&D).
unfold Yblh;pose proof(contained_outside _ _ _ _ _ Own A);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto. }
assert(Frame:forall b n x,Ym0 owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Ykr s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End(proj1(Yfk _ _)Full b n O)C). }
destruct(YoX s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdD r a=r \/w2n hp<=w2n(array_keys a)) /\
YaP t stop(YdD r a) /\Yaw(Ym0 owns rows)(YdD r a)).
{ destruct(YeKl s t hp r key value ret Row H Ah Hi Q M T K V Run)as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YqT _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeZE t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdD r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(YlA s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YBD;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qb2v.
Module Qb2w.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarU Qas Qf6 QdB Qma QkH Qa3 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qad Qae QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QawB QawC QaI QBf QWL Qw5 Qb3 Qb2v Qcp.
Theorem YeoM {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yx(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall x,Ycz key(Yau dst)x ->exists b len,Ym0 owns(pre++post)b len/\YB b len x) ->w2n key+Yau dst<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP s hp dst ->Yc1 s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdD dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaP t top(YdD dst arrays) /\Yc1 t top owns(pre++YdD dst arrays::post) /\
forall b len x,Ym0 owns(pre++post)b len ->YB b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yx dst<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YA2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YeoL s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YA2 t top owns _ _(fun r=>proj1(middle_members pre post(YdD dst arrays)r))Rows).
Qed.
End Qb2w.
Module Qb2x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ.
Import QFl Qcu Qb2w QaI QjS Qcp QeQ Qb9 QlH Qea QgT Qanx QakL Q1J.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma YeoN(s t:state 64 F) (in_block:bool)row tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->Yax s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yax t.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yc1 s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact(YaQ s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Ycz key(record_key_size row)a ->exists b len,combined b len/\YB b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaP s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya8 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YeoM s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,combined b len ->YB b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczr s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaP s hp r ->exists q,Yx q=Yx r/\Yau q=Yau r/\YaP t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(YdD item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];apply(YqF t hp stop r ltac:(lia));apply(Yeq s t hp r Tr Dom Byte);intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(YhK s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybn s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya8 s hp hp r q(proj1 Tr)
(YaQ s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya8 s hp hp br q(proj1 Rb)
(YaQ s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yx q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yj in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End OrdinaryMarks.
End Qb2x.
Module Qgf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ.
Import QFl Qb2x Qcu.
Import Qea QlH QgT Qcp.
Lemma Ycc {F}(s t:state 64 F):Yl t=Yl s ->Yax s ->Yax t.
Proof.
intros E Live bs tx B T.
change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs))in B.
change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord tx))in T.
rewrite E in B,T;destruct(Live bs tx B T)as(Fl&Links&Bl).
split;[change(Yb1(Yl t)tx);now rewrite E|split].
- intros spec I;destruct(Links spec I)as(h&q&H&Sq&R).
exists h,q;split;[change(Yo(Yl t)h);now rewrite E|].
split;[change(Yj(Yl t)tx(record_offset spec)=Word(Yx q));now rewrite E|exact(Yib s t h q E R)].
- exact(Ynp s t bs E Bl).
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Lyt:= (Ycy bs pl rows count bo arr tx log buf extra).
Lemma YeoO(s t:state 64 F)addr ret:mapped s ->Lyt s ->Yax s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yax t.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
assert(Le:Yax ent)by exact(Ycc s ent En Links).
apply(Ycc fin t Exit).
exact(YeoN bs pl rows count bo arr tx log buf extra ent fin true YaF(Yx item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body).
Qed.
Lemma YeoP(s t:state 64 F)addr:mapped s ->Lyt s ->Yax s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->Yax t.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
assert(Le:Yax ent)by exact(Ycc s ent En Links).
apply(Ycc fin t Exit).
exact(YeoN bs pl rows count bo arr tx log buf extra ent fin false row(Yx item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body).
Qed.
Local Abbreviation opt:= (Yi guestFn_get_account_optional).
Local Abbreviation owns_words s t:= (forall b len a,extra b len ->YB b len a ->memory t a=memory s a).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem YeoQ(s t:state 64 F)addr rv:mapped s ->Lyt s ->scan s ->Yax s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->Yax u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->Lyt v/\scan v/\Yax v) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Lyt t/\scan t/\Yax t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\Yax u)_ _ _ s t addr rv M(conj L(conj C Links))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W);split.
+change(Lyt(Yl v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(Ycc u v Frame W).
- intros u v key Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(YeoP u v key Mu Lu W K Covered Mark))).
- intros u v key r Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(YeoO u v key r Mu Lu W K Covered Mark))).
- intros u v r Here(Lu&Cu&W)Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End Qgf.
Module Qb2y.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR.
Theorem YVB {F}(s t:state 64 F)bs tx msg fence first hp stop owns log:Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->owns log YJ ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span Before After Own BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)log YJ b n Own Seg)as Ext;unfold YV in Ext;lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qb2y.
Module Qb2z.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QiG.
Definition YeoR {F}(s:state 64 F)bs tx msg owns dst size:=forall hp os fs warm,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((os++fs)++warm) ->forall r,List.In r((os++fs)++warm) ->forall b len,YZ r b len ->YV dst size b len.
Definition YeoS {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size:=YT1 s bs pl rows n bo arr tx log buf ws dir floor packet bytes(fun h parts records zones=>Ycx parts records zones packet bytes/\
(forall b len,Yen s h dir parts records zones b len ->YV b len dst size) /\
(forall index,FLOOKUP(globals s)(Yag false)=Some(ValWord(Qas.Yx index)) ->YaB s h index ->(forall b len,YZ index b len ->YV b len packet bytes) ->forall b len,YZ index b len ->YV b len dst size)).
Theorem YeoT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra:mapped s ->YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->YeoR s bs tx msg owns dst size ->w2n msg+176<=w2n dst ->
(forall h parts records zones index,YcM s h dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s h index ->extra h parts records zones ->
(forall b len,YZ index b len ->YV b len packet bytes) ->Ycx parts records zones packet bytes/\(forall b len,Yen s h dir parts records zones b len ->YV b len dst size) /\
(forall b len,YZ index b len ->YV b len dst size)) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+size<=w2n a) ->memory t a=memory s a) ->YeoS t bs pl rows n bo arr tx log buf cell dir floor packet bytes dst size.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Layout&IndexAway)Ptr Stop Grow Tables Own Packet Arrange Accounts K Dom Byte Write.
destruct(Arrange h parts records zones index Dir Name Ready Layout IndexAway)as(Registered&DirAway&IndexDst).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
destruct Tables as(hh&os&fs&ws&Hh&Al&Max&Before&TxEnd&Fence&Msg&FF&_&_&Bo&Tx&Warm&Gr&ND&Bounds).
change(Yo s hh)in Hh;unfold Yo in Hh;rewrite Ptr in Hh;injection Hh as<-.
assert(Full:forall r,List.In r(os++fs) ->Ybd s hp r/\Yaw owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yhx s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(Ycw s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
pose proof(Own hp old fresh ws Ptr B T Warm Gr r(in_or_app _ _ _(or_introl I))b len Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yu2 s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Ynk s hp dir parts records zones Dir b len Piece)as(_&_&End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(IndexDst b len Seg)as Far;destruct(Yde s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkI s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[|exact IndexAway];split;[exact Registered|split].
++intros b len Piece;apply DirAway;exact(YvX s t hp top dir parts parts records zones Dir Parts b len Piece).
++intros r Named Post _ b len Seg;rewrite K,Name in Named;unfold ValWord in Named.
assert(Eq:r=index)by(apply(Ya8 t top top r index(YaQ _ _ _ Post)(YaQ _ _ _ Ix));congruence).
subst r;exact(IndexDst b len Seg).
Qed.
Theorem YeoU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra:mapped s ->YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->YeoR s bs tx msg owns dst size ->w2n msg+176<=w2n dst ->
(forall h parts records zones index,YcM s h dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s h index ->extra h parts records zones ->
(forall b len,YZ index b len ->YV b len packet bytes) ->Ycx parts records zones packet bytes/\(forall b len,Yen s h dir parts records zones b len ->YV b len dst size) /\
(forall b len,YZ index b len ->YV b len dst size)) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+size<=w2n a) ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Stop Grow Tables Rows Msg Arrange Accounts K Dom Byte Outside.
destruct(YeoT s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra
M Catalog H Stop Grow Tables Rows Msg Arrange Accounts K Dom Byte Outside)as(h&parts&records&zones&old&fresh&index&End&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Registered&_) &IX).
exists h,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact(conj Registered IX).
Qed.
End Qb2z.
Module Q75.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QiG Qb2z.
Theorem YeoV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Top Grow Tables Own Room Accounts Index Dom Byte Write.
refine(YeoU s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes packet bytes(fun _ parts records zones=>Ycx parts records zones packet bytes)M Catalog H Top Grow Tables _ Room _ Accounts Index Dom Byte Write).
- intros h os fs warm Hp B T W Gr r I b len Seg;exact(proj2(proj1 Gr r I)packet bytes b len Own Seg).
- intros h parts records zones idx D Name Ready Registered Away;split;[exact Registered|split;[|exact Away]].
destruct Registered as(Cover&Rows&Zones);destruct D as(_&_&_&_&_&Cat).
exact(YCc s h dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
Import Qaut QmJ Qaap Qauu Qaq Qc0 QaA QtD Qar QFP ProtectedGlobal Qag Qa2 Qae Qad QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qn0 QaR Qys Qauw.
Theorem YeoW {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->Ymf s bs pl rows n bo arr tx log buf cell directory floor packet bytes ->evaluate(YkN,s)=(Some(panSem.Return rv),t) ->Y7 t bs tx msg fence first owns/\
Ymf t bs pl rows n bo arr tx log buf cell directory floor packet bytes/\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k 5)YkN(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeFn s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeFc s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(YeoV s t bs pl rows n bo arr tx log buf cell directory floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End Q75.
Module QcN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq.
Open Scope N_scope.
Definition Ybs {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:=Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet bytes.
Theorem YgM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->owns packet bytes ->w2n msg+176<=w2n packet ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group&Catalog)Owned Room[H Top Al Size BG TG Dom Byte Older]Accounts Index.
split.
- exact(YFN s t bs tx msg fence first hp top owns Group H Top Al Size BG TG Dom Byte Older).
- exact(YeoV s t bs pl rows n bo arr tx log buf ws dir floor hp top msg fence first owns packet bytes
M Catalog H Top(proj1 Size)Group Owned Room Accounts Index Dom Byte(fun a bound _=>Older a bound)).
Qed.
Theorem YeoX {F}(s t:state 64 F)child rec rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjR s child ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M Empty Ev Cur Record Floor Gap Quiet Init Owned Room Run.
pose proof(proj1 Init)as(hp&old&fresh&warm&H&A&High&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(YeFq s t child rec rv hp Yrf handler_catalog_keys ltac:(cbn;tauto)M Empty Ev Cur Record Floor Gap Quiet H A High Run)as(Frame&Keys).
split.
- refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Init Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros b len a Region[_ Bound];pose proof(proj2(proj2(Fits b len Region)));apply(table_older_words _ _ _ _ Frame);lia.
Qed.
End QcN.
Module Qb30.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QauC Qfd Qdh Qhz Qjs QdW Qar Qd8 QgU QaD.
Theorem YeoY {F}(s t:state 64 F)hp top directory segments records zones floor log:mapped s ->YcM s hp directory segments records zones ->Ywb directory records zones floor ->w2n log+YJ<=floor ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->Yxo s t hp log ->YcM t top directory segments records zones.
Proof.
intros M Dir Floor Journal Ptr Grow Dom Byte Key Frame.
refine(Yps s t hp top directory segments segments records zones Dir M Dom Byte Ptr Grow(or_introl eq_refl)Key _).
pose proof Dir as(_&_&_&_&_&Cat).
intros b len Piece a Cell.
pose proof(Yu2 s hp directory segments records zones floor Cat Floor b len Piece)as Above.
pose proof(Ynk s hp directory segments records zones Dir b len Piece)as(_&_&End).
unfold YB in Cell;apply Frame;lia.
Qed.
End Qb30.
Module Qb31.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 Q4x QdI Q1i QgJ Qa6 Qa7 Qayu.
Lemma YeoZ {F}(s t:state 64 F)bs tx msg fence first owns p len:Y7 s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YnH s t tx.
Proof.
intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&_&Rows&_&Group&_)Own Size Low Write.
split;[unfold Yj;apply Write;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybn s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yj s tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;auto).
pose proof(Ycw s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yj;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End Qb31.
Module Qb32.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QiG QBD.
Theorem Yeoa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top packet bytes:mapped s ->YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n hp) ->Yo s hp ->Yo t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Stop Grow Inside Fit Dom Byte Global Name Keep.
pose proof(YeFf s bs pl rows n bo arr tx log buf cell dir floor(w2n hp)packet bytes Catalog Inside)as Pre.
unfold Ymf.
eapply(Yeb5 s t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h parts records zones=>forall b len,Yen s h dir parts records zones b len ->YV b len packet bytes));[exact Pre|exact Dom|exact Byte|exact Global|].
intros h parts records zones old fresh Dir Regions Rows Group Sep Away.
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeb3 s t hp top dir parts records zones packet bytes Dir M Dom Byte Stop Grow Inside Fit Name
ltac:(intros b len P a[L U];apply Keep;pose proof(Ynk s hp dir parts records zones Dir b len P);lia))as(Post&Region).
exists top,(Ypn parts hp top),records,zones;split;[lia|split].
- unfold Ypc;split;[intros;now left|split;[intros;now left|intros b len Witness;now left]].
- split;[exact Post|split;[|exact Region]].
intros b len a((q&cap&Known&Lower&Upper) &_) [L U];apply Keep;pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia.
Qed.
End Qb32.
Module Qb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae.
Lemma Y6P {F}(s en:state 64 F)packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns:mapped s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) ->Y7 en bs tx msg fence first(Yah owns packet stop) /\
Ymf en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).
Proof.
intros M Tables Catalog Layout Span96 Keys.
destruct Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yd01 s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
split;[apply YAE;exact Reservation|].
eapply(Yeoa s en bs pl rows n bo arr tx log buf cell dir floor packet stop packet(w2n stop-w2n packet)M _ Heap Top ltac:(lia) (N.le_refl _)ltac:(lia)Dom Byte(Keys _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (Keys _(or_intror(or_intror(or_introl eq_refl))))Keep).
Unshelve.
pose proof(YeFb s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)Catalog)as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yo in H,Heap;rewrite Heap in H;injection H as<-.
exists packet,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeFY s packet dir parts records zones(w2n packet)Dir(N.le_refl _)).
Qed.
End Qb33.
Module QiL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP.
Lemma Ygb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Yl t=Yl s ->Y7 s bs tx msg fence first owns/\Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Y7 t bs tx msg fence first owns/\Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)].
assert(Move:forall h reg rs,Yc1 s h reg rs ->Yc1 t h reg rs).
{ intros h reg rs G;eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try exact(Yuc s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QiL.
Module QZa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL.
Lemma YrG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Yl t=Yl s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)].
assert(Move:forall h reg rs,Yc1 s h reg rs ->Yc1 t h reg rs).
{ intros h reg rs G;eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- _/\ YAN _ _ _ _ _ _=>split;[exact Packet|eapply Yeb8;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yuc s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QZa.
Module Qb34.
Import Base.
Import panSem.
Import QY QaH Qa9 Qb9 QaI Qas QaQ Qae QaW.
Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:List.Forall2 P xs ys ->List.In x xs ->exists i y,List.nth_error xs i=Some x/\List.nth_error ys i=Some y/\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros[<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i&y&Left&Right&Good);exists(S i),y;auto.
Qed.
Theorem Yeob {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec peer chosen other:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->List.In spec tx_rows ->List.In peer tx_rows ->spec<>peer ->Yj s tx(record_offset spec)=Word(Yx chosen) ->Ybd s hp chosen ->Yj s tx(record_offset peer)=Word(Yx other) ->Ybd s hp other ->Yaw(YZ other)chosen.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&Unique&_)Heap Member Peer Distinct Field Ready Cell Row.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
set(members:=(old++fresh)++warm)in*.
assert(Chosen:forall tag row i r,List.nth_error fresh i=Some row ->YaR s tx tag row ->Ybd s hp r ->Yj s tx(record_offset tag)=Word(Yx r) ->row=r/\List.In row members).
{ intros tag row i r At((_&Bound) &_&_)Good WordAt.
assert(InRow:List.In row members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At. }
split;[|exact InRow].
apply(Ya8 s hp hp row r(proj1(proj1 Group row InRow))Good).
rewrite WordAt in Bound;now injection Bound. }
destruct(row_at_index _ _ _ spec Tx Member)as(i&selected&AtSpec&AtSel&Binding).
destruct(row_at_index _ _ _ peer Tx Peer)as(j&kept&AtPeer&AtKept&Other).
destruct(Chosen spec selected i chosen AtSel Binding Ready Field)as(-> &InSel).
destruct(Chosen peer kept j other AtKept Other Row Cell)as(-> &InOther).
apply(proj2 Group chosen other InSel InOther);intro Equal.
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique;apply NoDup_app_remove_l in Unique.
assert(AtChosen:List.nth_error(map Yx fresh)i=Some(Yx chosen)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtOther:List.nth_error(map Yx fresh)j=Some(Yx other)).
{ rewrite List.nth_error_map,AtKept;reflexivity. }
assert(InRange:(i<length(map Yx fresh))%nat).
{ apply List.nth_error_Some;rewrite AtChosen;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)Unique i j InRange);congruence).
subst j;rewrite AtSpec in AtPeer;injection AtPeer as ->;contradiction.
Qed.
End Qb34.
Module QSn.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key YeI3)(functions guestAst) &&keeps_key key YeI3 setter)[strlit "bs";strlit "ts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YB9 {F}(s t:state 64 F)rv:mapped s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->forall key,List.In key[strlit "bs";strlit "ts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros M Run key I;pose proof((proj1(forallb_forall _ _))block_set_keeps_records key I)as B;apply Bool.andb_true_iff in B as[E K];exact(Yar _ _ E(_,s)(proj1 M)K _ _ Run). Qed.
Definition Yeoc {F}(s:state 64 F)tx br owns key:=Yb6(record_key_size br)owns key \/exists tr src,List.In tr tx_rows/\record_key_size br=record_key_size tr/\Yj s tx(record_offset tr)=Word src/\Yh6 s src key.
Lemma Yeod {F}(s:state 64 F)hp tx br owns key small peers dst fresh:Yeoc s tx br small key ->Yau dst=record_key_size br ->
(forall b len,small b len ->owns b len) ->List.Forall2(YaR s tx)tx_rows fresh ->
(forall r,List.In r fresh ->List.In r peers/\Ybd s hp r) ->Yb6(Yau dst)(Ym0 owns peers)key.
Proof.
intros[(Fit&Q)|(tr&src&Tin&Sz&Slot&Key)]Width Cover Rows Member.
- rewrite Width;split;[exact Fit|intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(Cover b len R))C)].
- destruct(Ybn s tx _ _ tr Rows Tin)as(pre&r&post&Eq& ((_&S) &Size&_)).
destruct(Member r ltac:(rewrite Eq;apply in_elt))as(Peer&Ready).
rewrite Slot in S;injection S as EqSrc;subst src.
exact(YeIT s hp owns peers dst r key Ready Peer ltac:(congruence)Key).
Qed.
Theorem Yeoe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->Yeoc s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybn s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeHv s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybd s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(Yeod s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeIa s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YB9 s t ret M Run)as Gl.
exists top,(pre++YdD target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YUA t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:((pre++YdD target arrays::post)++fresh)++warm=pre++YdD target arrays::tail)by(unfold tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yeof {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yh6 s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros owns M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(Yeoe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- right;exists tr,src;auto.
Qed.
End QSn.
Module Qtn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QTe QWn QcQ Qb1 QaW QaQ Qd4 Qbq QaH Qas QbA Qbo Qae QZ QcK QY QU Qac.
Open Scope N_scope.
Definition storage_before {F}(s:state 64 F)(tx fence:word64):=exists tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yan s tx 32 tab/\Yd7 s tab/\
w2n tx+72<=w2n tab/\w2n tab+88<=w2n fence.
Lemma Y8Q {F}(s:state 64 F)tx fence:storage_before s tx fence ->Y29 s.
Proof. intros(tab&T&Slot&R&_);exists tx,tab;auto. Qed.
Theorem YDo {F}(s t:state 64 F)tx fence:storage_before s tx fence ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(tab&Ts& (Dom&Field) &Root&Below&End)D G Keep.
exists tab;split;[now rewrite G|split;[split;[now rewrite D|]|split;[|auto]]].
- unfold Yj in*;rewrite Keep;[exact Field|rewrite Yq by(pose proof(w2n_lt fence);lia);lia..].
- unfold Yd7,Yj in*;rewrite Keep;[exact Root|rewrite Yq by(pose proof(w2n_lt fence);lia);lia..].
Qed.
Theorem Yeog {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence tab:Ya1 s bs pl rows n bo arr tx log builder ->Yo s fence ->w2n tx+72<=w2n tab ->YhJ tx tab s ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(h&os&fs&Hp&_&_&_&_&_&Ts&_&Tx&_&Gr&_)H Low(Slot&Root)D G K.
pose proof(eq_trans(eq_sym Hp)H)as E;injection E as<-.
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(unfold tx_rows,spec;cbn[List.In];tauto).
destruct(Ybn s tx _ fs spec Tx Member)as(xs&q&ys&Eq& (Dom&Field) &_).
change(Yj s tx 32=Word(Yx q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(In:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yde s h q(Yx q)88(proj1(proj1 Gr q In))ltac:(left;auto))as(_&Bound).
apply(YDo s t tx h);[|exact D|exact G|exact K].
exists tab;split;[exact Ts|split;[split;[exact Dom|exact Slot]|split;[exact Root|split;[exact Low|]]]].
now rewrite Addr.
Qed.
End Qtn.
Module QZX.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QSn Qn0.
Definition Yeoh {F}(s:state 64 F)spec dst:=List.In(record_offset spec)[8;24;40;56] \/forall hp row,Yo s hp ->Yx row=dst ->Ybd s hp row ->YaB s hp row.
Theorem Yeoi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In spec tx_rows ->Yeoh s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybd s h r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&_&CatalogT&_&Strong&_)Tin Supported D Fit Query ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybn s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:YaB s hp target).
{ destruct Supported as[Offset|AtTarget];[|apply AtTarget;congruence].
destruct(YeHv s tx _ _ spec CatalogT Tin)as(q&I& (_&Slot) &_).
pose proof(Strong q(in_or_app _ _ _(or_intror I))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot))))as Ready.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Ready)Rt);congruence).
now subst q. }
assert(Q:forall x,Ycz key(Yau target)x ->exists b len,Ym0 owns(front++tail)b len/\YB b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeIa s t hp owns front target tail key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yhx s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YB9 s t ret M Run)as Gl.
exists top,old,(pre++YdD target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YUA t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdD target arrays::post))++warm=front++YdD target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yeoj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybd s h r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof. intros Bs Tx Fence Map Runtime Cat In Offset;apply(Yeoi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence Map Runtime Cat In(or_introl Offset)). Qed.
End QZX.
Module QTJ.
Import Base.
Import words.
Import panSem.
Import QFE QZX Qb9 Qas QaW Qa9 Qa3 QaQ QU QY QaH Qbq Qac Qae QbA Qaq Qcj.
Open Scope N_scope.
Definition YvG:=Build_record_table 16 20 24 32.
Definition YPt {F}(s:state 64 F)tx fence:=exists row,Yj s tx 16=Word(Yx row) /\YaB s fence row.
Lemma Yeok {F}(s:state 64 F)bs tx fence:Y9y s bs tx fence ->YPt s tx fence.
Proof.
intros(os&fs&_&Tx&Ready).
assert(In:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fs _ Tx In)as(pre&row&post&E& (_&Field) &_).
exists row;split;[exact Field|apply Ready,in_or_app;right;rewrite E;apply in_elt].
Qed.
Lemma YU0 {F}(s t:state 64 F)tx fence:YPt s tx fence ->memaddrs t=memaddrs s ->be t=be s ->Yj t tx 16=Yj s tx 16 ->
(forall row,Yj s tx 16=Word(Yx row) ->YaB s fence row ->forall b len a,YZ row b len ->YB b len a ->memory t a=memory s a) ->YPt t tx fence.
Proof.
intros(row&Field&Ready)D B Slot Keep;exists row;split;[now rewrite Slot|].
pose proof(Keep row Field Ready)as Cells;destruct Ready as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfL s t fence fence _ _ _(table_lanes row)_ Live(N.le_refl _)W eq_refl D B Cells).
Qed.
Lemma Yeol {F}(s:state 64 F)tx fence dst:YPt s tx fence ->Yj s tx 16=Word dst ->
(forall hp,Yo s hp ->w2n fence<=w2n hp) ->Yeoh s YvG dst.
Proof.
intros(row&Field&Ready)Slot Floor;right;intros hp item Ptr Addr Reusable.
assert(E:item=row).
{ apply(Ya8 s hp fence item row Reusable);[apply YaQ;exact Ready|congruence]. }
subst item;destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s s fence hp _ _ _(table_lanes row)_ Live(Floor hp Ptr)W eq_refl eq_refl eq_refl).
intros;reflexivity.
Qed.
End QTJ.
Module Qb35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Import QSn Qtn QcQ QaxY.
Import pan_commonProps.
Theorem Yeom {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret peer j kept prior:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->List.nth_error tx_rows j=Some peer ->(if in_block then True else row<>peer) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->Yj s tx(record_offset peer)=Word(Yx kept) ->Ybd s prior kept ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall b len a,YZ kept b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Index Different Slot Field Kept M T K V Run.
destruct(Ybn s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs&q&ys&Eq& (_&Sl) &_&Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Ya8 s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yx target=dst/\table_stride target=record_stride row).
{ destruct in_block.
- destruct(Ybn s bs _ old row Block Member)as(pre&target&post&Eq0& (_&Cell) &_&Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq0;apply in_elt|auto].
- destruct(Ybn s tx _ fresh row Tx Member)as(pre&target&post&Eq0& (_&Cell) &_&Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq0;apply in_elt|auto]. }
assert(Distinct:dst<>Yx q).
{ rewrite map_app in ND;apply NoDup_app_remove_r in ND.
destruct in_block.
- destruct(Ybn s bs _ old row Block Member)as(pre&target&post&Old& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as ->;rewrite Old,<-app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx target)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;rewrite Eq;apply in_elt.
- destruct(List.In_nth_error _ _ Member)as(i&I).
destruct(YDQ _ _ _ i row Tx I)as(u&U& (_&Su) &_).
destruct(YDQ _ _ _ j peer Tx Index)as(v&Vv& (_&Sv) &_).
rewrite Slot in Su;rewrite Field in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in ND;apply NoDup_app_remove_l in ND;intro Same.
assert(E:i=j).
{ apply(proj1(List.NoDup_nth_error _)ND i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,Vv;cbn;congruence. }
subst i;rewrite Index in I;injection I as<-;apply Different;reflexivity. }
destruct Selected as(target&It& <- &Size).
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.
intros b len a Seg Cell.
destruct Rq as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L&Len&Hi).
exact(Ykr s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi(proj1(Yfk _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.
Import QTJ Qcj QmQ.
Theorem Yeon {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
(if in_block then True else row<>YvG) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YPt s tx fence ->Yj t tx 16=Yj s tx 16 ->YPt t tx fence.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YU0 s t tx fence Seed D B Field);intros item Cell Ready.
exact(Yeom s t bs tx msg fence first owns in_block row dst key value ret
YvG 1%nat item fence R Member eq_refl Diff Slot Cell(YaQ s fence item Ready)M T K V Run).
Qed.
Theorem Yeoo {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->YPt s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->YPt t tx fence.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own Seed D B Keep.
apply(YU0 s t tx fence Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h fence q r Rq(YaQ s fence r Ready)).
change(Yj s tx 16=Word(Yx q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yde s fence r b len Ready Seg)as(L&H).
unfold YV in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
End Qb35.
Module QDp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Import QSn Qtn QcQ QaxY.
Import pan_commonProps.
Import QTJ Qb35 QFE Qc0 Qbo.
Definition Yvd {F}(s:state 64 F)tx fence:=storage_before s tx fence/\YPt s tx fence.
Lemma Yeop {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yvd s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->Yvd t tx fence.
Proof.
intros R Own(S&A)D B G Keep;split.
- pose proof R as(h&os&fs&ws&_&_&_&H&_).
apply(YDo s t tx fence S D G);intros;apply Keep;lia.
- exact(Yeoo s t bs tx msg fence first owns R Own A D B Keep).
Qed.
Lemma Yeoq {F}(site route:state 64 F)ls tx msg bs fence first packet stop owns:storage_before site tx fence ->Y9y site bs tx fence ->YaT site bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yvd route tx fence.
Proof.
intros S Cold Own Prefix Frame Room;pose proof Own as(h&os&fs&ws&_&_&_&_&_&MF&_).
destruct Frame as[H T A Span BG TG Dom Byte Keep].
refine(Yeop site route bs tx msg fence first owns(YAE site bs tx msg fence first owns Own)Prefix(conj S(Yeok site bs tx fence Cold))Dom Byte TG _).
intros a L Bound;apply Keep;lia.
Qed.
Lemma Yeor {F}(s t:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->Yvd s tx fence ->table_heap_frame s t h top ->Yvd t tx fence.
Proof.
intros(h0&os&fs&ws&Ptr&_&_&_&TxFit&MF&FF&FH&_) (Storage&Account)
[H T A Span BG TG Dom Byte Keep].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- apply(YDo s t tx fence Storage Dom TG);intros;apply Keep;lia.
- apply(YU0 s t tx fence Account Dom Byte).
+unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
+intros row Field Ready b len a Seg[Lo Hi];apply Keep;destruct(Yde s fence row b len Ready Seg);lia.
Qed.
End QDp.
