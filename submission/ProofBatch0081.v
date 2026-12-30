From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0073 ProofBatch0038 ProofBatch0028 ProofBatch0036 ProofBatch0040 ProofBatch0021 ProofBatch0023 ProofBatch0009 ProofBatch0046 ProofBatch0039 ProofBatch0025 ProofBatch0032 ProofBatch0024 ProofBatch0022 ProofBatch0047 ProofBatch0054 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0035 ProofBatch0063 ProofBatch0062 ProofBatch0026 ProofBatch0034 ProofBatch0078 ProofBatch0058 ProofBatch0043 ProofBatch0045 ProofBatch0049 ProofBatch0029 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0053 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0060 ProofBatch0041 ProofBatch0069 ProofBatch0066 ProofBatch0079 ProofBatch0067 ProofBatch0072 ProofBatch0061 ProofBatch0059 ProofBatch0077 ProofBatch0065 ProofBatch0064 ProofBatch0076.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list extra.
Module Q6e.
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
Import Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm Qph QLC QRY Q5Q.
Lemma Yf65 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~YVh nodes next a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Dist&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
pose proof Ranges as(_&NodeRoom&_).
assert(Small:cap+2<dimword 64)by lia.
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
assert(LayoutP:YmN pre tab keys nodes order pos size stride cap).
{ unfold YmN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YeWU pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ix ltac:(lia)LayoutP Tail a Above Out Entry CountDist).
Qed.
End Q6e.
Module Q6M.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QaP QcH.
Definition Yf66(tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=>
(w2n keys+w2n idx*stride<w2n a+8/\w2n a<w2n keys+w2n idx*stride+size) \/YVh nodes idx a \/a=Yfq order pos \/exists i,List.In i[24;56;64] /\a=(tab+n2w i)%w.
Lemma Yf67 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->YvQ(Yf66 tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yfh val Shape)as(w& ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbK pre post _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(Yf65 entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+intro X;apply Apart;right;now left.
+intro X;apply Apart;right;right;now left.
+intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem Yf68 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YvQ(Yf66 tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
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
assert(Layout0:YmN st0 tab keys nodes order pos size stride cap)by(change(YmN z tab keys nodes order pos size stride cap);unfold YmN,Yan,Yj;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yf67 st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Q6M.
Module QyQ.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Definition YrW(tab keys nodes ord parent:word 64)stride cap:=scratchStart<=w2n ord/\ w2n ord+(cap+1)*8<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n keys/\
w2n keys+(cap+1)*stride<=w2n tab/\w2n tab+88<=w2n parent.
Lemma Yf69 tab keys nodes ord parent stride cap:YrW tab keys nodes ord parent stride cap ->YeWO tab nodes ord cap/\YV tab 88 keys((cap+1)*stride).
Proof. intros(_&O&N&K&H);pose proof(w2n_lt parent);unfold YeWO,YV;repeat split;lia. Qed.
Lemma Yf6A tab keys nodes ord parent idx pos size stride cap:YrW tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->forall a,Yf66 tab keys nodes ord idx pos size stride a ->scratchStart<w2n a+8/\w2n a<w2n parent.
Proof.
intros(Low&O&N&K&H)I J Len a[Copy|[Node|[->|(i&In& ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i&In& ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yri _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite Yba3,Yq by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
Qed.
Theorem Yf6B {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YrW tab keys nodes ord parent 24 cap ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->Yan s tab 0(n2w 20) ->Yan s tab 8(n2w 24) ->Yan s tab 32 keys ->Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 ord ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->exists W,Yin P W/\YvQ W(memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(Yf66 tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(Yf6A tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia)ltac:(lia)a W);destruct(Band a Read);lia.
- apply(Yf68 s t tab idx 20 24 keys nodes ord pos cap(panSem.Word value)ret M T V Root Head I J);[|exact Run].
destruct(Yf69 _ _ _ _ _ _ _ Layout)as(Ranges&Apart);pose proof Layout as(_&_&_&K&_).
unfold YmN;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QyQ.
Module Qb9Q.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QaP QcH Q5Q QayO QgZ QaBh.
Definition Yf6C {F}(s:state 64 F)tab idx size stride keys nodes order pos cap:=YmN s tab keys nodes order(pos+n2w 1)%w size stride cap/\
Ydh s tab(n2w 0) (idx+n2w 1)%w cap stride/\Yj s tab 56=panSem.Word idx/\
YkP s nodes idx 24(n2w size*n2w 8)%w/\ memory s(Yfq order pos)=panSem.Word idx.
Lemma Yf6D {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->Yf6C t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YeWW entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag&Ord& -> &Gl&Hd&Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbK pre post _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&New&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->Yan z tab off w ->Yan post tab off w).
{ intros off w B D[Valid Old];split;[rewrite Dom;exact Valid|unfold Yj;rewrite Else;[exact Old|]].
intro Eq;apply Yds in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(Yf6C post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges&Apart&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
destruct(YeWP tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH&OH&_).
split;[unfold YmN;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link&In);split;[unfold Yft;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem Yf6E {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf6C t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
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
assert(Layout0:YmN st0 tab keys nodes order pos size stride cap)by(change(YmN z tab keys nodes order pos size stride cap);unfold YmN,Yan,Yj;rewrite Dom,Mem;exact Layout).
exact(Yf6D st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qb9Q.
Module QzS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qmk QaAo Qy5 Qxa Qeo Qef QY QZ Qae QQ QU QaP QN QT QaH QRY Q6e QdO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition Yth(a base:word 64)len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition YFl(a tab keys nodes order:word 64)stride cap:=Yth a tab 88/\Yth a keys((cap+1)*stride) /\Yth a nodes((cap+1)*32) /\Yth a order((cap+1)*8).
Definition Y6E(tab keys nodes order:word 64)stride cap:=w2n tab+88<=dimword 64/\w2n keys+(cap+1)*stride<=dimword 64/\w2n nodes+(cap+1)*32<=dimword 64/\w2n order+(cap+1)*8<=dimword 64.
Lemma Yf6F(a tab:word 64)off:off+8<=88 ->w2n tab+88<=dimword 64 ->Yth a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold Yth in S;rewrite Yq in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64)cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->w2n(YbQ nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold YbQ,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64)cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->w2n(Yfq order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold Yfq,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma Yf6G(a nodes i:word 64)cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->Yth a nodes((cap+1)*32) ->a<>YbQ nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold Yth in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma Yf6H(a nodes i:word 64)cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->Yth a nodes((cap+1)*32) ->~YVh nodes i a.
Proof. intros I R S(k&In&E);apply(Yf6G a nodes i cap k I ltac:(cbn in In;lia)R S E). Qed.
Lemma Yf6I(a order pos:word 64)cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->Yth a order((cap+1)*8) ->a<>Yfq order pos.
Proof. intros I R S E;subst a;unfold Yth in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.
 
 
 
Lemma Yf6J {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64)size stride cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Y6E tab keys nodes order stride cap ->YFl a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R&Rk&Rn&Ro)(S&Sk&Sn&So).
pose proof Layout as(_&_&_&Width&_).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(Yf65 s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold Yth in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(Yf6H a nodes next cap Ix Rn Sn).
- exact(Yf6I a order pos cap ltac:(lia)Ro So).
- exact(Yf6F a tab 24 ltac:(lia)R S).
- exact(Yf6F a tab 64 ltac:(lia)R S).
Qed.
End QzS.
Module Qb9R.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QyQ Q1a Q27 QaAo QayO Qb9Q.
Definition Yf6K(parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma Yf6L tab keys nodes ord parent idx pos a:YrW tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->Yf6K parent a ->
~Yf66 tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(Yf6A tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia)a W);unfold Yf6K in Outside;lia. Qed.
Lemma Yf6M {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:YrW tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->forall a,Yf6K parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(YbXp s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w&_&In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off[0;8;16;24] ->a<>YbQ nodes i(n2w off)).
{ intros i off B O Eq;apply(Yf6L _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(Yf6L _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold YP8 in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=YbQ nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
End Qb9R.
Module Qb9S.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QyQ Q1a Q27 QaAo QayO Qb9Q Qb9R Qx4.
Theorem Yf6N {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:YrW tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->YEd s tab ni(n2w 4) ->Yan s tab 40 nodes ->code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->forall a,Yf6K parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbWZ entry z tab nodes ni(n2w 4)bit id Code eq_refl eq_refl Head BI Ns Call)as(-> &Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~YVh nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,YTM by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydj _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply Yds in Eq;[discriminate|reflexivity|reflexivity].
- intros(off&In&Eq);destruct(Yf69 _ _ _ _ _ _ _ Layout)as(Ranges&_).
apply(proj1(YeWP _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf6M pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try exact Outside;try(apply Yat;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(Yf6L _ _ _ _ _ ni ni a Layout BI BI Outside).
+right;right;right;exists 64;split;[cbn;auto|exact Bad].
+right;now left.
Qed.
End Qb9S.
Module Qb9T.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QyQ Q1a Q27 QaAo QayO Qb9Q Qb9R Qb9S.
Theorem Yf6O {F}(s t:state 64 F)tab keys nodes ord parent bit value ret:YrW tab keys nodes ord parent 24 4 ->Yf6C s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")(n2w 1) ->Ya s(strlit "p")(n2w 0) ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->forall a,Yf6K parent a ->memory t a=memory s a.
Proof.
intros Region(Lay&Head&Root&Tag&Ord)M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(YmN s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(Ydh s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(YeWW entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_&_& -> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Alloc:YEd pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf6N pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try(change(3<=4);lia);try(change(2<=4);lia);try(change(1<=4);lia);try(change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply YaS;try(apply Yat;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(Yf6L _ _ _ _ _(n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia)Outside)as Out.
apply(Yf65 entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+intro Hit;apply Out;right;now left.
+intro Hit;apply Out;right;right;now left.
+intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End Qb9T.
Module Qb9U.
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
Import QT QN QU QaY Qaw QnO Qgy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Qak QaG QaL QY Qa5 QaC Qg1.
Definition Yf6P {F}(s:state 64 F)(fp sp:word 64):=FLOOKUP(globals s)YAv=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition Yf6Q {F} (need:bool)names p:=forall(s t:state 64 F)tab fp sp ret,code s=Yh ->Yf6P s fp sp ->Ya s(strlit "t")tab ->YCu names s ->
(need=true ->Yj s tab 24=panSem.Word(n2w 0)) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 24=panSem.Word(n2w 0).
Lemma Yf6R {F} need names off e p:off<>n2w 24 ->scalar_field names e=true ->
@Yf6Q F need names p -> @Yf6Q F need names(Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(YaAJ _ _ _ Sc V)as(v&E).
destruct(YaAK _ _ _ _ _ _ _ _(Ybe _ _ _ _ T)E Run)as(u' &L&G&O&R').
 
assert(Cu:code u'=Yh)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold Yf6P in*;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold Yj;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma Yf6S {F} names p:@Yf6Q F true names p ->
@Yf6Q F false names(Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&R).
destruct(YbK s u _(Const(n2w 0))_(n2w 0) (Ybe _ _ _ _ T)eq_refl Put)as(_&New&_).
destruct(Ybl _ _ _ _ Put)as(L&G).
apply(Tail u t tab fp sp ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C));try exact R.
- unfold Yf6P in*;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma Yf6T {F} need names k e p:k<>strlit "t" ->Yav4 e=true ->
@Yf6Q F need(k::names)p ->@Yf6Q F need names(DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C(Fp&Sp&Ord)T V Z Run.
destruct(Yav6 _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u&last&ptr&bytes&_&L&Mem&Cu&Gu&Low&_&Mt&_&R).
unfold Yj;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold Yf6P;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence||exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold Yj;rewrite Mem;apply Z,H.
Qed.
Lemma Yf6U {F} names:@Yf6Q F true names(panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite T in Run;destruct(_<=?_)in Run;[injection Run as<- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem Yf6V {F}:@Yf6Q F false table_names table_fields.
Proof.
repeat first[apply Yf6S|apply Yf6R;[vm_compute;discriminate|reflexivity|]
|apply Yf6T;[discriminate|reflexivity|]|apply Yf6U].
Qed.
End Qb9U.
Module QLs.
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
Import QT QN QU QaY Qaw QnO Qgy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Qb9U QY Qak.
Import Parameters.
Import QyQ QaG QaL Qa5 Qg1.
Definition Y23(keys nodes ord:word 64):list(N*word 64):=
[(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->forall i,i<88 ->off<88 ->Yj u tab i=if N.eq_dec i off then panSem.Word val else Yj s tab i.
Proof.
intros T V E i Small Off;destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ T)V E)as(_&New&Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply Yds in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in*;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_|-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_|-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(YcO _ _ _ _ _ _ run)as(next&put&tail);lazymatch type of put with evaluate(Store _ ?rhs,?st)=_=>pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;destruct(Ybl _ _ _ _ put)as(loc&gl);pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
End QLs.
Module QJ2.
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
Import QT QN QU QaY Qaw QnO Qgy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Qb9U QY Qak.
Import Parameters.
Import QyQ QLs QdO QaH Qaw QQ QZ QaL Qeo.
Definition Yf6W {F}(s:state 64 F)tab parent:=exists keys nodes ord,YrW tab keys nodes ord parent 24 4/\
forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj s tab i=panSem.Word w.
End QJ2.
Module Q3o.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QJ2 QLs QyQ QaBL Qbl Qap.
Import alignment.
Lemma Yf6X {F}(s t:state 64 F)tab ret:mapped s ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&_).
change(eval s(panLang.Load One(increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(Ybe s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply YbYY;rewrite<-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem Yf6Y {F}(s t:state 64 F)parent tab key value ret P:mapped s ->YH parent ->Yf6W s tab parent ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->exists W,Yin P W/\YvQ W(memory s)(memory t).
Proof.
intros M Fr(keys&nodes&ord&Layout&Cells)T K V Run Band.
assert(Ftab:YH tab).
{ pose proof(Yf6X s t tab ret M T Run)as Al;destruct Fr as(_&Roof&_);destruct Layout as(Lo&A&B&C&End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y23 keys nodes ord) ->Yan s tab i w).
{ intros i w Small Div In;exact(conj(Ycg s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yf6B s t tab keys nodes ord parent(n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End Q3o.
Module Qb9V.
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
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBp QZv QwP Qac.
Import Parameters.
Import Qb9T QyQ Qb9R Qb9Q QRY Q3o QaBL Qbl.
Lemma Yf6Z {F}(s:state 64 F)tab keys nodes ord parent:mapped s ->YH parent ->YrW tab keys nodes ord parent 24 4 ->Yf6C s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->Yan s tab 56(n2w 1).
Proof.
intros M Fr Region((_&_&_&_&_&_&Len&_) &_&Root&_).
split;[|exact Root].
assert(Ftab:YH tab).
{ destruct Fr as(_&Roof&_);destruct Region as(Lo&A&B&C&End);split;[lia|split;[lia|]].
apply YbYY;rewrite<-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(Ycg s tab 56 M Ftab ltac:(lia)eq_refl).
Qed.
Theorem Yf6a {F}(s t:state 64 F)tab keys nodes ord parent d value ret:YrW tab keys nodes ord parent 24 4 ->YH parent ->Yf6C s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->w2n d<160 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->forall a,Yf6K parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_&_&_&_&_&_&_&_&_&Ns&_) &_&_&Tag&_).
pose proof(Yf6Z s tab keys nodes ord parent M Fr Region State)as Root.
destruct(YbaP s t YjH nodes(n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia)
(Ydj _ _ _ _ T(proj1 Ns)(proj2 Ns))(Ydj _ _ _ _ T(proj1 Root)(proj2 Root))Run)as(u&fin&N&P&Frame&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Frame;exact M).
assert(Su:Yf6C u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(Yf6C(Yl u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Frame.
apply(Yf6O u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold Ya;match goal with|- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));assumption end.
Qed.
End Qb9V.
Module Qb9W.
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
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBp QZv QwP Qac QaCG QaC7 QaCH QMB QJk Qb9V Qb9R QyQ Qb9Q QRY QaC3.
Theorem Yf6b {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:YrW tab keys nodes ord parent 24 4 ->YH parent ->Yf6C s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yok=Some(ValWord a) ->Ya s(strlit "klen")(n2w 20) ->Ya s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->forall x,Yf6K parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(YbbK s t a b 20 ret M B A Len(or_introl eq_refl)Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Small&New&Frame)].
all:change(memory(Yl t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_&_&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(Ybas pre fin nodes(n2w 1)value ret(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact Leaf])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)).
intro Eq;apply(Yf6L _ _ _ _ _(n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia)ltac:(change(1<=4);lia)Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(Yf6a pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qb9W.
Module Qb9X.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac.
Import QRf QMB QgZ QjQ Qjl Qs6 QJk Qb9V Qb9R QyQ Qb9Q QRY Qb9W.
Theorem Yf6c {F}(s t:state 64 F)tab keys nodes ord parent key value ret:YrW tab keys nodes ord parent 24 4 ->YH parent ->Yf6C s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,Yf6K parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(Yf6Z s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as((_&_&_&_&_&_&Len&Str&Ks&Ns&_) &_&_&Tag&_).
assert(Tree:Yq8 s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Oe:Yq8 entry nodes(n2w 20*n2w 8)%w(fun i=>i=n2w 1)(fun _=>n2w(20*8)))by(rewrite word_mul_n2w;exact Tree).
destruct(YbXL entry z tab(n2w 20)nodes(n2w 1)_ _ val eq_refl Len Ns Root Oe eq_refl Call)as(leaf& -> &Valid&Terminal).
change(leaf=n2w 1)in Valid;subst leaf.
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")(n2w 1))by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Yms eval]in End;rewrite L in End.
change(evaluate(Yrd,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Yok=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:Yf6C st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(Yf6C(Yl st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(Yl s)a);rewrite<-F0.
apply(Yf6b st0 last tab keys nodes ord parent(keys+n2w 1*n2w 24)%w key value ret Region Fr S0(YQ _ entry _ _ Call M)).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End Qb9X.
Module Qb9Y.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QgZ Qos QAQ Qeo Qbc Q4I QIp Qa1 Ql2 QbM Qgu Qa34 QcJ.
Import QaAu QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QgZ Qos QAQ Qeo Qbc Q4I QIp Qa1 Ql2 QbM Qgu Qa34 QcJ.
Import QRf QOB QgQ QZv QcQ Qay QaY QaH QwP Qac.
 
Definition Yp1 {F} (s:state 64 F)nodes bits(live:word 64->Prop) (tag:word 64->word 64) :=forall i,live i ->YkP s nodes i 24(tag i) /\ w2n(tag i)<=w2n bits/\
(tag i<>bits ->exists l h,YkP s nodes i 8 l/\ YkP s nodes i 16 h/\ live l/\ live h).
Lemma Yf6d {F} (s t:state 64 F)nodes bits live tag i:Yp1 s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->evaluate(YAw,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf/\ (leaf=n2w 0 \/tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YAw with(While(YBM(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBM eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yk8 res=true ->exists child,live child/\ Ya u(strlit "n")child/\
Yp1 u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH).
destruct(YaYZ(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;split;[assumption|split;[apply YaS|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWu _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YbXJ(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
Theorem Yf6e {F} (s t:state 64 F)tab bytes nodes root live tag ret:Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yp1 s nodes(bytes*n2w 8)%w live tag ->live root ->evaluate(Yi guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->exists i,ret=ValWord i/\ live i/\ (i=n2w 0 \/tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite(Ydj s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydj one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydj two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydv YAw(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y84(strlit "t")YAw eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(Yf6d entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf&L&Valid&Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
Theorem Yf6f {F} (s t:state 64 F)nodes bits live tag d:Yp1 s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->YbYM s live ->evaluate(Ysg,s)=(None,t) ->YbYM t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->O B D Cut(i&p&I&Live&P&Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YBM(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YIP,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yk8 res=true ->YbYM u live/\ Yp1 u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag&Width&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YabA(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH).
destruct(YabA(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:split;[lazymatch goal with|-YbYM(set_var _(ValWord ?child)_)_=>exists child,i end;split;[apply YaS|split;[assumption|split;[apply Yat;[discriminate|apply YaS]|auto]]]|].
all:split;[exact O|split];repeat(apply Yat;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions&Ou&Bu&Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as<-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(YbYL _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(YbYL _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
Theorem Yf6g {F} (s t:state 64 F)tail nodes root bits live tag d ret:Yp1 s nodes bits live tag ->live root ->Ya s(strlit "d")d ->w2n d<=w2n bits ->eval s(Yw4 40)=Some(ValWord nodes) ->eval s(Yw4 56)=Some(ValWord root) ->evaluate(YE1 tail,s)=(Some(panSem.Return ret),t) ->exists u fin,YbYM u live/\ Yl u=Yl s/\
(forall key,walk_preserves key Ysg=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ Yl fin=Yl t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Yw4 40)=Some v)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero&next& [= <-] &More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&fin&Read&E& ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Yw4 56)=eval s(Yw4 56))by(unfold Yw4;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabP s nodes root)in*.
destruct(Ydv _ _ _ _ _(@YacQ F)E)as(u&Loop&Tail).
assert(Pos:YbYM entry live).
{ exists root,(n2w 0);split;[apply YaS|split;[exact Live|split;[apply Yat;[discriminate|apply YaS]|auto]]]. }
exists u,fin;split.
- exact(Yf6f entry u nodes bits live tag d O ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])ltac:(repeat(apply Yat;[discriminate|]);exact D)Cut Pos Loop).
- pose proof(proj1(Y84(strlit "t")Ysg eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(Y84 key Ysg Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)key=FLOOKUP(locals entry)key)in K.
rewrite K;unfold entry,YabP;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qb9Y.
Module Qb9Z.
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
Import QU Qat QaE Qxa QeP QQ QbM Ql2 QgQ QY.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QyQ Q1a Q27 QaAo Qb9Q QzS Qb9S Qb9R Qb9T QayO QdO QOB QwP QgZ Qac QaCG QaC3 QMB QJk QRf Qou QuW Qef Qb9X Qb9Y.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Lemma Yf6h {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64)stride cap ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R&_&Rn&_)(S&_&Sn&_)BI BL BN BP T Ns I Lf N P Run.
destruct(YbXp s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w&_&In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->a<>YbQ nodes i(n2w off)).
{ intros i off B O;apply(Yf6G a nodes i cap off B ltac:(cbn in O;lia)Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(Yf6F a tab 56 ltac:(lia)R S).
unfold YP8 in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=YbQ nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
Lemma Yf6i {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64)stride cap ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YeWO tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->YEd s tab ni cw ->Yan s tab 40 nodes ->code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbWZ entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> &Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~YVh nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,YTM by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydj _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply Yds in Eq;[discriminate|reflexivity|reflexivity].
- intros(off&In&Eq);apply(proj1(YeWP _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf6h pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R&_&Rn&_);destruct Ap as(S&_&Sn&_).
apply Keep;[exact(Yf6F a tab 64 ltac:(lia)R S)|exact(Yf6H a nodes ni cap BI Rn Sn)].
Qed.
 
Lemma Yf6j {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64)size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeWW entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:YEd pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist&_&_&_&_&_&_&_&_&Ns&_).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf6i pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);try(rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply YaS;try(apply Yat;[discriminate|assumption]).
+rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(Yf6J entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.
 
Lemma Yf6k {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->Yp1 s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(Yw4 40)=Some(ValWord nodes) ->eval s(Yw4 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(Yf6g s t YjH nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:YmN u tab keys nodes ord pos size stride cap)by(change(YmN(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydh u tab(n2w 0)next cap stride)by(change(Ydh(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(Yf6j u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li)Bp Small Mu _ _ _ I P Tail).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
 
 
Lemma Yf6l {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->cap<dimword 64 ->size*8<dimword 64 ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yan s tab 40 nodes ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yok=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a \/(~(w2n next+1<=cap/\w2n pos<cap) /\exists f g d fin,w2n d<size*8/\evaluate(YE1 YjH,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(YbbK s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)];
[left;change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Ybas pre fin nodes leaf value ret(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)as(_&Keep).
destruct Room as(_&_&Rn&_);destruct Ap as(_&_&Sn&_).
exact(Keep a(Yf6G a nodes leaf cap 8 Bl ltac:(lia)Rn Sn)).
- destruct(classic(w2n next+1<=cap/\w2n pos<cap))as[(Nx&Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':YmN pre tab keys nodes ord pos size stride cap)by(change(YmN(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydh pre tab(n2w 0)next cap stride)by(change(Ydh(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Yp1 pre nodes(n2w size*n2w 8)%w live tag)by(change(Yp1(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf6k pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret
Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(Ydj _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf6m {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a \/~(w2n next+1<=cap/\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf6e entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Yms eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yrd,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a \/~(w2n next+1<=cap/\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 Yok=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(match Yf6l st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap
ltac:(change(YmN(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Small Bsz ltac:(change(Yp1(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B
ltac:(change(Yan(Yl st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yan(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End with|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qb9Z.
Module Q6N.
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
Import Qae Qg1 Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa0 Qap QdI Qi6 Qbb Qb9Z Qb9S Qb9R Qvk QxB QayO Qb9T QRY QOB QwP QgZ Qac QaCG QaC3 QMB QJk QRf Qou QuW Qef Qb9X Qb9Y QOa QaCO Qy5 Qnl QaN0 QaH Qmk QaDr QdO Qbc Qa5 QZ.
Import QaDs QlC QzS QgA Qbb QaG QaZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition Yf6n {F}(s:state 64 F)tab heap cap stride:=code s=Yh/\Ya s(strlit "t")tab/\Yxe s cap stride/\
Ya s(strlit "ncap")(n2w(2*cap)) /\Yo s heap/\w2n heap<=w2n Yz.
Lemma Yf6o {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->(forall s:state 64 F,Yxe s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->Yf6n s tab heap cap stride ->evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->exists next(w fin:state 64 F),Yf6n w tab next cap stride/\
(forall a,w2n Yz<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\
memory w(tab+n2w off)%w=panSem.Word heap/\w2n heap+(2*cap+1)*d<=w2n next/\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code&T&Loc&N&Hp&Limit)E.
destruct(YaZJ key _ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\Yxe u cap stride/\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yxe,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(Ydv _ _ _ _ _(Ymq(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(YeB off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAP(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbK _ _ _(Var Local key)_ _(Ybe v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yxe w cap stride)by(unfold Yxe,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.
Definition Yf6p {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->Yf6n s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yz<=w2n a ->(forall off,YGj off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma Yf6q {F} key off width q cap stride d:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->YGj off ->(forall s:state 64 F,Yxe s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@Yf6p F cap stride q ->@Yf6p F cap stride(YaaN key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(Yf6o key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)as(next&w&fin&Ew&Keep&_&_&End&Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma Yf6r {F}(s t:state 64 F)tab heap cap stride ret:Yf6n s tab heap cap stride ->evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_&T&_&N&_)E a A16 A80.
destruct(YcO _ _ _ _ _ _ E)as(u&First&Tail).
destruct(YtR _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeB 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybl _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbK _ _ _(Var Local(strlit "ncap"))_ _(Ybe _ _ _(n2w 80)Tu)Nu Put)as(_&_&Other2).
rewrite(Ypj _ _ _ Ret);cbn[memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma Yf6s {F}(s t:state 64 F)tab heap cap stride ret:Yf6n s tab heap cap stride ->evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_&T&_&N&_)E.
destruct(YcO _ _ _ _ _ _ E)as(u&First&Tail).
destruct(YtR _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeB 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybl _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbK _ _ _(Var Local(strlit "ncap"))_ _(Ybe _ _ _(n2w 80)Tu)Nu Put)as(_&Stored&_).
rewrite(Ypj _ _ _ Ret);cbn[memory empty_locals set_locals].
exact Stored.
Qed.
Lemma Yf6t {F} cap stride:@Yf6p F cap stride YaaO.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(Yf6r s t tab heap cap stride ret Entry E a);apply Apart;unfold YGj;lia.
Qed.
 
Theorem Yf6u {F}(s t:state 64 F)tab heap cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yz<=w2n a ->(forall off,YGj off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@Yf6p F cap stride YPK).
{ unfold YPK;apply(Yf6q _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YGj;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yf6q _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YGj;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yf6q _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YGj;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yf6t. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydj _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydj pre tab 8 _ Tp Ds S)in R;injection R as<-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yf6n,Yxe,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
 
Lemma Yf6v {F}(s t:state 64 F)tab heap cap stride idx:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 64 idx ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->Yan t tab 64 idx/\(forall cell,w2n Yz<=w2n cell ->
(forall off,YGj off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt(Dc&Cap) (Ds&Str) (Dn&Idx)Fit Large E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(Yf6u en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc Cap Ds Str Fit Large Body)as Keep.
split;[split|exact Keep].
- change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn.
- change(memory mid(tab+n2w 64)%w=panSem.Word idx);rewrite Keep;[exact Idx|rewrite Yq by lia;lia|].
intros off O Eq;apply Yds in Eq;unfold YGj in O;try lia;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yf6w {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yh ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)next cap stride ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yz<=w2n cell ->
(forall off,(YGj off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Lim Hi Rt Small Fit Large Run cell Above Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two Yz5=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yuy,two)=(None,u))in Guard.
destruct(Yf6v two u tab heap cap stride next Code T2 Hp Lim Hi Rt(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot&Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Guard));exact T2).
exact(eq_trans(YbjX u finish tab next ret Tu Slot End cell Dist)(Frame cell Above(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
exact(YbjX two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
 
Theorem Yf6x {F}(s t:state 64 F)tab heap cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists ns,memory t(tab+n2w 40)%w=panSem.Word ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yz.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydj _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydj pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf6n e0 tab heap cap stride).
{ unfold Yf6n,Yxe,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YPK in End.
destruct(Yf6o(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&w1&f1&E1&_&_&S1&End1&R1).
destruct(Yf6o(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&w2&f2&E2&_&Slot&S2&End2&R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n Yz<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
assert(Off:forall off,YGj off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply Yds in Eq;[lia|reflexivity|unfold YGj in O;change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yf6o(strlit "order")48(Const(n2w 8))YaaO cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&w3&f3&E3&K3&_&_&End3&R3).
rewrite<-R3,(Yf6r w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold YGj;lia]|apply Off;unfold YGj;lia|apply Off;unfold YGj;lia].
- destruct E2 as(_&_&_&_&_&L2);lia.
Qed.
 
Theorem Yf6y {F}(s t:state 64 F)tab heap cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yj t tab 80=panSem.Word(n2w(2*cap)) /\
(forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->Yj t tab off=Yj s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold Yj;apply(Yf6u s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite Yq by lia;lia.
- intros o G Eq;apply Yds in Eq;unfold YGj in G;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydj _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydj pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf6n e0 tab heap cap stride).
{ unfold Yf6n,Yxe,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YPK in End.
destruct(Yf6o(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&w1&f1&E1&_&_&_&End1&R1).
destruct(Yf6o(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&w2&f2&E2&_&_&_&End2&R2).
destruct(Yf6o(strlit "order")48(Const(n2w 8))YaaO cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&w3&f3&E3&_&_&_&End3&R3).
unfold Yj;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(Yf6s w3 f3 tab n3 cap stride ret E3 End3).
Qed.
Lemma Yf6z {F}(s t:state 64 F)tab heap cap stride next:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->Ydh s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->Ya t(strlit "t")tab/\Ydh t tab(n2w 0)next(2*cap)stride/\
(exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yz) /\
(forall cell,w2n Yz<=w2n cell ->(forall off,YGj off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf6y en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap&Keep).
destruct(Yf6x en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns&Ns&Lo&Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yf6u en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w/\Yj mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+exact(conj Dc Cap).
+rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
 
Theorem Yf70 {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yh ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydh t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\
(exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yz) /\
(forall cell,w2n Yz<=w2n cell ->(forall off,(YGj off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yuy,two)=(None,u))in Guard.
destruct(Yf6z two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)as(Tu&Hu& (ns& (Du&Su) &Lo&Up) &Frame).
destruct(Yabz u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbjX u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply Yds in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
 
Theorem Yf71 {F}(s t:state 64 F)tab heap cap stride next bit ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydh s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->w2n next<=2*cap ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(exists ns,Yan t tab 40 ns/\w2n ns+(2*cap+1)*32<=w2n Yz) /\
(forall cell,w2n Yz<=w2n cell ->Yth cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf70 entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)as(-> &_& (ns&Ns&_&Up) &Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yan pre tab 40 ns)by exact Ns.
destruct(YbbU pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id&_&Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
assert(Out:forall cell,w2n Yz<=w2n cell ->~YVh ns next cell).
{ intros cell High;apply(Yf6H cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yz<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YTM by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,YTM by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply Yf6F;[unfold YGj in O;lia|exact Rt|exact Apart].
Qed.
 
Theorem Yf72 {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydh s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->YjA cap stride ->YjK cap stride ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->w2n Yz<=w2n a ->Yth a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf71 entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)as(-> & (ns&Ns&Up) &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by exact(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
assert(Room:Y6E tab ns ns ns 32(2*cap))by(unfold Y6E;repeat split;lia).
assert(Ap:YFl a tab ns ns ns 32(2*cap))by(unfold YFl,Yth;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf6h pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.
 
Theorem Yf73 {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeWW entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &Gz&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
destruct Room as(Rt&Rk&Rn&Ro);destruct Ap as(St&Sk&Sn&So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf72 pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;try(rewrite Ni;lia);try lia;try apply YaS;try(apply Yat;[discriminate|assumption]).
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+exact Next.
+exact(proj1 Ns).
+unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(Yf6J entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.
Lemma Yf74 {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->Yp1 s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(Yw4 40)=Some(ValWord nodes) ->eval s(Yw4 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
destruct(Yf6g s t YjH nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:YmN u tab keys nodes ord pos size stride cap)by(change(YmN(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydh u tab(n2w 0)next cap stride)by(change(Ydh(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yo u heap)by(unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yf73 u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yf75 {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->w2n Yz<=w2n a ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yan s tab 40 nodes ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yok=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yf6l s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)as[Kept|(No&f&g&d&fin&Dsm&New&Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':YmN pre tab keys nodes ord pos size stride cap)by(change(YmN(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydh pre tab(n2w 0)next cap stride)by(change(Ydh(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Yp1 pre nodes(n2w size*n2w 8)%w live tag)by(change(Yp1(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yo pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf74 pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(Ydj _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New High).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf76 {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->w2n Yz<=w2n a ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf6e entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Yms eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yrd,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yo st0 heap)by(unfold Yo;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 Yok=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(Yf75 st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(YmN(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(Yp1(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B
ltac:(change(Yan(Yl st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yan(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Q6N.
Module QXf.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import finite_map.
Import words.
Import lemmas.
Import string.
Import Base Classical.
Import Ast.
Import Qaw Qat QaE QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 Qad QaL QaY QaC QgA Qos Qa0 Qap QdI Qi6 Qbb QT QN QaZ Qeo Qbc QgZ QaB4 QaB3 QaB5 QLU Qb9Y Qvk QZ Qa5 Q6e Q5Q QRY Qaq Qef Qy5 QdO QaAo QaAj QOa Qxa Qx4 QaH QayO QxB Qb9T QzS QaC3 QMB QaCG QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q6M QcQ QaG Qak QU Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Lemma Yf77(nodes i j:word 64)cap x y:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->YbQ nodes i(n2w x)=YbQ nodes j(n2w y) ->i=j/\x=y.
Proof.
intros Room I J X Y E;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yri nodes i(n2w x)cap),(Yri nodes j(n2w y)cap)in E;try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite<-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Lemma Yf78 path(m:word 64->word_lab 64)c:replay_links path m c=m c \/exists w,replay_links path m c=panSem.Word w/\List.In(c,w)path.
Proof.
revert m;induction path as[|(dst,w)tl IH];intros m;cbn[replay_links];[left;reflexivity|].
destruct(IH(YbXV dst w m))as[E|(v&E&In)];[|right;exists v;split;[exact E|right;exact In]].
rewrite E;unfold YbXV;destruct(decide(c=dst))as[->|_];[right;exists w;split;[reflexivity|left;reflexivity]|left;reflexivity].
Qed.
Ltac refute_field NoAlias Hdr:=match goal with|E:YbQ ?nodes ?a(n2w ?x)=YbQ ?nodes ?b(n2w ?y) |- _=>exact(NoAlias a b x y ltac:(assumption)ltac:(assumption)ltac:(lia)ltac:(lia)ltac:(first[right;lia|left;congruence|left;let Q:=fresh in intro Q;rewrite Q in*;contradiction])E)
|E:(?tab+n2w 56)%w=YbQ ?nodes ?b(n2w ?y) |- _=>exact(Hdr b y ltac:(assumption)ltac:(lia)E)end.
Theorem Yf79 {F}(s t:state 64 F)tab nodes cap ni nl n p d bits live tag ret:Yvj tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->ni<>nl ->ni<>n ->nl<>n ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->d<>bits ->w2n d<=w2n bits ->Yp1 s nodes bits live tag ->YkP s nodes ni 24 d ->YkP s nodes nl 24 bits ->memaddrs s(YbQ nodes ni(n2w 8)) ->memaddrs s(YbQ nodes ni(n2w 16)) ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->Yp1 t nodes bits(Ykb live ni nl)(Ylo tag ni nl d bits).
Proof.
intros Sep BI BL BN BP D1 D2 D3 D4 Fi Fl Ln Bound Dn Dw O Vi Vl Mi8 Mi16 T R I L S P Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YbXh _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
pose proof Sep as(Rt&Rn&HS).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->YbQ nodes i(n2w x)<>YbQ nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(Yf77 nodes i j cap x y Rn Bi Bj Bx By Eq);tauto. }
assert(Hdr:forall i x,w2n i<=cap ->x<32 ->(tab+n2w 56)%w<>YbQ nodes i(n2w x)).
{ intros i x B X;apply(Yzd tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|lia]. }
assert(Cell:forall c,memory t c=memory s c \/exists w,memory t c=panSem.Word w/\List.In(c,w)
[(YbQ nodes ni(n2w 0),p);(YbQ nodes nl(n2w 0),ni);(YbQ nodes n(n2w 0),ni);
(YbQ nodes ni(n2w 8),lo);(YbQ nodes ni(n2w 16),hi);(dst,ni)])by(intros c;rewrite Mem;apply Yf78).
assert(LoHi:(lo=nl \/lo=n) /\(hi=nl \/hi=n))by(destruct Pair as[(-> & ->)|(-> & ->)];auto).
assert(Keep24:forall j,w2n j<=cap ->j<>p \/True ->memory t(YbQ nodes j(n2w 24))=memory s(YbQ nodes j(n2w 24))).
{ intros j Bj _;destruct(Cell(YbQ nodes j(n2w 24)))as[E|(w&_&In)];[exact E|exfalso].
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;destruct Target as[->|[->| ->]];refute_field NoAlias Hdr. }
assert(Ni8:memory t(YbQ nodes ni(n2w 8))=panSem.Word lo/\memory t(YbQ nodes ni(n2w 16))=panSem.Word hi).
{ rewrite Mem;cbn[replay_links];unfold YbXV.
destruct Target as[->|[->| ->]];split;repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>first[constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(intro;refute_field NoAlias Hdr||(symmetry in H;refute_field NoAlias Hdr));destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
intros i Live;unfold Ylo.
destruct(decide(i=ni))as[->|Nni];[|destruct(decide(i=nl))as[->|Nnl]].
- split;[split;[unfold Yft;rewrite Keep24 by auto;exact(proj1 Vi)|rewrite Dom;exact(proj2 Vi)]|split;[exact Dw|intros _]].
exists lo,hi;split;[split;[exact(proj1 Ni8)|rewrite Dom;exact Mi8]|split;[split;[exact(proj2 Ni8)|rewrite Dom;exact Mi16]|]].
unfold Ykb;destruct LoHi as[[-> | ->][-> | ->]];split;auto.
- split;[split;[unfold Yft;rewrite Keep24 by auto;exact(proj1 Vl)|rewrite Dom;exact(proj2 Vl)]|split;[lia|intros Ne;contradiction]].
- destruct Live as[Lv|[E|E]];[|contradiction|contradiction].
assert(Bi:w2n i<=cap)by exact(Bound i Lv).
destruct(O i Lv)as(Vt&W&Edges).
split;[split;[unfold Yft;rewrite Keep24 by auto;exact(proj1 Vt)|rewrite Dom;exact(proj2 Vt)]|split;[exact W|intros Ne]].
destruct(Edges Ne)as(l&h&Vl8&Vh16&Ll&Lh).
assert(Child:forall k c,(k=8 \/k=16) ->Yft s nodes i k c ->Yft t nodes i k c \/Yft t nodes i k ni).
{ intros k c K Old;unfold Yft in*;destruct(Cell(YbQ nodes i(n2w k)))as[E|(w&E&In)];[left;rewrite E;exact Old|right;rewrite E].
cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as Ev;apply(f_equal fst)in Eq;cbn[fst snd]in Eq,Ev;subst w;try reflexivity;exfalso;destruct K as[->| ->];destruct Target as[->|[->| ->]];try refute_field NoAlias Hdr. }
destruct(Child 8 l(or_introl eq_refl)(proj1 Vl8))as[C8|C8];destruct(Child 16 h(or_intror eq_refl)(proj1 Vh16))as[C16|C16];
[exists l,h|exists l,ni|exists ni,h|exists ni,ni];
(split;[split;[assumption|rewrite Dom;exact(proj2 Vl8)]|split;[split;[assumption|rewrite Dom;exact(proj2 Vh16)]|]]);unfold Ykb;auto.
Qed.
Lemma Yf7A {F}(s t:state 64 F)nodes bits live tag:memaddrs t=memaddrs s ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(YbQ nodes j(n2w k))=memory s(YbQ nodes j(n2w k))) ->Yp1 s nodes bits live tag ->Yp1 t nodes bits live tag.
Proof.
intros Dom Keep O i L;destruct(O i L)as((V&M) &W&E).
split;[split;[unfold Yft;rewrite Keep by auto;exact V|rewrite Dom;exact M]|split;[exact W|intros Ne]].
destruct(E Ne)as(l&h& (Vl&Ml) & (Vh&Mh) &Ll&Lh);exists l,h.
split;[split;[unfold Yft;rewrite Keep by auto;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold Yft;rewrite Keep by auto;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.
 
Lemma Yf7B {F}(s t:state 64 F)tab next size stride keys nodes order pos cap value ret bits live tag:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i,live i ->w2n i<=cap/\i<>next) ->Yp1 s nodes bits live tag ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yp1 t nodes bits live tag.
Proof.
intros M T V Head B P Lay KN Live O Run.
pose proof Lay as(Dist&_&Pos&Width&_&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
apply(Yf7A s t);[exact(proj1(evaluate_invariants _ _ _ _ Run))| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj&Nj).
assert(Kb:k<32)by lia.
assert(Fw:w2n(YbQ nodes j(n2w k))=w2n nodes+w2n j*32+k).
{ rewrite(Yri nodes j(n2w k)cap Rn Bj);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
destruct(YeWP tab nodes order cap j pos Dist Bj ltac:(lia))as(Hd&_&Od).
assert(Kw:w2n(n2w k:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]).
apply(Yf65 s t tab next size stride keys nodes order pos cap value ret M T V Head B P Lay Run).
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
unfold YV in KN;destruct KN as[KN|KN];[right|left];nia.
- intros(off&In&Eq);destruct(Yf77 nodes j next cap k off Rn Bj B Kb ltac:(cbn in In;lia)Eq)as(Ej&_);exact(Nj Ej).
- exact(Od _ Kw).
- intro Eq;exact(Hd 24 _ ltac:(lia)Kw(eq_sym Eq)).
- intro Eq;exact(Hd 64 _ ltac:(lia)Kw(eq_sym Eq)).
Qed.
 
Lemma Yf7C {F}(s t:state 64 F)(tab nodes next cw bit:word 64)cap ret bits live tag:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEd s tab next cw ->w2n next<=w2n cw ->Yan s tab 40 nodes ->Yvj tab nodes cap ->w2n next<=cap ->(forall i,live i ->w2n i<=cap/\i<>next) ->memaddrs s(YbQ nodes next(n2w 24)) ->Yp1 s nodes bits live tag ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Yp1 t nodes bits live tag/\YkP t nodes next 24 bit.
Proof.
intros C T Bit Head B Ns Sep Bn Live M24 O Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YbWZ s t tab nodes next cw bit ret C T Bit Head B Ns Run)as(Ret&Words).
pose proof Sep as(Rt&Rn&_).
split;[exact Ret|split].
- apply(Yf7A s t);[exact Dom| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj&Nj).
assert(Kb:k<32)by lia.
rewrite Words,YTM.
+destruct(decide _)as[E|_];[exfalso|reflexivity].
apply(Yzd tab nodes cap j(n2w k)64 Sep Bj);[rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]|lia|symmetry;exact E].
+intros(off&In&Eq);destruct(Yf77 nodes j next cap k off Rn Bj Bn Kb ltac:(cbn in In;lia)Eq)as(Ej&_);exact(Nj Ej).
- split;[unfold Yft;rewrite Words;unfold initialized_word,YbVz|rewrite Dom;exact M24].
destruct(decide(_=YbQ nodes next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
Qed.
Lemma Yf7D {F}(s t:state 64 F)tab nodes cap ni nl n p ret:Yvj tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\(forall off,off<88 ->off<>56 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
(memory t(tab+n2w 56)%w=memory s(tab+n2w 56)%w \/memory t(tab+n2w 56)%w=panSem.Word ni).
Proof.
intros Sep BI BL BN BP T R I L S P Run.
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
destruct(YbXh _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
assert(Node:forall i x off,w2n i<=cap ->x<32 ->off<88 ->(tab+n2w off)%w<>YbQ nodes i(n2w x)).
{ intros i x off B X O;apply(Yzd tab nodes cap i(n2w x)off Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|exact O]. }
pose proof Sep as(Rt&_).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Yds in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
split.
- intros off O N56;rewrite Mem;match goal with|-replay_links ?path _ _=_=>destruct(Yf78 path(memory s)(tab+n2w off)%w)as[E|(w&_&In)];[exact E|exfalso]end.
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;destruct Target as[->|[->| ->]];lazymatch type of E with|YbQ nodes ?i(n2w ?x)=_=>exact(Node i x off ltac:(assumption)ltac:(lia)O(eq_sym E))
|(tab+n2w 56)%w=_=>exact(Off 56 off ltac:(lia)O ltac:(lia)E)end.
- destruct Target as[->|[->| ->]];[right|left|left];rewrite Mem;cbn[replay_links];unfold YbXV.
+destruct(decide((tab+n2w 56)%w=(tab+n2w 56)%w));[reflexivity|contradiction].
+repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>let D:=fresh in assert(D:a<>b)by(lazymatch b with YbQ nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
+repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>let D:=fresh in assert(D:a<>b)by(lazymatch b with YbQ nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
Qed.
Lemma Yf7E {F}(s t:state 64 F)tab keys nodes ord pos size stride cap:memaddrs t=memaddrs s ->
(forall off,List.In off[0;8;24;32;40;48] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->YmN s tab keys nodes ord pos size stride cap ->YmN t tab keys nodes ord pos size stride cap.
Proof.
intros D K(A&B&C&E&G&H&L0&L8&L32&L40&L24&L48).
assert(Tr:forall off w,List.In off[0;8;24;32;40;48] ->Yan s tab off w ->Yan t tab off w).
{ intros off w In(Dm&V);split;[rewrite D;exact Dm|unfold Yj;rewrite K by exact In;exact V]. }
refine(conj A(conj B(conj C(conj E(conj G(conj H(conj(Tr 0 _ _ L0) (conj(Tr 8 _ _ L8) (conj(Tr 32 _ _ L32) (conj(Tr 40 _ _ L40) (conj(Tr 24 _ _ L24) (Tr 48 _ _ L48))))))))))));cbn;auto 7.
Qed.
Lemma header_transfer {F}(s t:state 64 F)tab free next cap stride:memaddrs t=memaddrs s ->
(forall off,List.In off[72;64;80;8] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->Ydh s tab free next cap stride ->Ydh t tab free next cap stride.
Proof.
intros D K H off w Cases;destruct(H off w Cases)as(Dm&V);split;[rewrite D;exact Dm|unfold Yj;rewrite K;[exact V|]].
destruct Cases as[E|[E|[E|E]]];injection E as ->_;cbn;auto 5.
Qed.
 
Theorem Yf7F {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root:word 64)size stride cap value ret live tag:YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yp1 t nodes(n2w size*n2w 8)%w(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
Ydh t tab(n2w 0)(next+n2w 1+n2w 1)%w cap stride/\YmN t tab keys nodes ord(pos+n2w 1)%w size stride cap/\
(Yan t tab 56 root \/Yan t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Mapped Nx Ps Small Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist&KH&_&Width&_&Rk&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&Ro&NH&OH&NO).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;unfold YV in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Yds in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap/\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yf7B entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(YeWW entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24&_& -> &Gz&Next&Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YeWP tab nodes ord cap next pos Dist B ltac:(lia))as(Hd&Ho&_).
assert(R56:Yan z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yj;rewrite(Yf65 entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yq by lia;unfold YV in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off&In&Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Tail.
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs2&pc2&ls2&sh2&id2&z2&fin2&Args2&Look2&Call2&Tail2& ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yat;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as<-.
assert(Fn2:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in*end.
assert(Head2:YEd entry2 tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Nsz&_).
assert(Ns2:Yan entry2 tab 40 nodes)by exact Nsz.
assert(Bw:w2n(next+n2w 1)%w<=w2n(n2w cap:word 64))by(rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia).
destruct(YbWZ entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit id2 Cp eq_refl eq_refl Head2 Bw Ns2 Call2)as(-> &Words).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2.
assert(LiveB2:forall i,live i ->w2n i<=cap/\i<>(next+n2w 1)%w)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
destruct(Yf7C entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit cap _ _ live tag Cp eq_refl eq_refl Head2 Bw Ns2 Sep ltac:(lia)LiveB2
ltac:(change(memaddrs z(YbQ nodes(next+n2w 1)%w(n2w 24)));rewrite Dz;exact(Mapped(next+n2w 1)%w 24 ltac:(lia)ltac:(cbn;auto 6)))Lz Call2)as(_&Lz2&Vni).
assert(HdrKeep:forall off,off<88 ->off<>64 ->memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w).
{ intros off Oo D;rewrite Words,YTM.
- destruct(decide _)as[E|_];[exfalso;exact(Off off 64 Oo ltac:(lia)D E)|reflexivity].
- intros(k&In&E);destruct(YeWP tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1&_&_).
refine(Hd1 off(n2w k)Oo _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(N64:memory z2(tab+n2w 64)%w=panSem.Word(next+n2w 1+n2w 1)%w).
{ rewrite Words,YTM;[destruct(decide _)as[_|Ne];[reflexivity|contradiction]|].
intros(k&In&E);destruct(YeWP tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1&_&_).
refine(Hd1 64(n2w k)ltac:(lia)_ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(Vnl:YkP z2 nodes next 24(n2w size*n2w 8)%w).
{ destruct V24 as(V24&M24);split;[unfold Yft;rewrite Words,YTM|change(memaddrs z2(YbQ nodes next(n2w 24)));rewrite Dz2;exact M24].
- destruct(decide _)as[E|_];[exfalso;exact(Hd 64(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))|exact V24].
- intros(k&In&E);destruct(Yf77 nodes next(next+n2w 1)%w cap 24 k Rn B ltac:(lia)ltac:(lia)ltac:(cbn in In;lia)E)as(Ej&_).
apply(f_equal w2n)in Ej;lia. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yan pre2 tab 40 nodes).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;exact(proj1 Ns2)|unfold Yj;change(memory z2(tab+n2w 40)%w=panSem.Word nodes);rewrite HdrKeep by lia;exact(proj2 Ns2)]. }
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(Mi:forall k,List.In k[0;8;16;24] ->memaddrs pre2(YbQ nodes(next+n2w 1)%w(n2w k))).
{ intros k In;change(memaddrs z2(YbQ nodes(next+n2w 1)%w(n2w k)));rewrite Dz2;change(memaddrs z(YbQ nodes(next+n2w 1)%w(n2w k)));rewrite Dz;exact(Mapped(next+n2w 1)%w k ltac:(lia)In). }
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:Yp1 pre2 nodes(n2w size*n2w 8)%w live tag)by exact Lz2.
assert(VniP:YkP pre2 nodes(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:YkP pre2 nodes next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(Yf79 pre2 fin2 tab nodes cap(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep ltac:(lia)B Bn Bp
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>proj1(LiveB i L))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Mi 8 ltac:(cbn;auto))(Mi 16 ltac:(cbn;auto))Tp2(Ydj _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(Yf7D pre2 fin2 tab nodes cap(next+n2w 1)%w next n p ret Sep ltac:(lia)B Bn Bp Tp2(Ydj _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin&Hkeep&R56').
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]].
- apply(header_transfer z2 fin2);[rewrite Dfin;reflexivity|intros off In;rewrite Hkeep;[reflexivity|cbn in In;lia|cbn in In;lia]|].
intros off w Cases;split;[change(memaddrs z2(tab+n2w off)%w);rewrite Dz2;destruct Cases as[E|[E|[E|E]]];injection E as ->_;first[exact(proj1(Next 72 _(or_introl eq_refl)))|exact(proj1(Next 64 _(or_intror(or_introl eq_refl))))|exact(proj1(Next 80 _(or_intror(or_intror(or_introl eq_refl)))))|exact(proj1(Next 8 _(or_intror(or_intror(or_intror eq_refl)))))]|].
unfold Yj;destruct Cases as[E|[E|[E|E]]];injection E as -> ->.
+rewrite HdrKeep by lia;exact(proj2(Next 72 _(or_introl eq_refl))).
+exact N64.
+rewrite HdrKeep by lia;exact(proj2(Next 80 _(or_intror(or_intror(or_introl eq_refl))))).
+rewrite HdrKeep by lia;exact(proj2(Next 8 _(or_intror(or_intror(or_intror eq_refl))))).
- apply(Yf7E z fin2);[exact(eq_trans Dfin Dz2)|intros off In;rewrite Hkeep by(cbn in In;lia);change(memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w);apply HdrKeep;cbn in In;lia|exact Layout].
- destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dall;exact(proj1 Root)|unfold Yj]).
+change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite HdrKeep by lia;exact(proj2 R56).
+change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.
 
Lemma Yf7G {F}(s t:state 64 F)(tab nodes leaf:word 64)cap value ret bits live tag:Yvj tab nodes cap ->(forall i,live i ->w2n i<=cap) ->live leaf ->tag leaf=bits ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")leaf ->eval s(Var Local(strlit "value"))=Some(Val value) ->Yp1 s nodes bits live tag ->evaluate(YQl,s)=(Some(panSem.Return ret),t) ->Yp1 t nodes bits live tag/\memaddrs t=memaddrs s/\(forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros Sep Bound Ll Tl Ns L V O Run.
destruct(Ybas s t nodes leaf value ret Ns L V Run)as(Dom&Keep).
pose proof Sep as(_&Rn&_).
split;[|split;[exact Dom|intros off Oo;apply Keep;intro E;exact(Yzd tab nodes cap leaf(n2w 8)off Sep(Bound _ Ll)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(8<18446744073709551616);lia])Oo E)]].
intros i Li;destruct(O i Li)as((V24&M24) &W&E).
assert(Bi:w2n i<=cap)by exact(Bound i Li).
assert(K24:memory t(YbQ nodes i(n2w 24))=memory s(YbQ nodes i(n2w 24))).
{ apply Keep;intro Eq;destruct(Yf77 nodes i leaf cap 24 8 Rn Bi(Bound _ Ll)ltac:(lia)ltac:(lia)Eq)as(_&X);discriminate X. }
split;[split;[unfold Yft;rewrite K24;exact V24|rewrite Dom;exact M24]|split;[exact W|intros Ne]].
assert(Ni:i<>leaf)by(intro;subst;contradiction).
destruct(E Ne)as(l&h& (Vl&Ml) & (Vh&Mh) &L1&L2);exists l,h.
assert(Kk:forall k,k<32 ->memory t(YbQ nodes i(n2w k))=memory s(YbQ nodes i(n2w k))).
{ intros k Kb;apply Keep;intro Eq;destruct(Yf77 nodes i leaf cap k 8 Rn Bi(Bound _ Ll)Kb ltac:(lia)Eq)as(X&_);exact(Ni X). }
split;[split;[unfold Yft;rewrite Kk by lia;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold Yft;rewrite Kk by lia;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.
Definition Yf7H {F}(t:state 64 F)tab keys nodes ord pos next root size stride cap live tag:=Yp1 t nodes(n2w size*n2w 8)%w live tag/\Ydh t tab(n2w 0)next cap stride/\
YmN t tab keys nodes ord pos size stride cap/\Yan t tab 56 root.
 
Lemma Yf7I {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka:word 64)live tag size stride cap value ret:YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yok=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\
(Yf7H t tab keys nodes ord pos next root size stride cap live tag \/exists bit root',w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\
Yf7H t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&_&NH&_).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;unfold YV in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YbbK s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yf7G pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)as(Lf&Df&Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Yf7H(Yl t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+apply(Yf7E pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yj;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf6g pre fin YjH nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia)
(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydj _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(Yf7F u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag
ltac:(change(YmN(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydh(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN
ltac:(intros j k Bj In;change(memaddrs(Yl u)(YbQ nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))Nx Ps Small Live ltac:(change(Yp1(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yan(Yl u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(Lf&Hf&Yf&Rf&Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yl u)=memaddrs(Yl s));rewrite Fr;reflexivity).
split;[exact Dt|right].
destruct Rf as[Rf|Rf];[exists d,root|exists d,(next+n2w 1)%w];(split;[exact Dsm|split;[auto|]]).
+change(Yf7H(Yl t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride cap(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
+change(Yf7H(Yl t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride cap(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.
Theorem Yf7J {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)live tag size stride cap value ret:YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
(forall i,live i ->0<w2n i<w2n next) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\
(Yf7H t tab keys nodes ord pos next root size stride cap live tag \/exists bit root',w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\
Yf7H t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Width Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in*;lia).
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf6e entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf& -> &Valid&Tag).
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Yms eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yrd,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Yok=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yl st0)=memaddrs(Yl s));rewrite F0;reflexivity).
destruct(Yf7I st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w live tag size stride cap value ret
ltac:(change(YmN(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Ps Small Bsz Live
ltac:(change(Yp1(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr
ltac:(change(Yan(Yl st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst
ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr
ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl&Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
 
Lemma Yf7K {F}(s t:state 64 F)(tab next keys nodes ord pos:word 64)size stride cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YmN s tab keys nodes ord pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\
Yf7H t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Head Ix Bound Layout Run.
pose proof Layout as(Dist&_).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YeWW entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(V24&_& -> &_&Next&Lay1).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(YcO _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbK pre post _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(D56&Slot&Else).
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dp.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
destruct(YeWP tab nodes ord cap next pos Dist Ix ltac:(lia))as(Hd&_&_).
pose proof Dist as(Rt&_).
assert(Off:forall a,a<88 ->a<>56 ->(tab+n2w a)%w<>(tab+n2w 56)%w).
{ intros a Aa D E;apply Yds in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Dall:memaddrs post=memaddrs s)by(rewrite Dp;exact Dz).
change(memaddrs post=memaddrs s/\Yf7H post tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
split;[exact Dall|split;[|split;[|split]]].
- intros i ->;split;[split;[unfold Yft;rewrite Else;[exact(proj1 V24)|exact(fun E=>Hd 56(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))]|rewrite Dp;exact(proj2 V24)]|split;[lia|intros Ne;contradiction]].
- apply(header_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Next].
- apply(Yf7E z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Lay1].
- split;[change(memaddrs post(tab+n2w 56)%w);rewrite Dp;exact D56|exact Slot].
Qed.
Theorem Yf7L {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YmN s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\
Yf7H t tab keys nodes order(pos+n2w 1)%w(idx+n2w 1)%w idx size stride cap(fun i=>i=idx)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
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
assert(Layout0:YmN st0 tab keys nodes order pos size stride cap)by(change(YmN z tab keys nodes order pos size stride cap);unfold YmN,Yan,Yj;rewrite Dom,Mem;exact Layout).
destruct(Yf7K st0 fin tab idx keys nodes order pos size stride cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Df&Post).
split;[change(memaddrs fin=memaddrs s);rewrite Df;exact Dom|exact Post].
Qed.
Lemma Yf7M {F}(s:state 64 F)nodes bits live live' tag tag':
(forall i,live' i<->live i) ->(forall i,live i ->tag' i=tag i) ->Yp1 s nodes bits live tag ->Yp1 s nodes bits live' tag'.
Proof.
intros Eq Tg O i L';apply Eq in L';destruct(O i L')as(V&W&E);rewrite Tg by exact L'.
split;[exact V|split;[exact W|intros Ne;destruct(E Ne)as(l&h&A&B&C&D);exists l,h;exact(conj A(conj B(conj(proj2(Eq l)C)(proj2(Eq h)D))))]].
Qed.
 
Definition Yf7N {F}(s:state 64 F)tab keys nodes ord size stride cap:=exists pos next root tag,Yf7H s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag/\
YV keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) /\
((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) /\
w2n next<=cap/\N.Even cap/\cap<dimword 64/\size*8<dimword 64/\(size=20 \/size=52).
Lemma Yf7O(w:word 64)n:w2n w+1<n ->n<=dimword 64 ->w2n(w+n2w 1)%w=w2n w+1.
Proof. intros B D;rewrite<-(n2w_w2n w)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. Qed.
Lemma word_eq_w2n(a b:word 64):w2n a=w2n b ->a=b.
Proof. intros E;rewrite<-(n2w_w2n a),<-(n2w_w2n b),E;reflexivity. Qed.
 
Theorem Yf7P {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)tag size stride cap value ret:Yf7H s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) ->
((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) ->w2n next<cap ->N.Even cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\Yf7N t tab keys nodes ord size stride cap.
Proof.
intros(O&Head&Lay&Rs)KN Mapped Shape Below Ev Small Bsz Width M T K V Run.
destruct Ev as(h&Ch).
assert(Mt:forall u:state 64 F,memaddrs u=memaddrs s ->forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs u(YbQ nodes i(n2w k)))by(intros u D i k Bi In;rewrite D;exact(Mapped i k Bi In)).
destruct Shape as[(N1&R0&P0)|(Rr&Np)].
- subst root.
assert(Pc:w2n pos<cap)by lia.
destruct(Yf7L s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs)Head ltac:(lia)Pc Lay Run)as(Dt&Post).
split;[exact Dt|].
assert(Nx:w2n(next+n2w 1)%w=2)by(rewrite Yf7O with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=1)by(rewrite Yf7O with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1)%w,next,(fun _=>(n2w size*n2w 8)%w).
destruct Post as(Ot&Ht&Lt&St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
+apply(Yf7M t nodes _(fun i=>i=next)_(fun _=>(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;rewrite Nx;split;[intros B;apply word_eq_w2n;lia|intros ->;lia].
+split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
- assert(Nx1:w2n next+1<=cap)by lia.
assert(Pc:w2n pos<cap)by lia.
destruct(Yf7J s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Nx1 Pc Small Bsz Width
ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &Bb&Rr' &Post)]);split;try exact Dt.
+exists pos,next,root,tag;split;[exact Same|split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[exact Rr|exact Np]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]]].
+assert(Even2:w2n next+2<=cap)by lia.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yf7O with(n:=dimword 64);lia).
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yf7O with(n:=dimword 64);try rewrite N1;lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yf7O with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w).
destruct Post as(Ot&Ht&Lt&St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
*apply(Yf7M t nodes _(Ykb(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;unfold Ykb;rewrite N2;split.
{ intros B;destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt'|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia]. }
{ intros[B|[->| ->]];lia. }
*split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[destruct Rr' as[->| ->];lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
Qed.
End QXf.
Module Q2j.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO Qy5 QaAj QXf QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
 
Lemma Yf7Q blocks(src dst:word 64):w2n dst+32*blocks<=w2n src ->w2n src+32*blocks<=dimword 64 ->YbZb blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n)in Same;rewrite !Yq in Same by lia;lia.
Qed.
Lemma Yf7R {F}(s t:state 64 F)de se ne(src dst:word 64)blocks:code s=Yh ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->aligned 3 src ->aligned 3 dst ->YbZb blocks src dst ->w2n dst+32*blocks<dimword 64 ->evaluate(copy_call de se ne,s)=(None,t) ->forall i lane,w2n i<blocks ->lane<4 ->memory t(YbQ dst i(n2w(8*lane)))=memory s(YbQ src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbE _ _ _ _ _ Run I)as(vs&pc&ls&sh&rv&u&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YbZh blocks Size entry u src dst rv eq_refl eq_refl eq_refl As Ad Apart Room Call)as(_&Target).
intros i lane I L;change(memory u(YbQ dst i(n2w(8*lane)))=memory s(YbQ src i(n2w(8*lane)))).
rewrite !YbZi,Target by lia;reflexivity.
Qed.
Lemma Yf7S {F} k e q(s t:state 64 F)p bytes ret:code s=Yh ->Yo s p ->w2n p<=w2n Yz ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,next=Yab p bytes/\locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\
code entry=Yh/\ Yo entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yz/\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\globals final=globals t/\memaddrs entry=memaddrs s.
Proof.
intros C Hp Fit V E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yab p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
- exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
Qed.
 
Lemma Yf7T {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->(forall s:state 64 F,Yxe s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->Yf6n s tab heap cap stride ->evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->exists next(u v w fin:state 64 F),Yf6n w tab next cap stride/\next=Yab heap(n2w((2*cap+1)*d)) /\
w2n heap+(2*cap+1)*d<=w2n next/\memory u=memory s/\Ya u key heap/\Ya u(strlit "t")tab/\code u=Yh/\Yxe u cap stride/\
evaluate(copy_call(Var Local key)(YeB off)(YaaM(strlit "nodecap")width),u)=(None,v) /\
(forall a,a<>(tab+n2w off)%w ->memory w a=memory v a) /\memory w(tab+n2w off)%w=panSem.Word heap/\
YdH u v(w2n heap)((cap+1)*d) /\memaddrs u=memaddrs s/\memaddrs w=memaddrs s/\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code&T&Loc&N&Hp&Limit)E.
destruct(Yf7S key _ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Nx&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&Gres&Du).
assert(U:Ya u(strlit "t")tab/\Yxe u cap stride/\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yxe,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(Ydv _ _ _ _ _(Ymq(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(YeB off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAP(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbK _ _ _(Var Local key)_ _(Ybe v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yxe w cap stride)by(unfold Yxe,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Dw:memaddrs w=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Copy));exact Du).
exists next,u,v,w,fin.
exact(conj(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim))))) (conj Nx(conj Space(conj Mu(conj Dest(conj Tu(conj Cu(conj Locu(conj Copy(conj Other(conj Slot(conj Outside(conj Du(conj Dw(conj End(conj Result Gres)))))))))))))))).
Qed.
Lemma Yf7U {F}(s t:state 64 F)ret:evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros E;destruct(YcO _ _ _ _ _ _ E)as(u&First&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Put&Ret).
rewrite(Ypj _ _ _ Ret);cbn[globals empty_locals set_locals].
rewrite(proj2(Ybl _ _ _ _ Put)),(proj2(Ybl _ _ _ _ First));reflexivity.
Qed.
 
Theorem Yf7V {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 40 nodes ->aligned 3 nodes ->YV tab 88 nodes((cap+1)*32) ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists ns os hp,memory t(tab+n2w 32)%w=panSem.Word heap/\memory t(tab+n2w 40)%w=panSem.Word ns/\memory t(tab+n2w 48)%w=panSem.Word os/\
w2n heap+(2*cap+1)*stride<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n os/\w2n os+(2*cap+1)*8<=w2n hp/\w2n hp<=w2n Yz/\
aligned 3 ns/\aligned 3 os/\aligned 3 hp/\Yo t hp/\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbQ ns i(n2w(8*lane)))=memory s(YbQ nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt(D80&C80)(D8&C8)(D40&C40)An NH Place Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydj _ _ _ _ T D80 C80)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydj pre tab 8 _ Tp D8 C8)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf6n e0 tab heap cap stride).
{ unfold Yf6n,Yxe,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YPK in End.
destruct(Yf7T(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&u1&v1&w1&f1&E1&Nx1&Sp1&Mu1&Dk1&Tu1&Cu1&Lu1&Cp1&Oth1&Sl1&Out1&Du1&Dw1&End1&R1&G1).
destruct(Yf7T(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&u2&v2&w2&f2&E2&Nx2&Sp2&Mu2&Dk2&Tu2&Cu2&Lu2&Cp2&Oth2&Sl2&Out2&Du2&Dw2&End2&R2&G2).
destruct(Yf7T(strlit "order")48(panLang.Const(n2w 8))YaaO cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&u3&v3&w3&f3&E3&Nx3&Sp3&Mu3&Dk3&Tu3&Cu3&Lu3&Cp3&Oth3&Sl3&Out3&Du3&Dw3&End3&R3&G3).
pose proof E3 as(_&_&_&_&Hp3&Lim3).
pose proof E2 as(_&_&_&_&_&Lim2).
pose proof E1 as(_&_&_&_&_&Lim1).
assert(An1:aligned 3 n1)by(rewrite Nx1;apply aligned_align).
assert(An2:aligned 3 n2)by(rewrite Nx2;apply aligned_align).
assert(An3:aligned 3 n3)by(rewrite Nx3;apply aligned_align).
assert(Rn:w2n nodes+(cap+1)*32<=dimword 64)by(destruct Place as[[_ P]|P];[exact P|pose proof(w2n_lt heap);lia]).
assert(Fw:forall i lane,w2n i<=cap ->lane<4 ->forall base:word 64,w2n base+(cap+1)*32<=dimword 64 ->w2n(YbQ base i(n2w(8*lane)))=w2n base+w2n i*32+8*lane).
{ intros i lane I L base B;rewrite(Yri base i(n2w(8*lane))cap B I);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(8*lane<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]]. }
assert(Src:forall i lane,w2n i<=cap ->lane<4 ->memory w1(YbQ nodes i(n2w(8*lane)))=memory s(YbQ nodes i(n2w(8*lane)))).
{ intros i lane I L;pose proof(Fw i lane I L nodes Rn)as W.
rewrite Oth1,Out1,Mu1;[reflexivity| |].
- destruct Place as[[P _]|P];[right|left];lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite W,Yq in Eq by lia;unfold YV in NH;lia. }
assert(Disj:YbZb(cap+1)nodes n1).
{ destruct Place as[[P _]|P].
- apply Yf7Q;lia.
- apply YbZj;[lia|pose proof(w2n_lt Yz);lia]. }
clear Place NH.
assert(Fin:forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory last a=memory w3 a).
{ intros a A16 A80;rewrite<-R1,<-R2,<-R3;exact(Yf6r w3 f3 tab n3 cap stride ret E3 End3 a A16 A80). }
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply Yds in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(High:forall off,off<88 ->w2n Yz<=w2n(tab+n2w off)%w)by(intros off O;rewrite Yq by lia;lia).
assert(Read40:eval u2(YeB 40)=Some(ValWord nodes)).
{ apply(Ydj u2 tab 40 nodes Tu2);[rewrite Du2,Dw1;exact D40|].
pose proof(High 40 ltac:(lia)).
unfold Yj;rewrite Mu2;rewrite Oth1 by(apply Off;lia);rewrite Out1 by lia;rewrite Mu1;exact C40. }
assert(Amount:eval u2(YaaM(strlit "nodecap")(panLang.Const(n2w 32)))=Some(ValWord(n2w(32*(cap+1))))).
{ rewrite N.mul_comm;exact(YaaU u2(panLang.Const(n2w 32))cap 32(proj1 Lu2)eq_refl). }
pose proof(Yf7R u2 v2(Var Local(strlit "nodes"))(YeB 40)_ nodes n1(cap+1)Cu2 Dk2 Read40 Amount ltac:(pose proof(Fits 32(or_intror(or_introl eq_refl)));lia)An An1 Disj ltac:(pose proof(w2n_lt Yz);lia)Cp2)as Copied.
exists n1,n2,n3.
split;[|split;[|split;[|split;[lia|split;[lia|split;[lia|split;[exact Lim3|split;[exact An1|split;[exact An2|split;[exact An3|split]]]]]]]]]].
- pose proof(High 32 ltac:(lia));change(memory last(tab+n2w 32)%w=panSem.Word heap).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Off;lia);rewrite Out2 by lia;rewrite Mu2;exact Sl1.
- pose proof(High 40 ltac:(lia));change(memory last(tab+n2w 40)%w=panSem.Word n1).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;exact Sl2.
- change(memory last(tab+n2w 48)%w=panSem.Word n2);rewrite Fin by(apply Off;lia);exact Sl3.
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord n3)).
rewrite<-G1,<-G2,<-G3,(Yf7U w3 f3 ret End3);exact Hp3.
- intros i lane I L;pose proof(Fw i lane I L n1 ltac:(pose proof(w2n_lt Yz);lia))as W.
assert(Ne:forall off,off<88 ->YbQ n1 i(n2w(8*lane))<>(tab+n2w off)%w)by(intros off O Eq;apply(f_equal w2n)in Eq;rewrite W,Yq in Eq by lia;lia).
change(memory last(YbQ n1 i(n2w(8*lane)))=memory s(YbQ nodes i(n2w(8*lane)))).
rewrite Fin by(apply Ne;lia);rewrite Oth3 by(apply Ne;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Ne;lia).
rewrite(Copied i lane ltac:(lia)L),Mu2;exact(Src i lane I L).
Qed.
 
Lemma Yf7W(nodes i:word 64)cap k:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->w2n i<=cap ->List.In k[0;8;16;24] ->ordinaryDomain(YbQ nodes i(n2w k)).
Proof.
intros Lo Hi Al Ix K.
assert(Kb:k<32)by(cbn in K;lia).
assert(W:w2n(YbQ nodes i(n2w k))=w2n nodes+w2n i*32+k).
{ rewrite(Yri nodes i(n2w k)cap);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|change(dimword 64)with 18446744073709551616;lia|exact Ix|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
apply Y7A;[rewrite W;lia|rewrite W,YeWc;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+k)mod 8=0).
assert(K8:k mod 8=0)by(cbn in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),Al,K8,N.add_0_l.
replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.
 
Lemma Yf7X {F}(s t:state 64 F)nodes ns bits live tag:
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(YbQ ns j(n2w k))=memory s(YbQ nodes j(n2w k))) ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memaddrs t(YbQ ns j(n2w k))) ->Yp1 s nodes bits live tag ->Yp1 t ns bits live tag.
Proof.
intros Keep Dom O i L;destruct(O i L)as((V&_) &W&E).
split;[split;[unfold Yft;rewrite Keep by auto;exact V|apply Dom;auto]|split;[exact W|intros Ne]].
destruct(E Ne)as(l&h& (Vl&_) & (Vh&_) &Ll&Lh);exists l,h.
split;[split;[unfold Yft;rewrite Keep by auto;exact Vl|apply Dom;auto]|split;[split;[unfold Yft;rewrite Keep by auto;exact Vh|apply Dom;auto]|auto]].
Qed.
Definition Yf7Y {F}(t:state 64 F)(tab heap ns os hp:word 64)cap stride:=memory t(tab+n2w 32)%w=panSem.Word heap/\memory t(tab+n2w 40)%w=panSem.Word ns/\memory t(tab+n2w 48)%w=panSem.Word os/\
w2n heap+(2*cap+1)*stride<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n os/\w2n os+(2*cap+1)*8<=w2n hp/\w2n hp<=w2n Yz/\
aligned 3 ns/\aligned 3 os/\aligned 3 hp/\Yo t hp.
Lemma Yf7Z {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 40 nodes ->aligned 3 nodes ->YV tab 88 nodes((cap+1)*32) ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->exists ns os hp,Yf7Y t tab heap ns os hp cap stride/\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbQ ns i(n2w(8*lane)))=memory s(YbQ nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yf7V en mid tab heap nodes cap stride ret Code eq_refl Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large Body)as(ns&os&hp&A&B&C&D&G&H&I&J&K&L&M&Copy).
exists ns,os,hp;exact(conj(conj A(conj B(conj C(conj D(conj G(conj H(conj I(conj J(conj K(conj L M))))))))))Copy).
Qed.
Lemma Yf7a {F}(s t:state 64 F)r:code s=Yh ->evaluate(YabW,s)=(r,t) ->globals t=globals s.
Proof. intros C E;exact(globals_check_sound _ YAP YabW eq_refl s t _ C E). Qed.
 
Theorem Yf7b {F}(s t:state 64 F)(tab heap nodes next:word 64)cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)next cap stride ->Yan s tab 40 nodes ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->aligned 3 nodes ->YV tab 88 nodes((cap+1)*32) ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydh t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs t=memaddrs s/\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,Yf7Y t tab heap ns os hp cap stride/\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbQ ns i(n2w(8*lane)))=memory s(YbQ nodes i(n2w(8*lane)))).
Proof.
intros Code T Head S40 Hp Lim Hi Rt Small Grow An NH Place Fit Large Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dall.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yuy,two)=(None,u))in Guard.
destruct(Yf6z two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head(proj1 S40)Fit Large Guard)as(Tu&Hu&_&Frame).
destruct(Yf7Z two u tab heap nodes cap stride Code T2 Hp Lim Hi Rt(conj Dc C)(conj Ds S)S40 An NH Place Fit Large Guard)as(ns&os&hp&Arr&Copy).
destruct(Yabz u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbjX u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code).
pose proof(Yf7a u finish _ Cu End)as Gf.
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply Yds in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpu).
change(ret=ValWord next/\Ydh finish tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs finish=memaddrs s/\
(forall off,List.In off[0;24;56] ->memory finish(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,Yf7Y finish tab heap ns os hp cap stride/\
(forall i lane,w2n i<=cap ->lane<4 ->memory finish(YbQ ns i(n2w(8*lane)))=memory s(YbQ nodes i(n2w(8*lane))))).
split;[exact Ret|split;[exact Hf|split;[exact Dall|split]]].
- intros off In;rewrite Fin by(apply Off;cbn in In;lia).
change(memory u(tab+n2w off)%w=memory two(tab+n2w off)%w);apply Frame;[rewrite Yq by(cbn in In;lia);lia|].
intros o O;apply Off;unfold YGj in O;cbn in In;lia.
- exists ns,os,hp;split.
+refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))).
*rewrite Fin by(apply Off;lia);exact A32.
*rewrite Fin by(apply Off;lia);exact A40.
*rewrite Fin by(apply Off;lia);exact A48.
*unfold Yo;rewrite Gf;exact Hpu.
+intros i lane I L;rewrite Fin;[exact(Copy i lane I L)|].
intro Eq;apply(f_equal w2n)in Eq.
rewrite(Yri ns i(n2w(8*lane))(2*cap))in Eq;[|pose proof(w2n_lt Yz);lia|lia|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]].
rewrite Yq in Eq by lia;rewrite w2n_n2w,N.mod_small in Eq by(change(8*lane<18446744073709551616);lia);pose proof(w2n_lt Yz);lia.
Qed.
 
Theorem Yf7c {F}(s t:state 64 F)(tab heap nodes next bit:word 64)cap stride ret bits live tag:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydh s tab(n2w 0)next cap stride ->Yan s tab 40 nodes ->Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<w2n next ->w2n next<=2*cap ->2*cap<dimword 64 ->aligned 3 nodes ->YV tab 88 nodes((cap+1)*32) ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->
(forall i,live i ->w2n i<=cap) ->Yp1 s nodes bits live tag ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydh t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs t=memaddrs s/\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,Yf7Y t tab heap ns os hp cap stride/\Yp1 t ns bits live tag/\
YkP t ns next 24 bit/\(forall k,List.In k[0;8;16;24] ->memaddrs t(YbQ ns next(n2w k))).
Proof.
intros M T Bit Head S40 Hp Base Lim Hi Rt Grow Bn Small An NH Place Fit Large Bound O Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf7b entry z tab heap nodes next cap stride id(proj1 M)eq_refl Head S40 Hp Lim Hi Rt ltac:(lia)Grow An NH Place Fit Large Node)as(-> &Hz&Dz&Kz&ns&os&hp&Arr&Copy).
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yan pre tab 40 ns).
{ split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact(proj1 S40)|exact A40]. }
destruct(YbbU pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id&Doms&Writes).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dfin.
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
assert(Out:forall c,w2n Yz<=w2n c ->~YVh ns next c).
{ intros c High(k&In&E);subst c;rewrite(Yri ns next(n2w k)(2*cap)Rn Bn)in High;
[rewrite w2n_n2w,N.mod_small in High;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]. }
assert(Hfield:forall off,off<88 ->w2n Yz<=w2n(tab+n2w off)%w)by(intros off Oo;rewrite Yq by lia;lia).
assert(Dall:memaddrs fin=memaddrs s)by(rewrite Dfin;exact Dz).
change(ret=ValWord next/\Ydh fin tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs fin=memaddrs s/\
(forall off,List.In off[0;24;56] ->memory fin(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,Yf7Y fin tab heap ns os hp cap stride/\Yp1 fin ns bits live tag/\
YkP fin ns next 24 bit/\(forall k,List.In k[0;8;16;24] ->memaddrs fin(YbQ ns next(n2w k)))).
assert(HK:forall off,off<88 ->memory fin(tab+n2w off)%w=memory z(tab+n2w off)%w)by(intros off Oo;rewrite Writes,YTM by exact(Out _(Hfield off Oo));reflexivity).
split;[exact Id|split;[|split;[exact Dall|split]]].
- apply(header_transfer z fin);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz].
- intros off In;rewrite HK by(cbn in In;lia);exact(Kz off In).
- assert(Cp:code pre=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Node)(proj1 M)).
pose proof(globals_check_sound _ YAP Y3p eq_refl pre fin _ Cp Tail)as Gfin.
exists ns,os,hp;split;[|split;[|split]].
+refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yo;rewrite Gfin;exact Hpz].
+apply(Yf7X s fin nodes ns bits live tag);[|intros j k Lj K|exact O].
*intros j k Lj K.
assert(Bj:w2n j<=cap)by exact(Bound j Lj).
assert(Nj:~YVh ns next(YbQ ns j(n2w k))).
{ intros(o&In&E);destruct(Yf77 ns j next(2*cap)k o Rn ltac:(lia)Bn ltac:(lia)ltac:(cbn in In;lia)E)as(Ej&_);subst j;lia. }
rewrite Writes,YTM by exact Nj.
change(memory z(YbQ ns j(n2w k))=memory s(YbQ nodes j(n2w k))).
destruct K as[->|[->| ->]];[exact(Copy j 1 Bj ltac:(lia))|exact(Copy j 2 Bj ltac:(lia))|exact(Copy j 3 Bj ltac:(lia))].
*rewrite Dall,(proj2 M);apply(Yf7W ns j(2*cap)k);[lia|rewrite<-YE2;lia|exact Al1|pose proof(Bound j Lj);lia|destruct K as[->|[->| ->]];cbn;auto].
+split;[unfold Yft;rewrite Writes;unfold initialized_word,YbVz|rewrite Dfin;exact(Doms 24 ltac:(cbn;auto 5))].
destruct(decide(_=YbQ ns next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
+intros k In;rewrite Dfin;exact(Doms k In).
Qed.
 
Theorem Yf7d {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root heap:word 64)size stride cap value ret live tag:YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->aligned 3 nodes ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->exists ns os hp,Yf7Y t tab heap ns os hp cap stride/\
Yp1 t ns(n2w size*n2w 8)%w(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
Ydh t tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride/\YmN t tab heap ns os(pos+n2w 1)%w size stride(2*cap) /\
(Yan t tab 56 root \/Yan t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Nx Cap1 Ps Small Hp Base Lim Hi An Place Fit Large Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist&KH&_&Width&_&Rk&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&Ro&NH&OH&NO).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;unfold YV in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Yds in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap/\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yf7B entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(YeWW entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24&_& -> &Gz&Next&Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YeWP tab nodes ord cap next pos Dist B ltac:(lia))as(Hd&Ho&_).
assert(R56:Yan z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yj;rewrite(Yf65 entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yq by lia;unfold YV in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off&In&Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Tail.
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs2&pc2&ls2&sh2&id2&z2&fin2&Args2&Look2&Call2&Tail2& ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yat;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as<-.
assert(Fn2:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in*end.
pose proof Layout as(_&_&_&_&_&_&L0z&L8z&L32z&Nsz&L24z&L48z).
assert(M2:mapped entry2)by exact(YQ _ entry _ _ Call M).
assert(Hp2:Yo entry2 heap)by(unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp).
assert(Bd:forall i,live i ->w2n i<=cap)by(intros i L;destruct(Live i L);lia).
assert(Gr:cap<w2n(next+n2w 1)%w)by lia.
destruct(Yf7c entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride id2(n2w size*n2w 8)%w live tag M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt
Gr ltac:(lia)Small An NH Place Fit Large Bd Lz Call2)as(-> &Hz2&Dz2&Kz2&ns&os&hp&Arr&Lns&Vni&Dni).
assert(Lone:Yp1 z nodes(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
{ intros i ->;split;[exact V24|split;[lia|intros Ne;contradiction]]. }
destruct(Yf7c entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride(ValWord(next+n2w 1)%w)(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia)Small An NH Place Fit Large ltac:(intros i ->;lia)Lone Call2)as(_&_&_&_&ns' &os' &hp' &Arr' &Lnl&_&_).
assert(Ens:ns'=ns)by(pose proof(proj1(proj2 Arr))as X;pose proof(proj1(proj2 Arr'))as Y;rewrite X in Y;injection Y as ->;reflexivity).
subst ns'.
assert(Vnl:YkP z2 ns next 24(n2w size*n2w 8)%w)by exact(proj1(Lnl next eq_refl)).
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2'.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yan pre2 tab 40 ns).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;change(memaddrs entry2(tab+n2w 40)%w);exact(proj1 Nsz)|exact A40]. }
assert(Sep2:Yvj tab ns(2*cap))by(unfold Yvj;pose proof(w2n_lt Yz);lia).
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:Yp1 pre2 ns(n2w size*n2w 8)%w live tag)by exact Lns.
assert(VniP:YkP pre2 ns(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:YkP pre2 ns next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(Yf79 pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)NiNl NiN NlN NiP FNi FNl Ln(fun i L=>ltac:(pose proof(Bd i L);lia))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Dni 8 ltac:(cbn;auto))(Dni 16 ltac:(cbn;auto))Tp2(Ydj _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(Yf7D pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp2(Ydj _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin&Hkeep&R56').
assert(Cz2:code pre2=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call2)Cp).
pose proof(globals_check_sound _ YAP YuB eq_refl pre2 fin2 _ Cz2 Tail2)as Gfin.
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
assert(Dz2s:memaddrs z2=memaddrs z)by(rewrite Dz2;reflexivity).
assert(HK:forall off,off<88 ->off<>56 ->memory fin2(tab+n2w off)%w=memory z2(tab+n2w off)%w)by(intros off O1 O2;exact(Hkeep off O1 O2)).
change(exists ns0 os0 hp0,Yf7Y fin2 tab heap ns0 os0 hp0 cap stride/\
Yp1 fin2 ns0(n2w size*n2w 8)%w(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
Ydh fin2 tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride/\YmN fin2 tab heap ns0 os0(pos+n2w 1)%w size stride(2*cap) /\
(Yan fin2 tab 56 root \/Yan fin2 tab 56(next+n2w 1)%w) /\memaddrs fin2=memaddrs s).
exists ns,os,hp;split;[|split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]]].
- refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yo;rewrite Gfin;exact Hpz].
- apply(header_transfer z2 fin2);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz2].
- pose proof Lay as(_&_&Pos0&Wd&Sz&_).
assert(Slot:forall off w,off<88 ->off<>56 ->Yan z2 tab off w ->Yan fin2 tab off w).
{ intros off w O1 O2(Dm&Vm);split;[rewrite Dfin;exact Dm|unfold Yj;rewrite HK by lia;exact Vm]. }
assert(SlotZ:forall off w,List.In off[0;24] ->Yan z tab off w ->Yan z2 tab off w).
{ intros off w In(Dm&Vm);split;[rewrite Dz2s;exact Dm|unfold Yj;change(memory z2(tab+n2w off)%w=panSem.Word w);rewrite(Kz2 off ltac:(cbn in In|-*;tauto));exact Vm]. }
refine(conj _(conj _(conj Pos0(conj Wd(conj Sz(conj _(conj _(conj _(conj _(conj _(conj _ _))))))))))).
+unfold YeWO,YV;pose proof(w2n_lt Yz);lia.
+unfold YV;lia.
+pose proof(w2n_lt Yz);lia.
+apply Slot;[lia|lia|exact(SlotZ 0 _ ltac:(cbn;auto)L0z)].
+apply Slot;[lia|lia|exact(Hz2 8 _(or_intror(or_intror(or_intror eq_refl))))].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 32)%w);rewrite Dz2s;exact(proj1 L32z)|exact A32]].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2s;exact(proj1 Nsz)|exact A40]].
+apply Slot;[lia|lia|exact(SlotZ 24 _ ltac:(cbn;auto)L24z)].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 48)%w);rewrite Dz2s;exact(proj1 L48z)|exact A48]].
- assert(R56z2:Yan z2 tab 56 root).
{ split;[change(memaddrs z2(tab+n2w 56)%w);rewrite Dz2s;exact(proj1 R56)|unfold Yj;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite(Kz2 56 ltac:(cbn;tauto));exact(proj2 R56)]. }
destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dfin;exact(proj1 R56z2)|unfold Yj]).
+change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;exact(proj2 R56z2).
+change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.
Lemma Yf7e {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap:word 64)live tag size stride cap value ret:YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->aligned 3 nodes ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yok=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\
(Yf7H t tab keys nodes ord pos next root size stride cap live tag \/exists bit root' ns os hp,w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\Yf7Y t tab heap ns os hp cap stride/\
Yf7H t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&_&NH&_).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;unfold YV in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YbbK s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yf7G pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)as(Lf&Df&Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Yf7H(Yl t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+apply(Yf7E pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yj;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf6g pre fin YjH nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia)
(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydj _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:Yo u heap)by(unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(Yf7d u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag
ltac:(change(YmN(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydh(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN
Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(Yp1(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yan(Yl u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(ns&os&hp&Arr&Lf&Hf&Yf&Rf&Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yl u)=memaddrs(Yl s));rewrite Fr;reflexivity).
split;[exact Dt|right].
assert(ArrT:Yf7Y t tab heap ns os hp cap stride)by(change(Yf7Y(Yl t)tab heap ns os hp cap stride);rewrite Frame,<-End;exact Arr).
destruct Rf as[Rf|Rf];[exists d,root,ns,os,hp|exists d,(next+n2w 1)%w,ns,os,hp];(split;[exact Dsm|split;[auto|split;[exact ArrT|]]]).
+change(Yf7H(Yl t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride(2*cap)
(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
+change(Yf7H(Yl t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride(2*cap)
(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.
Theorem Yf7f {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap:word 64)live tag size stride cap value ret:YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->YV keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->aligned 3 nodes ->
((w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->YjA cap stride ->YjK cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\
(Yf7H t tab keys nodes ord pos next root size stride cap live tag \/exists bit root' ns os hp,w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\Yf7Y t tab heap ns os hp cap stride/\
Yf7H t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(Ykb live(next+n2w 1)%w next)(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Width Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in*;lia).
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf6e entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf& -> &Valid&Tag).
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Yms eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yrd,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Yok=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yl st0)=memaddrs(Yl s));rewrite F0;reflexivity).
assert(Hp0:Yo st0 heap)by(unfold Yo;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
destruct(Yf7e st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap live tag size stride cap value ret
ltac:(change(YmN(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Cap1 Ps Small Bsz Hp0 Base Lim Hi An Place Fit Large Live
ltac:(change(Yp1(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr
ltac:(change(Yan(Yl st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst
ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr
ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl&Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
End Q2j.
Module QAT.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
 
Definition Yf7g(cap:N):Prop:=exists k,cap=4*2^k.
Lemma Yf7h cap:Yf7g cap ->N.Even cap.
Proof. intros(k& ->);exists(2*2^k);lia. Qed.
Coercion Yf7h:Yf7g>->N.Even.
Lemma Yf7i cap:Yf7g cap ->Yf7g(2*cap).
Proof. intros(k& ->);exists(k+1);rewrite N.pow_add_r;change(2^1)with 2;lia. Qed.
Lemma Yf7j:Yf7g 4.
Proof. exists 0;reflexivity. Qed.
 
Definition YmV {F}(s:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:=exists keys nodes ord pos next root tag cap,Yf7H s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag/\
YV keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbQ nodes i(n2w k))) /\
((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) /\
w2n next<=cap/\Yf7g cap/\2<=cap/\cap<134217728/\stride<1048576/\size*8<dimword 64/\(size=20 \/size=52) /\
aligned 3 nodes/\w2n Yz<=w2n tab/\YaJ sourceBase(globals s) /\
((keys=okeys/\nodes=onodes/\ord=oord/\cap=ocap/\w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys/\w2n keys+(cap+1)*stride<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n ord/\YaJ(w2n ord+(cap+1)*8)(globals s))).
Lemma Yf7k cap stride:cap<134217728 ->stride<1048576 ->YjA cap stride/\YjK cap stride.
Proof.
intros C S;split;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia.
Qed.
Lemma Yf7l(live:word 64->Prop)(next:word 64)i:0<w2n next ->w2n next+2<dimword 64 ->(forall j,live j<->0<w2n j<w2n next) ->Ykb live(next+n2w 1)%w next i<->0<w2n i<w2n next+2.
Proof.
intros Z B L;unfold Ykb;rewrite L.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yf7O with(n:=dimword 64);lia).
split;[intros[H|[->| ->]];lia|intros H].
destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia].
Qed.
 
Theorem Yf7m {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YmV t tab okeys onodes oord ocap size stride/\memaddrs t=memaddrs s.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run.
destruct(Yf7k cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Run':=Run).
pose proof(Y2v s t(Yi guestFn_htab_set)_ sourceBase ltac:(vm_compute;reflexivity)M Floor Run(or_intror(ex_intro _ _ eq_refl)))as Floor'.
assert(PlaceT:(keys=okeys/\nodes=onodes/\ord=oord/\cap=ocap/\w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys/\w2n keys+(cap+1)*stride<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n ord/\YaJ(w2n ord+(cap+1)*8)(globals t))).
{ destruct Place as[Orig|(Sk&KE&NO&Ford)];[left;exact Orig|right;split;[exact Sk|split;[exact KE|split;[exact NO|]]]].
exact(Y2v s t(Yi guestFn_htab_set)_ _ ltac:(vm_compute;reflexivity)M Ford Run(or_intror(ex_intro _ _ eq_refl))). }
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf7P s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
split;[|exact Dt].
exists keys,nodes,ord,pos',next',root',tag',cap.
repeat(split;[eassumption|]);exact PlaceT.
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf7f s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]);split;try exact Dt.
+exists keys,nodes,ord,pos,next,root,tag,cap.
split;[exact Same|split;[exact KN|split;[intros i k Bi In;rewrite Dt;exact(Mapped i k Bi In)|split;[right;exact(conj Rr Np)|]]]].
repeat(split;[eassumption|]);exact PlaceT.
+pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
assert(Lim:w2n Yz=2952790016)by exact YE2.
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yf7O with(n:=dimword 64);try rewrite Yf7O with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yf7O with(n:=dimword 64);lia).
exists hp,ns,os,(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w),(2*cap).
destruct Post' as(O' &H' &L' &R').
split;[split;[|exact(conj H'(conj L' R'))]|].
{ apply(Yf7M t ns _(Ykb(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(Ylo tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact O'].
intros i;rewrite N2;symmetry;apply Yf7l;[lia|lia|reflexivity]. }
split;[unfold YV;lia|].
split;[intros i k Bi In;rewrite(proj2 Mt);apply(Yf7W ns i(2*cap)k);[lia|lia|exact Al1|exact Bi|exact In]|].
split;[right;split;[destruct Rr' as[-> | ->];[lia|rewrite Yf7O with(n:=dimword 64);lia]|lia]|].
split;[lia|split;[exact(Yf7i cap Ev)|split;[lia|split;[lia|split;[exact Sb|split;[exact Bsz|split;[exact Width|split;[exact Al1|split;[exact Hi|split;[exact Floor'|]]]]]]]]]].
right;split;[lia|split;[lia|split;[lia|exists hp';split;[exact Hpz|lia]]]].
Qed.
 
Theorem Yf7n {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n Yz<=w2n a ->YFl a tab okeys onodes oord stride ocap ->memory t a=memory s a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run High Apart.
destruct(Yf7k cap stride Cb Sb)as(Fit&Large).
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Y6E tab keys nodes ord stride cap)by(unfold Y6E;lia).
destruct Floor as(hp&Hpg&Lo&Up).
assert(Ap:YFl a tab keys nodes ord stride cap).
{ destruct Place as[(-> & -> & -> & -> &_)|(_&KE&NO& (hp2&Hpg2&L2&U2))];[exact Apart|].
rewrite Hpg in Hpg2;injection Hpg2 as<-.
destruct Apart as(St&_);unfold YFl,Yth;split;[exact St|lia]. }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- assert(Empty:Yd7 s tab)by exact(proj2 Rs).
pose proof(Yf68 s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold Yth in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf6H a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf6I a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf6F _ tab i ltac:(lia)R1 St);reflexivity.
- apply(Yf76 s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large High O Rr
ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.
Definition Yf7o {F}(start:state 64 F)tab okeys onodes oord ocap size stride(u:state 64 F):=YmV u tab okeys onodes oord ocap size stride/\memaddrs u=memaddrs start/\
forall a,w2n Yz<=w2n a ->YFl a tab okeys onodes oord stride ocap ->memory u a=memory start a.
 
Theorem Yf7p {F}(start t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride rv:mapped start ->Ya start(strlit "dst")tab ->YmV start tab okeys onodes oord ocap size stride ->evaluate(Yi guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->Yf7o start tab okeys onodes oord ocap size stride t.
Proof.
intros M Dst Ready Run.
change(Yf7o start tab okeys onodes oord ocap size stride(Yl t)).
refine(YbkP start(Yf7o start tab okeys onodes oord ocap size stride)(proj1 M)_ t rv Run _).
- intros entry finish v At Set_(R&D&Keep).
destruct(YbkV start entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_&_).
assert(Me:mapped entry)by exact(path_mapped _ _ _ _ M At).
assert(Re:YmV entry tab okeys onodes oord ocap size stride)by exact R.
destruct(Yf7m entry finish tab okeys onodes oord key ocap size stride(Word val)v Re Me T K V Set_)as(R' &D').
split;[exact R'|split;[change(memaddrs finish=memaddrs start);rewrite D';exact D|]].
intros a High Ap;change(memory finish a=memory start a).
rewrite(Yf7n entry finish tab okeys onodes oord key a ocap size stride(Word val)v Re Me T K V Set_ High Ap);exact(Keep a High Ap).
- split;[exact Ready|split;[reflexivity|intros;reflexivity]].
Qed.
Lemma Yf7q(base:word 64)off:aligned 3 base=true ->off mod 8=0 ->scratchStart<=w2n base ->w2n base+off+8<=scratchEnd ->scratchEnd<=dimword 64 ->ordinaryDomain(base+n2w off)%w.
Proof.
intros Al O Lo Hi D.
apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
assert(W:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
apply scratch_in_ordinaryDomain;rewrite W;[rewrite N.Div0.add_mod,Al,O;reflexivity|lia].
Qed.
 
Theorem Yf7r {F}(s:state 64 F)(tab keys nodes ord parent:word 64):mapped s ->YrW tab keys nodes ord parent 24 4 ->
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj s tab i=panSem.Word w) ->aligned 3 tab=true ->aligned 3 nodes=true ->w2n parent<=scratchEnd ->YaJ sourceBase(globals s) ->YmV s tab keys nodes ord 4 20 24.
Proof.
intros M Ord H At An Pe Floor.
pose proof Ord as(Lo&ON&NK&KT&TP).
destruct(Yf69 tab keys nodes ord parent 24 4 Ord)as(Dist&KH).
assert(SE:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(SS:w2n Yz=scratchStart)by(rewrite YE2,YeWc;reflexivity).
assert(HD:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros off O8 Om;rewrite(proj2 M);apply Yf7q;[exact At|exact Om|lia|lia|exact SE]. }
assert(Slot:forall off w,off<88 ->off mod 8=0 ->List.In(off,w)(Y23 keys nodes ord) ->Yan s tab off w).
{ intros off w O8 Om In;split;[exact(HD off O8 Om)|exact(H off w In)]. }
exists keys,nodes,ord,(n2w 0),(n2w 1),(n2w 0),(fun _=>n2w 0),4.
split;[split;[|split;[|split]]|].
- intros i L;cbv beta in L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- intros off w Cases;destruct Cases as[E|[E|[E|E]]];injection E as -> ->;
(split;[apply HD;reflexivity|apply H;cbn;tauto]).
- refine(conj Dist(conj KH(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))));try(apply Slot;[lia|reflexivity|cbn;tauto]);try lia;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt parent);lia.
- apply Slot;[lia|reflexivity|cbn;tauto].
- split;[unfold YV;lia|].
split;[intros i k Bi In;rewrite(proj2 M);assert(Kb:k<32)by(cbn in In;lia);assert(Fw:w2n(YbQ nodes i(n2w k))=w2n nodes+w2n i*32+k)by(rewrite(Yri nodes i(n2w k)4);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);cbn in In;lia]|pose proof(w2n_lt parent);lia|exact Bi|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]);apply scratch_in_ordinaryDomain;rewrite Fw;[|lia];apply aligned_iff in An;change(w2n nodes mod 8=0)in An;assert(K8:k mod 8=0)by(cbn in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity);rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),An,K8,N.add_0_l;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity|].
split;[left;split;[reflexivity|split;[reflexivity|reflexivity]]|].
split;[change(w2n(n2w 1:word 64))with 1;lia|split;[exact Yf7j|split;[lia|split;[lia|split;[lia|split;[change(dimword 64)with 18446744073709551616;lia|split;[left;reflexivity|split;[exact An|split;[lia|split;[exact Floor|]]]]]]]]]].
left;repeat split;try reflexivity;[lia|pose proof(w2n_lt parent);lia].
Qed.
 
 
 
End QAT.
Module Qb9a.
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
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ QBq QGE Qhy Qgk Qad6 Qqe QdE QdZ Qap Qa5 QQ4 QRG QRV Qd6 QgB QakM Qaq Qei QakZ Q7a.
Lemma Yf7s {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall i,List.In i[144;216] ->Yj t ev i=Yj s ev i) ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp&old&fresh&warm&dst&cap&Layout&Dst&Cap&Size&Sep)]Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H&Al&Lim&_).
apply(YdgO s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+unfold Yo;rewrite Keys by(cbn;auto);exact H.
+lia.
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+intros a Live;apply Words;pose proof(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem Yf7t {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Ygu s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/w2n ev<=w2n addr) ->YdDC ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct Side as[L|H].
-- exact(YdAU s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr L).
-- exact(proj1(YdDH s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)addr ltac:(lia)Away).
*destruct(YbUa s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(Yf7s s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _(Yv5 k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run).
- intros addr Small;apply Cells;[auto|intros i I;apply Yqj;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+right;destruct I as[<-|[<-|[]]];rewrite Yq by lia;lia.
+intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia.
Qed.
Import QxF Qrq Qv3 Q7a QBr QXc QaZ QnW Qce QyS.
Lemma Yf7u {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya5 s ev rec ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
assert(Ven:Yyj en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yf7s s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
pose proof(Yf7t en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(Yf7s z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
pose proof(Yf7t en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(Yf7s z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem Yf7v {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first/\Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu&Vu).
pose proof(YQ _ _ _ _ SetData M)as Mu.
split.
- apply(YqR(Yzh p)u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _(Ydgo _ Q)Mu Fr Iu Push).
destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YYb 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YYb 1],u)=(r,t))in Push];eapply(Yf7u u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr(proj1 Iu)Vu);eassumption.
Qed.
End Qb9a.
Module QU4.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a QBr Qb9a QQ4 QJv Q9W.
Definition Yf7w(offsets:list N):=forallb(fun i=>(i<?280) &&negb(i=?144) &&negb(i=?216))offsets.
Lemma Yf7x {F}(s t:state 64 F)p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->forallb(YbNt(Ydx names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->bound_frame_writes(Ydx names)offsets p=true ->Ypt p=true ->Yf7w offsets=true ->forallb(fun k=>call_global_check k(preserves_key k 6)p)Yl2=true ->evaluate(p,s)=(r,t) ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Low&Roof&_)Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(YbNs _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ EvChecks)(YbNu _ _ Calls)Writes Dist)as Sep.
exact(Yg3 p s a(proj1 M)Sep(p,s)(reached_root _ _)Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280/\i<>144/\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A&B) &C);apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf7s s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(YbI k _(Ybx k 6)p(proj1(forallb_forall _ _)Keys k I)s t r(proj1 M)Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite Yq in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia.
Qed.
Corollary Yf7y {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YnM,s)=(r,t) ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(Yf7x s t YnM r ev Ydgp accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End QU4.
Module Qb9b.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Q9L QaMg QaP Qmf QLT.
Theorem Yf7z {F}(s t:state 64 F)child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH ev ->w2n child+280<=w2n ev ->w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->holds(YcNL child 88 logs 8)(memory s) ->holds(YcNL child 136 tab 24)(memory s) ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydb,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(FloorEv&Limit&_)Gap LogFit TabFit Logs Table((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaL YI Ydb s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yevc en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G&Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YAZ ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;now rewrite Keys.
+intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
Qed.
End Qb9b.
Module QSN.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QZ QTn QyS QxF Qrq Qab Qpj QbU QQo Qa2 Qbt Qag QmG QY Qb9b QAv QBr Q7a QJv QaP QaMg QQ3 Q9W.
Definition Yf80 {F}(s:state 64 F)child:=YIp(memory s)child 168 264/\ YIp(memory s)child 176 272.
Definition Yf81 {F}(s:state 64 F) (child parent:word 64):=w2n child+280<=w2n parent/\ exists logs tab,w2n logs+24<=w2n child/\w2n tab+88<=w2n child/\
holds(YcNL child 88 logs 8)(memory s) /\holds(YcNL child 136 tab 24)(memory s).
End QSN.
Module Qb9c.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Q9L QaMg QaP Qmf QLT QU4 QQ4 Qb9a QAv QSN.
Lemma Yf82 {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->Yf80 s child ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh0,s)=(None,t) ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(Ac&St)V Run;destruct(YaL YI Yh0 s)as(k&W).
destruct(YeYn s t child k M Ch Ac St Run W)as(_&Cells&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf7s s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma Yf83 {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Ya s(strlit "child")child ->Yf81 s child ev ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydb,s)=(None,t) ->Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv&Limit&_)Ev Ch(Gap&logs&tab&LogFit&TabFit&Logs&Table)V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaL YI Ydb s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yevc en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G&Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YAZ ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf7s s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia.
Qed.
End Qb9c.
Module Qb9d.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl QRV Qd6 QeA QaP Qas QRG QakZ Q7a QcX Qmt Qakb Qakc QJ QaC Qdr QTn QQ4 Qd3 QbK QTD QakK Qaka Q8b.
Lemma Yf84 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoJ,s)=(None,t) ->
(forall i,YmO i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,YmO i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->|[->| ->]];apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,YmO i ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->|[->| ->]]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with|- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,YmO i ->Yj t ev i=Yj s ev i)) ->goal)end.
{ intros(Key&Fields);exact(conj Fields(YiV s t ev Key Fields)). }
apply Enough;destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YSQ s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct Ix as(((hp&old&fresh&warm&Ptr&Al&Hi&_) &_) &_).
destruct(YdgB s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yz)with scratchStart in Span;lia|exact(Away i I)].
+destruct(Ydh2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&_).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(YaL YI YoJ s)as(k&W).
destruct(Ydg4 s t ev dst cap len k(proj1 M)Ev Len Cap(YSQ s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End Qb9d.
Module QWx.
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
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ QBq QGE Qhy Qgk Qad6 Qqe QdE QdZ Qap Qa5 Qah QcY Qbl Qe0 QbK QkX Qby Qka QxF Qrq Qv3 Q7a QBr QXc QaZ QnW Qce QyS Qei Qd3 Qb9d Qb9a QQ4.
Lemma Yf85 {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->
(forall i,YmO i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,YmO i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold YmO in I;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,YmO i ->YdDC ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold YmO in I;apply Yds in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(YbI _ _(Ybx _ 6) (Yi guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
enough(Fields:forall i,YmO i ->Yj t ev i=Yj s ev i)by exact(conj Fields(YiV s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDH s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUa s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yf86 {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya5 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,YmO i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yf85 en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yf85 en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem Yf87 {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,YmO i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu&Vu).
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Yf84 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields&SetBuffer).
enough(Pushed:(forall i,YmO i ->Yj t ev i=Yj u ev i) /\(Yad u ev ->Yad t ev)).
{ destruct Pushed as(Fields&Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YYb 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YYb 1],u)=(r,t))in Push];eapply(Yf86 u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End QWx.
Module Qh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QHQ Qrg Qwj Qtm Qce QaI Qbx Qba QaF Qa1 QCT Q9c QeF QdV QkA QdE.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Definition Yl3(s:state 64 F):Prop:=exists ev rec a b,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\
Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma YpC(s t:state 64 F):Yl t=Yl s ->Yl3 s ->Yl3 t.
Proof.
intros Eq(ev&rec&a&b&Fr&Lo&Gap&L);exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(Yik s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma Yf88(s:state 64 F)child:YF s child ->Yl3 s ->YCY s child.
Proof.
intros Active(ev&rec&a&b&Fr&Lo&Gap&Stack&Tables& (hp&Rows) &Links).
pose proof(proj1 Stack)as E;unfold YF in E,Active;rewrite Active in E;injection E as<-.
exists hp,a,b;split;[destruct Fr as(_&Max&_);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition Yf89(s:state 64 F)(op:word 8):Prop:=YdDw s op \/YwC YcH 3(w2w op)=true.
End ActiveDriver.
End Qh8.
Module Qb9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QoR Qrg Qwj Qtm Qce QaI Qk3 Qbx QDl Qpi QRU Qak QGF Q14 Q2g Qad QVu Qh8 Q9c QdV QiT QIl QHQ QdE.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Yl3 F bs pl rows n bo arr tx log builder msg fence first).
Definition Yf8A(x:state 64 F):=W x/\YF3 x.
Lemma Yf8B(x y:state 64 F):Yl y=Yl x ->Yf8A x ->Yf8A y.
Proof.
intros E(A&B);exact(conj(YpC bs pl rows n bo arr tx log builder msg fence first x y E A)
(YdeS x y E B)).
Qed.
End Combined.
End Qb9e.
Module QoT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import Qrg Qtm Qce QaI Qk3 Qbx QDl Qpi QRU Qak QGF Q14 Q2g Qad QVu Qh8 Q9c QdV QiT QIl QHQ QdE Qb9e QO7 Qqf Qfq QakV QoR Qwj.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Yl3 F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB:= (@Yf8A F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 F=>Yet x bs pl rows n bo arr tx log builder msg fence first).
Definition YeQ(x:state 64 F):=Ix x/\WB x.
Lemma Ypv(x y:state 64 F):Yl y=Yl x ->YeQ x ->YeQ y.
Proof.
intros E(I&B);split;[exact(YKV x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|exact(Yf8B bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.
End Joint.
End QoT.
Module Qb9f.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap.
Lemma Yf8C {F}(s:state 64 F)hp msg child other:YdCN s hp msg other ->YH child ->w2n hp<=w2n Yz ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->exists a b,YeV s hp child a b.
Proof.
intros G Fr Limit A B;destruct(YdCO s hp msg child other G A B)as(a&b&Pa&Pb&Wa&Wb&Ra&Rb&Apart).
destruct Fr as(Low&_);change(w2n Yz<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(Y73 s hp a child(proj1 Ra)ltac:(lia))(Y73 s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End Qb9f.
Module QiK.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3.
 
Definition YbW {F}(s:state 64 F)msg off:=exists hp r,Yj s msg off=Word(Yx r) /\YaP s hp r.
Lemma Yf8D {F}(s:state 64 F)msg off hp r:YbW s msg off ->Yj s msg off=Word(Yx r) ->Ybd s hp r ->YCU s r.
Proof.
intros(top&a&WordA&Ready&Linked)WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(Ya8 s hp top r a R Ready E);exact Linked.
Qed.
Lemma Yf8E {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->YH ev ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YjS s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&_&_&_&_&_&_&_&_&_&W&Group&Unique&_).
assert(Access:YdCN s hp msg(old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(Yf8D s msg 152 hp a A(proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+apply(Yf8D s msg 160 hp b B(proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+eexists;exact(conj Group Unique). }
destruct(Yf8C s hp msg ev _ Access Fr Limit(proj1 Links)(proj2 Links))as(a&b&Pair).
exists a,b;exact(conj Tables(conj(ex_intro _ hp Pair)Links)).
Qed.
End QiK.
Module Qb9g.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QB4 QiK QoT Qpi Qd3 QbK Qcx.
 
Theorem Yf8F {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH child ->YeV s floor child account storage ->Ybg s child msg ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->YiQ s parent previous ->Yet s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh0,s)=(None,t) ->source_work YI Yh0 s=Some k ->k<=2+YeYc(memory s)child/\YeQ bs pl rows n bo arr tx log builder msg fence first t/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
(forall v,YH v ->Ybg s v msg ->Ybg t v msg).
Proof.
intros M Ch(Low&Roof&_)Access Links Fp Prev Gap Parent(Stack&Buffer)Ix E W.
destruct(YAV s bs pl rows n bo arr tx log builder msg fence first Ix)as(hp&old&fresh&warm&Layout& ((_&Cache&Idx) &Order)).
pose proof Layout as(H&Al&Hi&_&_&_&Msg&Top&_&_&_&_&Warm&Gr&_).
destruct(YUi s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> &AR&SR).
destruct Access as(A&B&A20&S52&_&_&Away&_).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(YeYp s t child hp account storage k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A B A20 S52 AR SR Away E W)as(Price&AT&ST&Write).
pose proof(fun key=>YeYl s t None key(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YeYv s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New&Keep).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys;exact H).
destruct(YdgK s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh[account;storage]Layout H Ptr(N.le_refl _)Cache Idx Dom Byte Keep)as(Ct&It).
assert(Slots:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i Fit;unfold Yaa;rewrite Keep;[reflexivity|right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(YeYq s hp account AR)in In|apply(YeYq s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->Yj t parent i=Yj s parent i).
{ intros i Small;unfold Yj;apply High;destruct Fp as(Base&Fit&_).
change(w2n parent+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:Ya5 t parent previous).
{ destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:Yad t parent).
{ apply(YiV s t parent(Keys _));[intros i I;apply Fields;unfold YmO in I;lia|exact Buffer]. }
assert(Pt:Ybg t parent msg).
{ destruct Parent as(PA&PK);unfold Ybg;rewrite !Slots by lia.
split;unfold Yaa in*;unfold Yj in Fields;rewrite Fields by lia;assumption. }
assert(T:Yao t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA&AK).
assert(LA:YbW t msg 152).
{ exists hp,account;split;[rewrite Ybp,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:YbW t msg 160).
{ exists hp,storage;split;[rewrite Ybp,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(Yf8E t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a&b&G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v(Base&Fit&_) (Va&Vk).
change(w2n v+280<=2965299200)in Fit.
unfold Ybg;rewrite !Slots by lia.
split;unfold Yaa in*;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in*;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
Import QCT.
 
End Qb9g.
Module QUG.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QB4 QiK QoT Qpi Qd3 QbK Qcx Qb9g QQ4 Qcp.
 
Theorem Yf8G {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yyj u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yh0,u)=(None,z) ->source_work YI Yh0 u=Some k ->k<=2+YeYc(memory u)child/\YeQ bs pl rows n bo arr tx log builder msg fence first z/\
Yee z parent previous bs pl rows n bo arr tx log builder msg fence first/\
Yyj z parent bs pl rows n bo arr tx log builder msg fence first/\
(forall a,scratchStart<=w2n a ->memory z a=memory s a) /\
(forall v,YH v ->Ybg s v msg ->Ybg z v msg).
Proof.
intros(_& (ev&rec&a&b&Fc&_&_& (Ev&_) &_& (floor&Rows) &Links) &_)Ch Fp Low Gap Parent M Name Active Buf Valid View Call W.
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:YeV u floor child a b).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u floor a Mem Dom Byte Ra)(conj(YhF s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(Ynw s u child msg Mem Links)as Lu.
destruct(Yf8F u z child floor a b parent previous k bs pl rows n bo arr tx log builder msg fence first
M Name Fc Ru Lu Fp Low Gap(Ynw s u parent msg Mem Parent)
(conj(proj1 Active)Buf) (proj2 Active)Call W)as(Price&Joint&High&Frames).
destruct(YeYx u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post&Vz).
split;[exact Price|split;[exact Joint|split;[exact Post|split;[exact Vz|split]]]].
- intros addr Hi;rewrite High by exact Hi;now rewrite Mem.
- intros v Fr L;exact(Frames v Fr(Ynw s u v msg Mem L)).
Qed.
End QUG.
Module Qb9h.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx.
Definition Yf8H {F}(s t:state 64 F)ev:=
(forall i,YmO i ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev).
Lemma Yf8I {F}(s u t:state 64 F)ev:Yf8H s u ev ->Yf8H u t ev ->Yf8H s t ev.
Proof. intros(A&P)(B&Q);split;[intros i I;now rewrite(B i I),(A i I)|auto]. Qed.
Lemma Yf8J {F}(s t:state 64 F)ev r:mapped s ->YF s ev ->evaluate(YnM,s)=(r,t) ->Yf8H s t ev.
Proof.
intros M Ev E;assert(Fields:forall i,YmO i ->Yj t ev i=Yj s ev i).
{ intros i I;apply(YLS s t ev r(proj1 M)Ev E);intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]],J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
split;[exact Fields|apply(YiV s t ev);[apply(Y7r s t r _(proj1 M)E)|exact Fields]].
Qed.
Theorem Yf8K {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=YjF \/p=Yld) ->mapped s ->YH ev ->
(forall f u,(f=Yh0 \/f=Ydb) ->evaluate(f,s)=(None,u) ->Yee u ev rec bs pl rows n bo arr tx log builder msg fence first/\Yyj u ev bs pl rows n bo arr tx log builder msg fence first/\Yf8H s u ev) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yf8H s t ev.
Proof.
intros Which M Fr Prefix Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run.
destruct(YpG Yh0 _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Prefix _ _(or_introl eq_refl)Roll)as(Ia&Va&Pa);pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(YpG YUW _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(YpG YpL _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgq a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7y a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
apply(Yf8I s a t ev Pa);apply(Yf8I a c t ev(Yf8J a c ev None Ma(proj1(proj1 Ia))Account)).
exact(Yf87 c t Yz4 ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_introl eq_refl)(YQ _ _ _ _ Account Ma)Fr Ic Vc End Flow).
- destruct(YpG Ydb _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Merge&End).
destruct(Prefix _ _(or_intror eq_refl)Merge)as(Ia&Va&Pa);apply(Yf8I s a t ev Pa).
exact(Yf87 a t Yue ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_intror eq_refl)(YQ _ _ _ _ Merge M)Fr Ia Va End Flow).
Qed.
End Qb9h.
Module Qb9i.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx QoT QUG Qb9h QdE Qhy Qb5 Q7f QdV Qcx Qbl QcY Qby QJv Qah Qpi Qai.
Import QIe QaP Qad7 QDl QoR QiT QCT QhF Qcp Q9L QaMg Qmf QLT.
Lemma Yf8L {F}(s u:state 64 F)parent previous bs pl rows n bo arr tx log builder msg fence first:YeQ bs pl rows n bo arr tx log builder msg fence first s ->YH parent ->Ybg s parent msg ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->exists a b,Ydc u bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros(_& (ev&rec&a&b&_&_&_&_&G) &_)Fr Links Active View.
destruct(YdEr s _ _ _ _ _ _ _ _ _ _ _ _ ev parent a b G Fr Links)as(_& (floor&A&B&Wa&Wb&Ra&Rb&Sep) &_).
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
exists a,b;split;[exact(proj1(proj1(proj2 Active)))|split;[|exact(Ynw s u parent msg Mem Links)]].
exists floor;unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u floor a Mem Dom Byte Ra)(conj(YhF s u floor b Mem Dom Byte Rb)Sep)))))).
Qed.
End Qb9i.
Module Qb9j.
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
Import QY.
Import QcY Qa8 Qf9 QaG Qa9X Qa9Z QJ Qaa Qap QZ Qdr QaP QaMg QLT Qb5A Qb5B.
Import Qmf Qab Qy7 Qbl QaMd QaMW ProtectedGlobal Qag Qcc QaF QAv Qrq QmG QbD.
Import Qa2.
Lemma Yf8M {F}(s t:state 64 F)r key:List.In key(map strlit["bs";"ts";"ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->code s=Yh ->evaluate(Ydb,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intro In;apply(YbI key _(Ybx key 12)Ydb).
repeat destruct In as[<-|In];try contradiction;vm_compute;reflexivity.
Qed.
End Qb9j.
Module Qb9k.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbH Qdk QaS Qf4 Qad Qip QmG Qae QQ Qat QaE Qmf Qak QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Definition Yf8N:=map strlit["incorporate_child_on_error";"memcpy";"lst_push";"log_append";"htab_item";"htab_find_leaf";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";"htab_union_into";"incorporate_child_on_success"].
Definition Yf8O:=fold_left Yqn Yf8N YMp.
Example success_heap_checked:arena_check Yf8O Ydb=true.
Proof. vm_compute;reflexivity. Qed.
Import Qik.
Lemma Yf8P {F} p(s t:state 64 F)hp r:arena_check Yf8O p=true ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(p,s)=(r,t) ->successful r ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz.
Proof.
intros Checked M Ptr Al Limit E Good.
assert(Frontier:@Y7c(YaJ(w2n hp))F p).
{ refine(YpQ _(YsP(w2n hp))_ _ _ Checked).
exact(YoE Yqn(@YsC(YaJ(w2n hp))F)
(@YCP(YaJ(w2n hp))(YsP(w2n hp))F)Yf8N YMp(YbJD(w2n hp))). }
assert(Alignment:@Y7c YER F p).
{ refine(YpQ _ Y82 _ _ _ Checked).
exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)Yf8N YMp YbkA). }
destruct(Frontier s t r M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Good)as(stop&End&Span).
destruct(Alignment s t r M(ex_intro _ hp(conj Ptr Al))E Good)as(w&W&Alw);rewrite End in W;injection W as<-.
exists stop;auto.
Qed.
Lemma Yf8Q {F}(s t:state 64 F)hp:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(Ydb,s)=(None,t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz.
Proof. intros M H A L E;exact(Yf8P _ s t hp None success_heap_checked M H A L E Logic.I). Qed.
End Qb9k.
Module Q8W.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK.
Definition YAi:list N:=[8;16;24;32;40;144;216;232].
Definition Yf8R bs tx msg items parent a:=Yh8 bs tx msg items a \/exists i,List.In i YAi/\a=(parent+n2w i)%w.
Lemma Yf8S {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YH parent ->forall a,Yf8R bs tx msg((old++fresh)++warm)parent a ->YAZ parent a/\a<>(parent+n2w 96)%w.
Proof.
intros Layout(Floor&Roof&_)a[I|(i&In& ->)];change(w2n parent+280<=2965299200)in Roof.
- pose proof(Ytc s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a I)as Low.
pose proof Layout as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
split;[apply below_refund;[change(dimword 64)with 18446744073709551616;lia|lia]|].
intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YAi in In;split.
+intros j J E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;repeat destruct J as[<-|J];try contradiction;discriminate E.
+intro E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;discriminate E.
Qed.
End Q8W.
Module QLO.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W QOg QsU Qad.
Definition YNR(l data:word 64)cap:footprint:=fun a=>
(exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/
(w2n data<=w2n a/\w2n a<w2n data+8*cap).
End QLO.
Module Qb9l.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh QQ Qae Qad QgA Qbb Qpm QZ Qay Qf7 Qaw QaC QOg QaP.
Theorem Yf8T {F}(s t:state 64 F)ev entry l data hp count cap rv:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n Yz<=w2n l ->0<cap ->count<=cap ->w2n data+8*cap<=w2n l ->w2n l+24<=dimword 64 ->16*cap<dimword 64 ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yj s ev 88=panSem.Word l ->Yfg s l data count cap ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
Yfg t l base(count+1)capacity/\count+1<=capacity/\w2n base+8*capacity<=w2n l/\
Yj t base(count*8)=panSem.Word entry/\(spare=false ->w2n hp+16*cap<=w2n Yz).
Proof.
intros M H Limit Floor Pos Fit Old Room Size E Lg List Words Run;cbn zeta.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(Ytb s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Yi guestFn_lst_push,YLX s l)=(Some(panSem.Return slot),z))in Call.
destruct(YdWL s z l data hp count cap slot M H Limit Size Fit Words Call)as(-> &Header&Span).
set(base:=if count<?cap then data else hp)in*;set(capacity:=if count<?cap then cap else 2*cap)in*.
set(ptr:=(base+n2w count*n2w 8)%w)in*.
assert(Bounds:count+1<=capacity/\w2n base+8*capacity<=w2n l).
{ unfold base,capacity;destruct(count<?cap)eqn:Small;[apply N.ltb_lt in Small;lia|specialize(Span eq_refl);lia]. }
assert(Addr:w2n ptr=w2n base+count*8)by(unfold ptr;rewrite word_mul_n2w,Yq by lia;reflexivity).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&End);apply Ypj in End;subst last.
lazymatch type of Put with evaluate(_,?st0)=_=>assert(S:Ya st0(strlit "slot")ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(L:Ya st0(strlit "log")entry)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg)end.
destruct(YbK _ u(Var Local(strlit "slot")) (Var Local(strlit "log"))_ _ S L Put)as(_&Stored&Frame).
split;[|split;[exact(proj1 Bounds)|split;[exact(proj2 Bounds)|]]].
- destruct Header as(B&N&Cap);unfold Yfg,Yj;change(memory u(l+n2w 0)%w=panSem.Word base/\memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)) /\memory u(l+n2w 16)%w=panSem.Word(n2w capacity)).
rewrite !Frame;[auto| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- split;[unfold Yj;change(memory u(base+n2w(count*8))%w=panSem.Word entry);rewrite<-word_mul_n2w;exact Stored|exact Span].
Qed.
End Qb9l.
Module Qzg.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qad QLO Qb9l Qf7 QOg QsU.
Definition YiY {F}(s:state 64 F)parent(P:footprint):=exists l data count cap,Yj s parent 88=panSem.Word l/\Yfg s l data count cap/\
scratchStart<=w2n l/\w2n l+24<=w2n parent/\0<cap/\count<=cap/\w2n data+8*cap<=w2n l/\
Yin P(YNR l data cap).
Theorem Yf8U {F}(s t:state 64 F)parent entry cursor rv(P:footprint):mapped s ->YH parent ->Yo s cursor ->w2n cursor<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->YiY s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YiY t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep)E Log Run.
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf8T s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
destruct Words as(Base&N&Cap).
assert(Slot:YcMq s l P).
{ apply(YdWK s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ->Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YcMr s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yj;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
End Qzg.
Module Qb9m.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbH Qdk QaS Qf4 Qad Qip QmG Qae QQ Qat QaE Qmf Qak QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qao QcG Qmd QfE Qbj Qax Qcs QbL QJ Qaf Qbt QaS.
Definition Yf8V(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")
|Dec k _ _(Dec j _ _ _)=> (bool_decide(k=strlit "klen") &&bool_decide(j=strlit "stride")) || (bool_decide(k=strlit "cap") &&bool_decide(j=strlit "i"))
|_=>false end.
Example collection_observers:Yf8V(Yi guestFn_log_append)=true/\Yf8V(Yi guestFn_htab_set)=true/\Yf8V(Yi guestFn_htab_union_into)=true/\
forallb(YaG Yf8V writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf8W {F}(s u:state 64 F)p hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->reached Ydb s p u ->Yf8V p=true ->exists cursor,Yo u cursor/\w2n hp<=w2n cursor<=w2n Yz.
Proof.
intros M Ptr Limit At Mark.
refine(Ynf Ydb s(w2n hp) (proj1 M)_ Yf8V(proj2(proj2(proj2 collection_observers)))eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))p u At Mark).
intros q z args Site Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Ydb s q z(proj1 M)eq_refl Site)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
Qed.
End Qb9m.
Module QYV.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qad QLO Qb9l Qf7 QOg QsU.
Import Qzg Qb9m Qlk Qbu Qds Qbn QDU Qah QaU QwG Qkx QqJ QaMW Qag Qcc ProtectedGlobal Qaa.
Lemma Yf8X {F}(s t:state 64 F)parent P:memory t=memory s ->YiY s parent P ->YiY t parent P.
Proof. intro Same;unfold YiY,Yfg,Yj;now rewrite Same. Qed.
Theorem Yf8Y {F}(start s t:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydb start Yp2 s ->YiY s parent P ->evaluate(Yp2,s)=(None,t) ->YiY t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>YiY u parent P/\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->I x ->I y).
{ intros x y Data(Owned&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(Yf8X x y parent P Mem Owned)|now rewrite Mem]. }
refine(YbMj Ydb start I Yaah YOS Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YOS,Yaag;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yi guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydb start(Yi guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf8W start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf8U en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Ynd 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCt F _ Yy(fun _=>false)_ _ _ x z r(YP _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QYV.
Module Q9m.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W QOg QsU Qad QLO QT5 QTt QdZ Qf7 Qzg.
Definition Yf8Z bs tx msg items parent:footprint:=fun a=>Yf8R bs tx msg items parent a \/a=(parent+n2w 88)%w.
Lemma Yf8a {F}(start:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:Ygq start bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YH parent ->forall a,Yf8Z bs tx msg((old++fresh)++warm)parent a ->w2n a+8<=w2n hp \/w2n parent<=w2n a.
Proof.
intros Layout(_&Roof&_)a[[Low|(i&In& ->)]| ->];[left;exact(Ytc start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Low)| |];right;change(w2n parent+280<=2965299200)in Roof.
- assert(i<=232)by(unfold YAi in In;repeat destruct In as[<-|In];try contradiction;lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yf8b {F}(s t:state 64 F)parent P:YH parent ->
(forall a,YAZ parent a ->memory t a=memory s a) ->YiY s parent P ->YiY t parent P.
Proof.
intros(_&Roof&_)Keep(l&data&count&cap&Pub& (B&N&C) &Floor&Head&Rest).
change(w2n parent+280<=2965299200)in Roof;assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i).
{ intros i In;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
exists l,data,count,cap;split.
- unfold Yj;rewrite Keep;[exact Pub|intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate].
- split;[unfold Yfg;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
End Q9m.
Module Qb9n.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaY Qak QY QpU Qlk Qay QhO QaZ Qdr QaL QaG QQ Ql2.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import QaE3 QdP QaO Qa0 Qds.
Definition Yf8c:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")).
Theorem Yf8d {F}(s t:state 64 F)src dst rv:Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 1) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->exists x y:state 64 F,memory x=memory s/\code x=code s/\memaddrs x=memaddrs s/\Ya x(strlit "dst")dst/\
evaluate(YBR,x)=(None,y) /\memory t=memory y.
Proof.
intros Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap&z&Read&Body& ->).
pose proof(Ytb s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Yf8c YBR)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval entry Yf8c=Some(ValWord(n2w 1)))by(unfold Yf8c;cbn[eval];rewrite J,C;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord bool_decide]in Run.
destruct(clock entry=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YBR,dec_clock entry))as[[r|]y]eqn:Row.
- pose proof(YfT YBR eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
- pose proof(YhO(strlit "i")YBR 1 eq_refl(dec_clock entry)(n2w 0)J)as Next;rewrite Row in Next.
assert(Cy:Ya y(strlit "cap")(n2w 1))by(unfold Ya;rewrite(Ybi(strlit "cap")YBR eq_refl _ _ _ Row Logic.I);exact C).
assert(Gy:eval y Yf8c=Some(ValWord(n2w 0)))by(unfold Yf8c;cbn[eval];rewrite Next,Cy;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Gy in Run;cbn iota in Run.
apply Ypj in Run;subst last.
exists(dec_clock entry),y;repeat split;try reflexivity;try exact Row.
unfold entry,Ya;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst.
Qed.
End Qb9n.
Module Qb9o.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaY Qak QY QpU Qlk Qay QhO QaZ Qdr QaL QaG QQ Ql2.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import QaE3 QdP QaO Qa0 Qds Qb9n QaC Qiw QdR QPf QGr.
Import Parameters.
Definition Yf8e {F}(s t:state 64 F)dst:Prop:=memory t=memory s \/exists(en fin:state 64 F)key value rv,mapped en/\memory en=memory s/\Ya en(strlit "t")dst/\Ya en(strlit "key")key/\
Ya en(strlit "value")value/\evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\memory t=memory fin.
Lemma Yf8f {F}(s t x y:state 64 F)dst:memory s=memory x ->memory t=memory y ->Yf8e x y dst ->Yf8e s t dst.
Proof. intros A B;unfold Yf8e;now rewrite A,B. Qed.
Lemma Yf8g {F}(s t:state 64 F)dst:mapped s ->Ya s(strlit "dst")dst ->evaluate(YHk,s)=(None,t) ->Yf8e s t dst.
Proof.
intros M Dst Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yi guestFn_htab_set).
destruct(Y0y _ _ _ Look)as(tab&key&val& -> &T&K&V).
cbn[YbkQ extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "dst"))=Some(ValWord dst))in Dst;rewrite Dst in Args.
destruct(eval s(RField 1(Var Local(strlit "s"))));[|discriminate Args].
destruct(eval s(RField 2(Var Local(strlit "s"))));[injection Args as<-|discriminate Args].
right;exists(set_locals ls(dec_clock s)),z,key,val,rv;split;[exact M|split;[reflexivity|split;[exact T|split;[exact K|split;[exact V|split;[exact Exec|reflexivity]]]]]].
Qed.
Theorem Yf8h {F}(x y:state 64 F)dst:mapped x ->Ya x(strlit "dst")dst ->evaluate(YBR,x)=(None,y) ->Yf8e x y dst.
Proof.
intros M D Body.
rewrite Ybka in Body;destruct(Yhf _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&item&z&u&Args&Look&Exec&Tail& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yi guestFn_htab_item).
assert(Mz:memory z=memory x).
{ extensionality a;exact(YbfM(Yi guestFn_htab_item) (set_locals ls(dec_clock x))z _ a(proj1 M)eq_refl(f_equal fst table_reader_effects)Exec). }
set(en:=set_var(strlit "s")item(set_locals(locals x)z))in Tail.
rewrite Ybkb in Tail;destruct(Ya3 _ _ _ _ Tail)as(mid&Guard&Advance).
pose proof(proj1(Yb8S YbkZ eq_refl _ _ Advance))as Same.
apply(Yf8f x _ en mid dst);[exact(eq_sym Mz)|exact Same|].
rewrite guard_shape,evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval en item_guard)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Zero;cbn[negb]in Guard.
- rewrite evaluate_eqn in Guard;injection Guard as<-;left;reflexivity.
- apply(Yf8g en mid dst);[exact(YQ _ _ _ _ Exec M)| |exact Guard].
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D.
Qed.
Theorem Yf8i {F}(s t:state 64 F)src dst rv:mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 1) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->Yf8e s t dst.
Proof.
intros M Src Dst One Run.
destruct(Yf8d s t src dst rv Src Dst One Run)as(x&y&Mx&Cx&Ax&D&Body&End).
apply(Yf8f s t x y dst(eq_sym Mx)End);apply(Yf8h x y dst);[split;[exact(eq_trans Cx(proj1 M))|exact(eq_trans Ax(proj2 M))]|exact D|exact Body].
Qed.
End Qb9o.
Module Qb9p.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QJ2 QLs QyQ QaBL Qbl Qap.
Import alignment.
Import Q3o Qb9Q.
Theorem Yf8j {F}(s t:state 64 F)parent tab key value ret:mapped s ->YH parent ->Yf6W s tab parent ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists keys nodes ord,YrW tab keys nodes ord parent 24 4/\
Yf6C t tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Proof.
intros M Fr(keys&nodes&ord&Layout&Cells)T K V Run.
exists keys,nodes,ord;split;[exact Layout|].
assert(Ftab:YH tab).
{ pose proof(Yf6X s t tab ret M T Run)as Al;destruct Fr as(_&Roof&_);destruct Layout as(Lo&A&B&C&End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y23 keys nodes ord) ->Yan s tab i w).
{ intros i w Small Div In;exact(conj(Ycg s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yf6E s t tab(n2w 1)20 24 keys nodes ord(n2w 0)4(panSem.Word value)ret M T V);try exact Run.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
destruct(Yf69 _ _ _ _ _ _ _ Layout)as(Ranges&Apart);pose proof Layout as(_&_&_&Kroom&_).
unfold YmN;repeat first[exact Ranges|exact Apart|solve[apply Slots;try reflexivity;cbn;auto 12]|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End Qb9p.
Module Qb9q.
Import QgZ.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QJ2 QLs QyQ QaBL Qbl Qap.
Import alignment.
Import Q3o Qb9Q Qb9o.
Definition Yf8k {F}(s:state 64 F)tab parent:=exists keys nodes ord,YrW tab keys nodes ord parent 24 4/\
Yf6C s tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Lemma Yf8l {F}(s t:state 64 F)tab parent:memaddrs t=memaddrs s ->memory t=memory s ->Yf8k s tab parent ->Yf8k t tab parent.
Proof.
intros Dom Mem;unfold Yf8k,Yf6C,YmN,Ydh,YkP,Yft,Yan,Yj;now rewrite Dom,Mem.
Qed.
Import Qb9p.
Theorem Yf8m {F}(s t:state 64 F)tab parent(P:footprint):mapped t ->YH parent ->Yf6W s tab parent ->Yf8e s t tab ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
(Yf6W t tab parent \/Yf8k t tab parent) /\
forall a,P a ->memory t a=memory s a.
Proof.
intros Mt Fr Fresh[Mem|(en&fin&key&value&rv&Map&Mem&T&K&V&Run&Out)]Region.
- split;[left;unfold Yf6W,Yj;now rewrite Mem|now rewrite Mem].
- assert(Fen:Yf6W en tab parent)by(unfold Yf6W,Yj;rewrite Mem;exact Fresh).
pose proof(YQ _ _ _ _ Run Map)as Mf.
split;[right;eapply(Yf8l fin t);[exact(eq_trans(proj2 Mt)(eq_sym(proj2 Mf)))|exact Out|exact(Yf8j en fin parent tab key value rv Map Fr Fen T K V Run)]|].
destruct(Yf6Y en fin parent tab key value rv P Map Fr Fen T K V Run Region)as(W&Sep&Write).
intros a A;rewrite Out,<-Mem;exact(Write a(Sep a A)).
Qed.
End Qb9q.
Module Qb9r.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaY Qak QY QpU Qlk Qay QhO QaZ Qdr QaL QaG QQ Ql2.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import QaE3 QdP QaO Qa0 Qds Qb9n Qb9o Qdf Qsw.
Inductive union_rounds {F}(dst:word 64):nat->state 64 F->state 64 F->Prop:=
|rounds_done(s t:state 64 F):memory t=memory s ->union_rounds dst O s t|rounds_more n(s u t:state 64 F):mapped u ->Yf8e s u dst ->union_rounds dst n u t ->union_rounds dst(S n)s t.
Lemma Yf8n {F} dst n(s t x y:state 64 F):union_rounds dst n s t ->memory x=memory s ->memory y=memory t ->union_rounds dst n x y.
Proof.
intros Path;revert x y;induction Path as[s t Same|n s u t Mu Step Tail IH];intros x y A B.
- constructor;rewrite B,Same,A;reflexivity.
- econstructor;[exact Mu|apply(Yf8f x u s u dst A eq_refl Step)|apply(IH u y eq_refl B)].
Qed.
Lemma Yf8o {F}(s t:state 64 F)dst i cap:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "i")i ->Ya s(strlit "cap")cap ->evaluate(While Yf8c YBR,s)=(None,t) ->union_rounds dst(N.to_nat(Yfa cap-Yfa i))s t.
Proof.
remember(Yfa cap-Yfa i)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i ->M D J C Run.
assert(G:eval st Yf8c=Some(ValWord(if Z.ltb(Zs i)(Zs cap)then n2w 1 else n2w 0))).
{ unfold Yf8c;cbn[eval];rewrite J,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(Z.ltb_spec(Zs i)(Zs cap))as[Less|Ge].
- cbn[ValWord bool_decide]in Run;destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YBR,dec_clock st))as[[r|]u]eqn:Row.
+pose proof(YfT YBR eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
+assert(Lt:Yfa i<Yfa cap)by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia).
pose proof(YRD i 1(Yfa cap)Lt ltac:(rewrite N.add_0_r;unfold Yfa;apply N.mod_lt;discriminate))as Step.
assert(Count:N.to_nat(Yfa cap-Yfa i)=S(N.to_nat(Yfa cap-Yfa(i+n2w 1)%w)))by lia.
rewrite Count;econstructor;[exact(YQ _ _ _ _ Row M)|exact(Yf8h(dec_clock st)u dst M D Row)|].
apply(IH(Yfa cap-Yfa(i+n2w 1)%w)ltac:(lia)u(i+n2w 1)%w eq_refl(YQ _ _ _ _ Row M));try exact Run.
*unfold Ya;rewrite(Ybi(strlit "dst")YBR eq_refl _ _ _ Row Logic.I);exact D.
*pose proof(YhO(strlit "i")YBR 1 eq_refl(dec_clock st)i J)as Next;now rewrite Row in Next.
*unfold Ya;rewrite(Ybi(strlit "cap")YBR eq_refl _ _ _ Row Logic.I);exact C.
- injection Run as<-;replace(N.to_nat(Yfa cap-Yfa i))with O by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia);constructor;reflexivity.
Qed.
Theorem Yf8p {F}(s t:state 64 F)src dst cap rv:mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word cap ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->union_rounds dst(N.to_nat(YGr cap))s t.
Proof.
intros M Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&Read&Body& ->).
pose proof(Ytb s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Yf8c YBR)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")cap)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ydv _ _ _ _ _ ltac:(intros a b v RunW;exact(YfT(While Yf8c YBR)eq_refl a b _ RunW))Run)as(mid&Loop&End).
apply Ypj in End;subst last.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst).
eapply(Yf8n dst _ entry mid);[exact(Yf8o entry mid dst(n2w 0)cap M D J C Loop)|reflexivity|reflexivity].
Qed.
End Qb9r.
Module Qb9s.
Import QgZ.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6 Qx0 QaCj Qly Qy5 Qef QbB Q6e QRY QcH Q6M Q5Q QaBh Qaq QaP Qaw.
Import Parameters.
Import QJ2 QLs QyQ QaBL Qbl Qap.
Import alignment.
Import Q3o Qb9Q Qb9o Qb9X Qb9q Qb9R Qb9r.
Lemma Yf8q {F}(s t:state 64 F)tab parent(P:footprint):mapped s ->YH parent ->Yf8k s tab parent ->Yf8e s t tab ->
(forall a,P a ->Yf6K parent a) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr State[Mem|(en&fin&key&value&rv&Map&Mem&T&K&V&Run&Out)]Region a A;[now rewrite Mem|].
destruct(Yf8l s en tab parent(eq_trans(proj2 Map)(eq_sym(proj2 M)))Mem State)as(keys&nodes&ord&Layout&Cells).
rewrite Out,<-Mem;exact(Yf6c en fin tab keys nodes ord parent key(panSem.Word value)rv Layout Fr Cells Map T K V Run a(Region a A)).
Qed.
Theorem Yf8r {F}(s t:state 64 F)src dst parent rv(P:footprint):mapped s ->YH parent ->Yf6W s dst parent ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 2) ->
(forall a,P a ->Yf6K parent a) ->evaluate(Yi guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Fresh Src Dst Count Region Run.
pose proof(Yf8p s t src dst(n2w 2)rv M Src Dst Count Run)as Path.
change(union_rounds dst 2%nat s t)in Path.
inversion Path as[|n st u last Mu I1 Tail];subst.
inversion Tail as[|n st z last Mz I2 End];subst.
inversion End as[st last Mem|];subst.
destruct(Yf8m s u dst parent P Mu Fr Fresh I1 Region)as([Empty|Singleton] &Keep).
- intros a A;rewrite Mem,(proj2(Yf8m u z dst parent P Mz Fr Empty I2 Region)a A);exact(Keep a A).
- intros a A;rewrite Mem,(Yf8q u z dst parent P Mu Fr Singleton I2 Region a A);exact(Keep a A).
Qed.
Definition Yf8s {F}(s:state 64 F)dst src parent:=
(Yj s src 24=panSem.Word(n2w 1) /\
(Yf6W s dst parent \/Yf8k s dst parent)) \/
(Yj s src 24=panSem.Word(n2w 2) /\Yf6W s dst parent).
Theorem Yf8t {F}(s t:state 64 F)src dst parent rv(P:footprint):mapped s ->YH parent ->Yf8s s dst src parent ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->
(forall a,P a ->Yf6K parent a) ->evaluate(Yi guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr[(One& [Fresh|Singleton])|(Two&Fresh)]Src Dst Band Run.
- exact(proj2(Yf8m s t dst parent P(YQ _ _ _ _ Run M)Fr Fresh(Yf8i s t src dst rv M Src Dst One Run)Band)).
- exact(Yf8q s t dst parent P M Fr Singleton(Yf8i s t src dst rv M Src Dst One Run)Band).
- exact(Yf8r s t src dst parent rv P M Fr Fresh Src Dst Two Band Run).
Qed.
End Qb9s.
Module QPR.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qad QLO Qb9l Qf7 QOg QsU.
Import Qzg Qb9m Qlk Qbu Qds Qbn QDU Qah QaU QwG Qkx QqJ QaMW Qag Qcc ProtectedGlobal Qaa.
Import Qak Qat QYV Q9m QpU QkH QaMc Q2V Q6E QaB Qay Qmf.
Import Parameters.
Import Qb9s QJ2 QAT QzS.
Local Definition union_site:=match YvD with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Definition YuS {F}(start:state 64 F)(P:footprint):=forall en dst src,reached Ydb start(Yi guestFn_htab_union_into)en ->Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->Yj en src 24=panSem.Word(n2w 0) \/YcMm en dst P \/
(exists ceiling,YH ceiling/\Yf8s en dst src ceiling/\
forall a,P a ->w2n a+8<=scratchStart \/w2n ceiling<=w2n a) \/
(exists okeys onodes oord ocap size stride,YmV en dst okeys onodes oord ocap size stride/\
forall a,P a ->w2n Yz<=w2n a/\YFl a dst okeys onodes oord stride ocap).
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Theorem Yf8u {F}(start s t:state 64 F)parent hp rv(P:footprint):mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
(forall a,P a ->a<>(parent+n2w 96)%w) ->YuS start P ->reached Ydb start YUJ s ->YiY s parent P ->evaluate(YUJ,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(YbNY _ _ _ _ _ _ _ _ _ At Run)as(v1&u1&_&A1&B1&Mt).
destruct(YbNY _ _ _ _ _ _ _ _ _ A1 B1)as(v2&u2&_&A2&B2&M1).
destruct(YbNY _ _ _ _ _ _ _ _ _ A2 B2)as(v3&u3&_&A3&B3&M2).
destruct(YbNY _ _ _ _ _ _ _ _ _ A3 B3)as(v4&u4&_&A4&B4&M3).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yp2 YvD,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydb start(Seq Yp2 YvD)entry)in A4.
destruct(Ydv Yp2 YvD _ _ _ ltac:(intros a b v E;exact(YfT Yp2 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(Yf8Y start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_&Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcO _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL8 _ _ _ _ _ _(YdC mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaD union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Ypj in End;subst u4.
destruct(YaL YI union_site b)as(j&W).
destruct(YCf _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yh(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yi guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YP _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydb start(Yi guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling&Record&Small&Region)|(okeys&onodes&oord&ocap&size&stride&Ready&Inside)]]].
- rewrite(YcMV en fin src val S Empty Body);auto.
- exact(YcMn en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yf8t en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High&Ap).
destruct(Yf7p en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_&_&Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
End QPR.
Module Qb9t.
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
Import QY.
Import QcY Qa8 Qf9 QaG Qa9X Qa9Z QJ Qaa Qap QZ Qdr QaP QaMg QLT Qb5A Qb5B.
Import Qmf Qab Qy7 Qbl QaMd QaMW ProtectedGlobal Qag Qcc QaF QAv Qrq QmG QbD.
Import Qae Qad QPR QYV Q9m Qzg.
Theorem Yf8v {F}(s en z:state 64 F)parent child hp rv(P:footprint):mapped s ->reached Ydb s(Yi guestFn_incorporate_child_on_success)en ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->Yo s hp ->w2n hp<=w2n Yz ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YAZ parent a/\a<>(parent+n2w 96)%w) ->YiY en parent P ->YuS s P ->evaluate(Yi guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbNU en z parent child rv(proj1 Me)Evc Ch Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycg en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf8b en u parent P Fr Prefix Own)as Owned.
pose proof(Yf8u s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(Yn _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
Theorem Yf8w {F}(s t:state 64 F)parent child hp(P:footprint):mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yo s hp ->w2n hp<=w2n Yz ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YAZ parent a/\a<>(parent+n2w 96)%w) ->YiY s parent P ->YuS s P ->evaluate(Ydb,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbNa Ydb s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaL YI Ydb s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=Yax0 s child)in*;change(evaluate(Yi guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(Yf8v s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
End Qb9t.
Module Qb9u.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qb9t Q9m Qzg QPR.
Definition Yf8x {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=forall hp old fresh warm,YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yf8Z bs tx msg((old++fresh)++warm)parent in YiY s parent P/\YuS s P.
Theorem Yf8y {F} (s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Ya5 s parent previous ->YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(YiY s parent(Yf8Z bs tx msg((old++fresh)++warm)parent) /\YuS s(Yf8Z bs tx msg((old++fresh)++warm)parent)) ->evaluate(Ydb,s)=(None,t) ->exists stop,w2n hp<=w2n stop/\YWC t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm/\
Ya5 t parent previous/\(forall i,List.In i YAi ->Yj t parent i=Yj s parent i) /\
(Yad s parent ->Yad t parent).
Proof.
intros M Fr Gap Ch Stack L(Own&Union)E;pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_).
destruct(Yf8Q s t hp M Ptr Al Limit E)as(stop&P&A&Span).
pose proof(Yf8S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,Yf8Z bs tx msg((old++fresh)++warm)parent a ->YAZ parent a/\a<>(parent+n2w 96)%w).
{ intros a[Read| ->];[exact(Apart a Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(Yf8w s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(Yf8a s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall a,Yf8R bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;now left).
assert(Fields:forall i,List.In i YAi ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf8M s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exists stop;split;[exact(proj1 Span)|split].
- apply(YdgO s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|intros a I;apply Keep;now left].
- split;[|split;[exact Fields|]].
+destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
split;[unfold YF;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
+unfold Yad;intros(fp&Fkey&Lo&Size&High);exists fp;rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));split;[exact Fkey|].
change(scratchStart<=w2n(theWord(Yj t parent 24)) /\w2n(theWord(Yj t parent 32))<=w2n(theWord(Yj t parent 40)) /\w2n(theWord(Yj t parent 24))+w2n(theWord(Yj t parent 40))<=w2n fp).
rewrite(Fields 24 ltac:(cbn;auto)),(Fields 32 ltac:(cbn;auto)),(Fields 40 ltac:(cbn;auto 8));auto.
Qed.
End Qb9u.
Module Qb9v.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qb9t Q9m Qzg QPR Qb9u QLO QB4 Qcp QeQ.
Definition Yf8z(ev:word 64):footprint:=fun a=>exists i,List.In i[88;168;176] /\a=(ev+n2w i)%w.
Lemma Yf90 ev a:YH ev ->Yf8z ev a ->w2n ev<=w2n a.
Proof.
intros(_&Fit&_)(i&I& ->);change(w2n ev+280<=2965299200)in Fit.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma Yf91 {F}(s:state 64 F)ev P:YH ev ->YiY s ev P ->YiY s ev(Yf8z ev).
Proof.
intros Fr(l&data&count&cap&L&V&Low&High&Pos&Fit&Room&_).
exists l,data,count,cap;split;[exact L|split;[exact V|split;[exact Low|split;[exact High|split;[exact Pos|split;[exact Fit|split;[exact Room|]]]]]]].
intros a Cell Hit;pose proof(Yf90 ev a Fr Cell)as Bound.
destruct Hit as[(i&I&Eq)|Range];[rewrite Eq in Bound|lia].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yf92 {F}(s t:state 64 F)ev child hp P:mapped s ->YH ev ->w2n child+280<=w2n ev ->YF s ev ->Ya s(strlit "child")child ->Yo s hp ->w2n hp<=w2n Yz ->YiY s ev P ->YuS s(Yf8z ev) ->evaluate(Ydb,s)=(None,t) ->forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Gap Ev Ch Ptr Limit Own Sites Run.
assert(Band:forall a,Yf8z ev a ->w2n a+8<=w2n hp \/w2n ev<=w2n a).
{ intros a H;right;exact(Yf90 ev a Fr H). }
assert(Away:forall a,Yf8z ev a ->YAZ ev a/\a<>(ev+n2w 96)%w).
{ intros a(i&I& ->);split;[intros j J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
intros i I;apply(Yf8w s t ev child hp _ M Fr Gap Ev Ch Ptr Limit Band
ltac:(exists 88;cbn;auto)Away(Yf91 s ev P Fr Own)Sites Run).
exists i;split;[cbn;intuition congruence|reflexivity].
Qed.
Lemma Yf93 {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yee s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first parent a b ->Yf8x s parent bs pl rows n bo arr tx log builder msg fence first ->YuS s(Yf8z parent) ->evaluate(Ydb,s)=(None,t) ->Ydc t bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros M Fr Gap Ch(Stack&Ix) (_& (floor&R) &Links)Sites Extra E.
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
destruct(Yf8y s t child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Fr Gap Ch Stack L(Sites _ _ _ _ L)E)as(stop&_& (_&It) &_).
split;[exact(proj1(proj1 It))|].
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_).
pose proof(Yf92 s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit Own Extra E)as Slots.
pose proof(Yf8S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,Yf8Z bs tx msg((old++fresh)++warm)parent a ->YAZ parent a/\a<>(parent+n2w 96)%w).
{ intros x[Read| ->];[exact(Apart x Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(Yf8w s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(Yf8a s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall x,Yh8 bs tx msg((old++fresh)++warm)x ->memory t x=memory s x)by(intros x Read;apply All;left;now left).
destruct Layout as(_&_&_&_&_&_&Top&First&_&_&_&_&Warm&Group&_).
destruct(YUi s hp floor parent msg old fresh warm a b _ Warm Group R Links)as(-> &_).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(P:forall r,List.In r[a;b] ->YaP s floor r ->YaP t floor r).
{ intros r Member Row;apply(Yeq s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->Yaa(memory t)parent i=Yaa(memory s)parent i)by(intros i J;unfold Yaa;f_equal;exact(Slots i J)).
assert(H:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i J;unfold Yaa;f_equal;apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa&Pb&Wa&Wb&Ra&Rb&Sep).
split;[exists floor;unfold YeV;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto)Ra)(conj(P b ltac:(cbn;auto)Rb)Sep))))))|].
unfold Ybg in*;rewrite !C,!H by auto;exact Links.
Qed.
End Qb9v.
Module Q0k.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QY Qf7.
Open Scope N_scope.
Definition Y0u {F}(s:state 64 F)parent lower:=exists l data count cap,Yj s parent 88=panSem.Word l/\Yfg s l data count cap/\
0<cap/\count<=cap/\lower<=w2n data/\w2n data+8*cap<=w2n l/\w2n l+24<=w2n parent.
Lemma Yf94 {F}(s:state 64 F)parent lower smaller:smaller<=lower ->Y0u s parent lower ->Y0u s parent smaller.
Proof.
intros Le(l&data&n&cap&Slot&Vec&Pos&Fit&Low&Span&End).
exists l,data,n,cap;exact(conj Slot(conj Vec(conj Pos(conj Fit(conj(N.le_trans _ _ _ Le Low)(conj Span End)))))).
Qed.
Lemma Yf95 {F}(s t:state 64 F)parent lower:memory t=memory s ->Y0u s parent lower ->Y0u t parent lower.
Proof.
intros Same(l&data&n&cap&Field&Vec&Rest);exists l,data,n,cap.
unfold Yfg,Yj in Field,Vec|-*;rewrite Same;exact(conj Field(conj Vec Rest)).
Qed.
Definition Yf96 {F}(s:state 64 F)parent:=exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\
Y0u s parent(w2n rec+104).
End Q0k.
Module Qb9w.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx QoT QUG Qb9h QdE Qhy Qb5 Q7f QdV Qcx Qbl QcY Qby QJv Qah Qpi Qai.
Import QIe QaP Qad7 QDl QoR QiT QCT QhF Qcp Q9L QaMg Qmf QLT Qb9i Qb9v Qb9u QPR QRV Q9m Qzg Q0k Q8W Qd6 Qb9s QyQ QaMc QAT QzS QkH.
Definition Yf97 {F}(en:state 64 F)dst(P:footprint):=forall u key val,reached(Yi guestFn_htab_union_into)en(Yi guestFn_htab_set)u ->Ya u(strlit "t")dst ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->forall z rv,evaluate(Yi guestFn_htab_set,u)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory u a.
Lemma Yf98 {F}(en:state 64 F)dst(P Q:footprint):
(forall a,P a ->Q a) ->Yf97 en dst Q ->YcMm en dst P.
Proof.
intros Incl Keep u key val Visit T K V;right;intros z rv Run.
exists(fun a=>memory z a<>memory u a);split.
- intros a A Diff;exact(Diff(Keep u key val Visit T K V z rv Run a(Incl a A))).
- intros a H;destruct(classic(memory z a=memory u a));tauto.
Qed.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=forall en dst src,reached Ydb s(Yi guestFn_htab_union_into)en ->Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->Yj en src 24=panSem.Word(n2w 0) \/Yf8s en dst src parent \/
(Yf97 en dst(fun a=>Yh8 bs tx msg items a \/w2n parent<=w2n a)) \/
(YcMm en dst(Yf8Z bs tx msg items parent) /\
exists keys nodes ord cap size stride,YmV en dst keys nodes ord cap size stride/\
YrW dst keys nodes ord parent stride cap).
End Qb9w.
Module QXR.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w.
Definition YNI {F}(s:state 64 F)tab stride a:=forall keys nodes ord cap,Yj s tab 32=panSem.Word keys ->Yj s tab 40=panSem.Word nodes ->Yj s tab 48=panSem.Word ord ->Yj s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->Yth a keys((cap+1)*stride) /\Yth a nodes((cap+1)*32) /\Yth a ord((cap+1)*8).
Theorem Yf99 {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n a+8<=scratchStart ->YNI s tab stride a ->memory t a=memory s a \/Yj s tab 64=Yj s tab 80.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run Low Clear.
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Y6E tab keys nodes ord stride cap)by(unfold Y6E;lia).
assert(Ap:YFl a tab keys nodes ord stride cap).
{ split;[left;change(scratchStart<=w2n tab)in Hi;lia|].
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- left;assert(Empty:Yd7 s tab)by exact(proj2 Rs).
pose proof(Yf68 s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold Yth in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf6H a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf6I a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf6F _ tab i ltac:(lia)R1 St);reflexivity.
- destruct(Yf6m s t tab keys nodes ord pos next root b a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width O Rr
ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run)as[Keep|Full].
+now left.
+right;assert(N:w2n next=cap)by lia.
rewrite(proj2(Head 64 next ltac:(auto))),(proj2(Head 80(n2w cap)ltac:(auto))).
now rewrite<-N,n2w_w2n.
Qed.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation set_body:= (Yi guestFn_htab_set).
Lemma Yf9A {F}(en u:state 64 F)tab keys nodes ord cap size stride:mapped en ->Ya en(strlit "dst")tab ->YmV en tab keys nodes ord cap size stride ->reached union_body en set_body u ->YmV u tab keys nodes ord cap size stride.
Proof.
intros M Dst Ready Hit.
destruct(YbkV en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YmV(Yl u)tab keys nodes ord cap size stride);rewrite Eq.
refine(YbkO en(fun st=>YmV st tab keys nodes ord cap size stride)
(proj1 M)_ YHk c Ready Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YbkV en entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
exact(proj1(Yf7m entry finish tab keys nodes ord key cap size stride(Word val)rv R(path_mapped _ _ _ _ M At)T K V Set_)).
Qed.
Import QaP.
Definition Yf9B {F}(en:state 64 F)tab stride(P:footprint):=forall u key val,reached union_body en set_body u ->Ya u(strlit "t")tab ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->forall a,P a ->YNI u tab stride a/\
(Yj u tab 64=Yj u tab 80 ->forall z rv,evaluate(set_body,u)=(Some(panSem.Return rv),z) ->memory z a=memory u a).
Theorem Yf9C {F}(en:state 64 F)tab keys nodes ord cap size stride parent(P:footprint):mapped en ->Ya en(strlit "dst")tab ->YmV en tab keys nodes ord cap size stride ->YrW tab keys nodes ord parent stride cap ->
(forall a,P a ->w2n a+8<=scratchStart) ->Yf9B en tab stride P ->Yf97 en tab(fun a=>P a \/w2n parent<=w2n a).
Proof.
intros M Dst Ready Order Low Sites u key val At T K V z rv Run a[A|Above];pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof(Yf9A en u tab keys nodes ord cap size stride M Dst Ready At)as R.
- destruct(Sites u key val At T K V a A)as(Clear&Crossing).
destruct(Yf99 u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run(Low a A)Clear)as[Keep|Full].
+exact Keep.
+exact(Crossing Full z rv Run).
- destruct Order as(Lo&ON&NK&KT&TP).
apply(Yf7n u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run).
+change(scratchStart<=w2n a);lia.
+unfold YFl,Yth;lia.
Qed.
End QXR.
Module Qb9x.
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
Import Qae Qg1 Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa0 Qap QdI Qi6 Qbb Qb9Z Qb9S Qb9R Qvk QxB QayO Qb9T QRY QOB QwP QgZ Qac QaCG QaC3 QMB QJk QRf Qou QuW Qef Qb9X Qb9Y QOa QaCO Qy5 Qnl QaN0 QaH Qmk QaDr QdO Qbc Qa5 QZ.
Import QaDs QlC QzS QgA Qbb QaG QaZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q6N Q2j.
Definition Yf9D {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->Yf6n s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n heap ->(forall off,YGj off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma Yf9E {F} key off width q cap stride d:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->YGj off ->(forall s:state 64 F,Yxe s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@Yf9D F cap stride q ->@Yf9D F cap stride(YaaN key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(Yf7T key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)as(next&u&v&w&fin&Ew&_&Space&Mu&_&_&_&_&_&Keep&_&Copy&_&_&End&Result&_).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a ltac:(lia)Apart),(Keep a(Apart off Ho)),(Copy a(or_introl High)),Mu;reflexivity.
Qed.
Lemma Yf9F {F} cap stride:@Yf9D F cap stride YaaO.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(Yf6r s t tab heap cap stride ret Entry E a);apply Apart;unfold YGj;lia.
Qed.
Theorem Yf9G {F}(s t:state 64 F)tab heap cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n heap ->(forall off,YGj off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@Yf9D F cap stride YPK).
{ unfold YPK;apply(Yf9E _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YGj;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yf9E _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YGj;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yf9E _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YGj;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yf9F. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydj _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydj pre tab 8 _ Tp Ds S)in R;injection R as<-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yf6n,Yxe,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
Lemma Yf9H {F}(s t:state 64 F)tab heap cap stride next:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->Ydh s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->Ya t(strlit "t")tab/\Ydh t tab(n2w 0)next(2*cap)stride/\
(exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yz) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,YGj off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf6y en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap&Keep).
destruct(Yf6x en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns&Ns&Lo&Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yf9G en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w/\Yj mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+exact(conj Dc Cap).
+rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
Theorem Yf9I {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yh ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydh t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\
(exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yz) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,(YGj off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yuy,two)=(None,u))in Guard.
destruct(Yf9H two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)as(Tu&Hu& (ns& (Du&Su) &Lo&Up) &Frame).
destruct(Yabz u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbjX u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply Yds in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
End Qb9x.
Module Qb9y.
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
Import Qae Qg1 Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa0 Qap QdI Qi6 Qbb Qb9Z Qb9S Qb9R Qvk QxB QayO Qb9T QRY QOB QwP QgZ Qac QaCG QaC3 QMB QJk QRf Qou QuW Qef Qb9X Qb9Y QOa QaCO Qy5 Qnl QaN0 QaH Qmk QaDr QdO Qbc Qa5 QZ.
Import QaDs QlC QzS QgA Qbb QaG QaZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q6N Qb9x.
Theorem Yf9J {F}(s t:state 64 F)tab heap cap stride next bit ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydh s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->w2n next<=2*cap ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yz) /\
(forall cell,w2n cell+8<=w2n heap ->Yth cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf9I entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)as(-> &_& (ns&Ns&Lo&Up) &Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yan pre tab 40 ns)by exact Ns.
destruct(YbbU pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id&_&Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
assert(Out:forall cell,w2n Yz<=w2n cell ->~YVh ns next cell).
{ intros cell High;apply(Yf6H cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yz<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact(conj Lo Up)].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YTM by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell Low Apart;change(memory fin cell=memory s cell).
rewrite Writes,YTM by(apply(Yf6H cell ns next(2*cap)Bound Rn);left;lia).
change(memory z cell=memory s cell);apply Keep;[exact Low|].
intros off O;apply Yf6F;[unfold YGj in O;lia|exact Rt|exact Apart].
Qed.
Theorem Yf9K {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydh s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->YjA cap stride ->YjK cap stride ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->Yth a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run Low Apart.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf9J entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)as(-> & (ns&Ns&Lo&Up) &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by exact(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
assert(Room:Y6E tab ns ns ns 32(2*cap))by(unfold Y6E;repeat split;lia).
assert(Ap:YFl a tab ns ns ns 32(2*cap))by(unfold YFl,Yth;repeat split;[exact Apart|left;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf6h pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- exact(Keep a Low Apart).
Qed.
Theorem Yf9L {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run Low.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeWW entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &Gz&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
destruct Room as(Rt&Rk&Rn&Ro);destruct Ap as(St&Sk&Sn&So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf9K pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact Low;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;try(rewrite Ni;lia);try lia;try apply YaS;try(apply Yat;[discriminate|assumption]).
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+exact Next.
+exact(proj1 Ns).
+unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(Yf6J entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.
Lemma Yf9M {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->Yp1 s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(Yw4 40)=Some(ValWord nodes) ->eval s(Yw4 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run Low.
destruct(Yf6g s t YjH nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:YmN u tab keys nodes ord pos size stride cap)by(change(YmN(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydh u tab(n2w 0)next cap stride)by(change(Ydh(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yo u heap)by(unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yf9L u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail Low).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yf9N {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->w2n a+8<=w2n heap ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yan s tab 40 nodes ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yok=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large Low O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yf6l s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)as[Kept|(No&f&g&d&fin&Dsm&New&Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':YmN pre tab keys nodes ord pos size stride cap)by(change(YmN(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydh pre tab(n2w 0)next cap stride)by(change(Ydh(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Yp1 pre nodes(n2w size*n2w 8)%w live tag)by(change(Yp1(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yo pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf9M pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(Ydj _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(Ydj _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New Low).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf9O {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:Y6E tab keys nodes ord stride cap ->YFl a tab keys nodes ord stride cap ->YmN s tab keys nodes ord pos size stride cap ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yo s heap ->w2n heap<=w2n Yz ->w2n Yz<=w2n tab ->YjA cap stride ->YjK cap stride ->w2n a+8<=w2n heap ->Yp1 s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large Low O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf6e entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Yms eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yrd,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yo st0 heap)by(unfold Yo;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 Yok=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(Yf9N st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(YmN(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large Low ltac:(change(Yp1(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B
ltac:(change(Yan(Yl st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yan(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qb9y.
Module Qb9z.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9y.
Theorem Yf9P {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaJ(w2n a+8)(globals s) ->YNI s tab stride a ->memory t a=memory s a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run(hp&Hpg&Low&Up)Clear.
destruct(Yf7k cap stride Cb Sb)as(Fit&Large).
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Y6E tab keys nodes ord stride cap)by(unfold Y6E;lia).
assert(Ap:YFl a tab keys nodes ord stride cap).
{ split;[left;lia|].
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- assert(Empty:Yd7 s tab)by exact(proj2 Rs).
pose proof(Yf68 s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold Yth in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf6H a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf6I a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf6F _ tab i ltac:(lia)R1 St);reflexivity.
- apply(Yf9O s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large Low O Rr
ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation set_body:= (Yi guestFn_htab_set).
Lemma Yf9Q {F}(en u:state 64 F)tab low:mapped en ->Ya en(strlit "dst")tab ->YaJ low(globals en) ->reached union_body en set_body u ->YaJ low(globals u).
Proof.
intros M Dst Floor Hit.
destruct(YbkV en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YaJ low(globals(Yl u)));rewrite Eq.
refine(YbkO en(fun st=>YaJ low(globals st))
(proj1 M)_ YHk c Floor Site eq_refl).
intros entry finish rv At Set_ R.
exact(Y2v entry finish set_body _ low ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M At)R Set_(or_intror(ex_intro _ rv eq_refl))).
Qed.
Import QaP.
Lemma Yf9R {F}(en:state 64 F)tab keys nodes ord cap size stride(P:footprint):mapped en ->Ya en(strlit "dst")tab ->YmV en tab keys nodes ord cap size stride ->
(forall a,P a ->YaJ(w2n a+8)(globals en)) ->
(forall u,reached union_body en set_body u ->forall a,P a ->YNI u tab stride a) ->Yf9B en tab stride P.
Proof.
intros M Dst Ready Floor Arrays u key val Hit T K V a A.
pose proof(Arrays u Hit a A)as Clear;split;[exact Clear|intros _ z rv Run].
exact(Yf9P u z tab keys nodes ord key a cap size stride(Word val)rv(Yf9A en u tab keys nodes ord cap size stride M Dst Ready Hit)
(path_mapped _ _ _ _ M Hit)T K V Run(Yf9Q en u tab _ M Dst(Floor a A)Hit)Clear).
Qed.
End Qb9z.
Module Q7A.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z.
Lemma Yf9S {F}(s:state 64 F)tab keys nodes ord pos next root size stride cap live tag a:Yf7H s tab keys nodes ord pos next root size stride cap live tag ->cap<dimword 64 ->Yth a keys((cap+1)*stride) /\Yth a nodes((cap+1)*32) /\Yth a ord((cap+1)*8) ->YNI s tab stride a.
Proof.
intros(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_)Small Apart k n o c K N O C Limit.
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O.
rewrite(proj2(Head 80(n2w cap)ltac:(auto)))in C.
injection K as<-;injection N as<-;injection O as<-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
now subst c.
Qed.
Theorem Yf9T {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaJ(w2n a+8)(globals s) ->YNI s tab stride a ->YNI t tab stride a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run(base&Base&Low&_)Clear.
destruct(Yf7k cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Apart:Yth a keys((cap+1)*stride) /\Yth a nodes((cap+1)*32) /\Yth a ord((cap+1)*8)).
{ destruct Post as(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf7P s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
exact(Yf9S t tab keys nodes ord pos' next' root' size stride cap _ _ a Post' Small Apart).
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf7f s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+exact(Yf9S t tab keys nodes ord pos next root size stride cap _ _ a Same Small Apart).
+destruct Arr as(_&_&_&B1&B2&_).
rewrite Hpg in Base;injection Base as<-.
apply(Yf9S t tab hp ns os _ _ root' size stride(2*cap)_ _ a Post' Small2).
unfold Yth;repeat split;left;lia.
Qed.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation set_body:= (Yi guestFn_htab_set).
Theorem Yf9U {F}(en u:state 64 F)tab keys nodes ord cap size stride a:mapped en ->Ya en(strlit "dst")tab ->YmV en tab keys nodes ord cap size stride ->YaJ(w2n a+8)(globals en) ->YNI en tab stride a ->reached union_body en set_body u ->YNI u tab stride a.
Proof.
intros M Dst Ready Floor Init Hit.
destruct(YbkV en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YNI(Yl u)tab stride a);rewrite Eq.
refine(YbkO en(fun st=>YNI st tab stride a)
(proj1 M)_ YHk c Init Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YbkV en entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
exact(Yf9T entry finish tab keys nodes ord key a cap size stride(Word val)rv(Yf9A en entry tab keys nodes ord cap size stride M Dst Ready At)
(path_mapped _ _ _ _ M At)T K V Set_(Yf9Q en entry tab _ M Dst Floor At)R).
Qed.
Lemma Yf9V {F}(en:state 64 F)tab keys nodes ord cap size stride parent a:YmV en tab keys nodes ord cap size stride ->YrW tab keys nodes ord parent stride cap ->w2n a+8<=scratchStart ->
(forall ns,Yj en tab 40=panSem.Word ns ->w2n ns<scratchStart ->YNI en tab stride a) ->YNI en tab stride a.
Proof.
intros(k&n&o&pos&next&root&tag&c&Post&_&_&_&_&_&_&Cb&_&_&_&_&_&_&Place)
(Lo&ON&NK&KT&TP)Low Heap.
destruct Place as[(-> & -> & -> & -> &_)|(_&_&NO& (hp&_&End&Hi))].
- apply(Yf9S en tab keys nodes ord pos next root size stride cap _ _ a Post
ltac:(change(dimword 64)with 18446744073709551616;lia)).
unfold Yth;repeat split;left;lia.
- destruct Post as(_&_& (_&_&_&_&_&_&_&_&_&Ns&_) &_).
apply(Heap n(proj2 Ns));change(w2n hp<=scratchStart)in Hi;lia.
Qed.
End Q7A.
Module Q3f.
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
Import QT QN QU QaY Qaw QnO Qgy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Qb9U QY Qak.
Import Parameters.
Import QyQ QaG QaL Qa5 Qg1.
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
Import QN QU QaY Qiy Qaw Qgy QaG.
Import alignment.
Import QnO QLs QJ2 Qiy.
Lemma Yf9W {F} name expr tail(s t:state 64 F)fp sp ret:code s=Yh ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->Yav4 expr=true ->evaluate(DecCall name One(strlit "scratch_alloc") [expr]tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s|+ (name,ValWord ptr) /\ memory u=memory s/\ code u=Yh/\
globals u=globals s|+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr/\ w2n ptr+w2n bytes<=w2n sp/\ aligned 3 ptr=true/\
memory t=memory last/\ globals t=globals last/\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Alloc&Run& ->).
cbn[extra.OPT_MMAP]in A;destruct(eval s expr)as[v|]eqn:V in A;try discriminate A;injection A as<-.
destruct(Yav5 _ _ _ Arg V)as[bytes ->];unfold lookup_code in L;rewrite C,YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyZ bytes _ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S0&F0&Low&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)scratch_key=Some(ValWord p))in S0;rewrite Sp in S0;injection S0 as<-.
change(FLOOKUP(globals s)YAv=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(Yqi bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact(eq_trans Cz C)|apply Room,Order|].
unfold Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
Qed.
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->forall i,i<88 ->off<88 ->Yj u tab i=if N.eq_dec i off then panSem.Word val else Yj s tab i.
Proof.
intros T V E i Small Off;destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ T)V E)as(_&New&Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply Yds in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in*;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_|-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_|-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(YcO _ _ _ _ _ _ run)as(next&put&tail);lazymatch type of put with evaluate(Store _ ?rhs,?st)=_=>pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;destruct(Ybl _ _ _ _ put)as(loc&gl);pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
Theorem Yf9X {F}(s t:state 64 F)tab fp parent ret:code s=Yh ->scratchStart<=w2n fp ->w2n fp<=w2n tab ->w2n tab+88<=w2n parent ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord tab) ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "stride")(n2w 24) ->Ya s(strlit "cap")(n2w 4) ->Ya s(strlit "ncap")(n2w 4) ->evaluate(QOV.table_fields,s)=(Some(panSem.Return ret),t) ->exists keys nodes ord,ret=ValWord tab/\YrW tab keys nodes ord parent 24 4/\aligned 3 nodes=true/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros Code Floor Order Roof Fp Sp T KL Str Cap Ncap Run;cbv[QOV.table_fields Yavz Yi guestFn_htab_new_scratch body]in Run.
record_field tab 0(n2w 20:word 64)Run Code s0 R0 C0 Field0.
record_field tab 8(n2w 24:word 64)R0 C0 s1 R1 C1 Field1.
record_field tab 16(n2w 4:word 64)R1 C1 s2 R2 C2 Field2.
record_field tab 24(n2w 0:word 64)R2 C2 s3 R3 C3 Field3.
lazymatch type of R3 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf9W key e tail s3 t fp tab ret C3 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R3)as(s4&last4&keys&bytes4&Value4&Loc4&Mem4&C4&Gl4&Low4&Span4&Al4&Back4&Gb4&R4);assert(E4:eval s3 e=Some(ValWord(n2w 120)))by resolve_local end.
rewrite E4 in Value4;injection Value4 as<-;change(w2n keys+120<=w2n tab)in Span4.
assert(Field4:forall i,Yj s4 tab i=Yj s3 tab i)by(unfold Yj;now rewrite Mem4).
record_field tab 32(keys)R4 C4 s5 R5 C5 Field5.
lazymatch type of R5 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf9W key e tail s5 last4 fp keys ret C5 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R5)as(s6&last6&nodes&bytes6&Value6&Loc6&Mem6&C6&Gl6&Low6&Span6&Al6&Back6&Gb6&R6);assert(E6:eval s5 e=Some(ValWord(n2w 160)))by resolve_local end.
rewrite E6 in Value6;injection Value6 as<-;change(w2n nodes+160<=w2n keys)in Span6.
assert(Field6:forall i,Yj s6 tab i=Yj s5 tab i)by(unfold Yj;now rewrite Mem6).
record_field tab 40(nodes)R6 C6 s7 R7 C7 Field7.
lazymatch type of R7 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf9W key e tail s7 last6 fp nodes ret C7 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R7)as(s8&last8&ord&bytes8&Value8&Loc8&Mem8&C8&Gl8&Low8&Span8&Al8&Back8&Gb8&R8);assert(E8:eval s7 e=Some(ValWord(n2w 40)))by resolve_local end.
rewrite E8 in Value8;injection Value8 as<-;change(w2n ord+40<=w2n nodes)in Span8.
assert(Field8:forall i,Yj s8 tab i=Yj s7 tab i)by(unfold Yj;now rewrite Mem8).
record_field tab 48(ord)R8 C8 s9 R9 C9 Field9.
record_field tab 56(n2w 0:word 64)R9 C9 s10 R10 C10 Field10.
record_field tab 64(n2w 1:word 64)R10 C10 s11 R11 C11 Field11.
record_field tab 72(n2w 0:word 64)R11 C11 s12 R12 C12 Field12.
record_field tab 80(n2w 4:word 64)R12 C12 s13 R13 C13 Field13.
assert(LastT:Ya s13(strlit "t")tab)by resolve_local.
rewrite evaluate_eqn in R13;cbn[evaluate_body eval]in R13;rewrite LastT in R13;destruct(_<=?_)in R13;[injection R13 as<- <-|discriminate R13].
exists keys,nodes,ord;split;[reflexivity|split;[unfold YrW;change((4+1)*8)with 40;change((4+1)*32)with 160;change((4+1)*24)with 120;lia|split;[exact Al6|]]].
split;[|split;[rewrite Gb4,Gb6,Gb8;change(FLOOKUP(globals s13)scratch_key=Some(ValWord ord));resolve_global|lia]].
intros i w In;unfold Yj;rewrite Back4,Back6,Back8;change(Yj s13 tab i=panSem.Word w).
assert(Small:i<88).
{ clear - In;unfold Y23 in In;repeat destruct In as[In|In];
[..|contradiction];injection In as<- <-;reflexivity. }
rewrite(Field13 i Small eq_refl),(Field12 i Small eq_refl),(Field11 i Small eq_refl),
(Field10 i Small eq_refl),(Field9 i Small eq_refl),(Field8 i),(Field7 i Small eq_refl),
(Field6 i),(Field5 i Small eq_refl),(Field4 i),(Field3 i Small eq_refl),
(Field2 i Small eq_refl),(Field1 i Small eq_refl),(Field0 i Small eq_refl).
clear - In;unfold Y23 in In;repeat destruct In as[In|In];
[..|contradiction];injection In as<- <-;reflexivity.
Qed.
Theorem Yf9Y {F}(s t:state 64 F)fp sp ret:code s=Yh ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yi guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord sp 24 4/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yf9W(strlit "t")(panLang.Const(n2w 88))Yavz s t fp sp ret C Fp Sp Order eq_refl Run)as(entry&last&tab&bytes&Val&L&_&Ce&G&Low&Ext&At&Mt&Gt&Tail).
injection Val as<-;change(w2n tab+88<=w2n sp)in Ext.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride&u&Str&T& ->).
assert(Str24:stride=ValWord(n2w 24)).
{ cbn[eval extra.OPT_MMAP]in Str;rewrite L,FLOOKUP_UPDATE,Key in Str;injection Str as<-;vm_compute;reflexivity. }
subst stride;destruct(returned_decl _ _ _ _ _ _ _ T)as(cap&z&Value&Guard& ->).
cbn[eval set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Value;injection Value as<-.
lazymatch type of Guard with evaluate(_,?en)=_=>set(st:=en)in Guard end.
assert(Ncap:Ya st(strlit "ncap")(n2w 4))by reflexivity.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;cbn[evaluate_body]in Guard.
assert(Tb:Ya st(strlit "t")tab/\Ya st(strlit "key_len")(n2w 20) /\Ya st(strlit "stride")(n2w 24) /\Ya st(strlit "cap")(n2w 4)).
{ unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct Tb as(Tb&K&S&P).
destruct(Yf9X st z tab fp sp ret Ce Floor Low Ext ltac:(change(FLOOKUP(globals entry)YAv=Some(ValWord fp));rewrite G,FLOOKUP_UPDATE;exact Fp)ltac:(change(FLOOKUP(globals entry)scratch_key=Some(ValWord tab));rewrite G,FLOOKUP_UPDATE;reflexivity)Tb K S P Ncap Guard)as(keys&nodes&ord& -> &Layout&An&Fields&Cur&Fo).
exists tab,keys,nodes,ord;split;[reflexivity|split;[exact At|split;[exact An|split;[exact Layout|split;[intros i w In;unfold Yj;rewrite Mt;exact(Fields i w In)|split;[rewrite Gt;exact Cur|exact Fo]]]]]].
Qed.
Theorem Yf9Z {F}(s t:state 64 F)fp sp ret:code s=Yh ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yi guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord sp 24 4/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w).
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yf9Y s t fp sp ret C Floor Order Fp Sp Key Cap Run)as(tab&keys&nodes&ord&Ret&At&An&Layout&Fields&_).
exists tab,keys,nodes,ord;exact(conj Ret(conj At(conj An(conj Layout Fields)))).
Qed.
End Q3f.
Module Q3I.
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
Import QT QN QU QaY Qaw QnO Qgy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Qb9U QY Qak.
Theorem Yf9a {F} (s t:state 64 F)fp sp keylen cap ret:code s=Yh ->Ya s(strlit "key_len")keylen ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->evaluate(Yi guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab,ret=ValWord tab/\Yj t tab 24=panSem.Word(n2w 0).
Proof.
intros C Key Cap Fp Sp Ord E.
destruct(Yav6(strlit "t")(panLang.Const(n2w 88))Yavz s t fp sp ret C Fp Sp Ord eq_refl E)as(entry&last&base&bytes&Vbytes&L&M&Cu&Gu&Low&Ext&Mt&Gt&Tail).
injection Vbytes as<-.
assert(A:Yav3 entry(globals s)fp base)by exact(conj Gu(conj Fp Low)).
assert(Room:w2n base+88<=dimword 64)by(change(w2n base+88<=w2n sp)in Ext;pose proof(w2n_lt sp);lia).
unfold Yj;rewrite Mt.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
destruct(Yxh _ _ _ _ V)as(stride& ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")cap)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord]in Guard.
assert(Fields:exists(st:state 64 F),code st=code entry/\ globals st=globals entry/\ memory st=memory entry/\
Ya st(strlit "t")base/\ YCu table_names st/\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context[if negb ?b then _ else _]=>destruct(negb b)in Guard end.
- rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;unfold before;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;eexists;first[reflexivity|exact Key|exact Cap].
- rewrite(evaluate_eqn panLang.Skip)in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;unfold before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;eexists;first[reflexivity|exact Key|exact Cap]. }
destruct Fields as(st&Cst&Gst&Mst&Base&Scalars&Done).
assert(Ast:Yav3 st(globals s)fp base)by(unfold Yav3;rewrite Gst;exact A).
pose proof(Yav9 _ _ _ _ Yaw0 st z _ _ _ _ _(eq_trans Cst Cu)Ast Base Scalars Room Done)as(Ret&_).
exists base;split;[exact Ret|].
assert(Cursors:Yf6P st fp base).
{ unfold Yf6P;rewrite Gst,Gu,!FLOOKUP_UPDATE;auto. }
exact(Yf6V st z base fp base ret(eq_trans Cst Cu)Cursors Base Scalars ltac:(discriminate)Done).
Qed.
End Q3I.
Module QZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Definition Yf9b {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab/\w2n tab+88<=w2n child/\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord child 24 4/\
forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w) /\
(Ybh t ->Yj t child 136=panSem.Word tab).
Lemma Yf9c {F}:YcNE(@Yf9b F)Yd0s.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&rv&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Yf9a entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab& -> &Count).
destruct(Yaw1 entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(base&low& [= <-] &Lo&Hi&Ext&G&_).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbK pre u _(Var Local(strlit "del"))_ _(Ybe pre _ child(n2w 136)Ew)Dw Put)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Put)as(L&Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Put(YQ _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yq by lia;lia).
destruct(Yd0v u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last&Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yf9Z entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' &keys&nodes&ord& [= <-] &At&An&Layout&Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split.
+unfold YrW in*;intuition lia.
+intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y23 in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Yd0v u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)as(_&Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
- intros(w&End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbI _ _(Ybx _ 1)Yd0t _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x&X&Y&H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(Yd0u u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+exact Pub.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+split;[rewrite Yq by lia;lia|reflexivity].
+exact Tail.
Qed.
Theorem Yf9d {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yd8(w2n child)(globals t) /\YdT child/\Yf9b t child.
Proof.
apply(YcNG Yf9b).
apply(YcNF _ 4 after_bitmap eq_refl eq_refl).
exact Yf9c.
Qed.
 
End QZb.
Module Q36.
Import Parameters.
Import Qap.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QLN QaP QT5 QbD QbG Q2V QyQ QJ2 QLs Q3o QTt QnO Qau.
Definition Yf9e(tab keys nodes ord:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Y23 keys nodes ord) /\a=(tab+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Y23 keys nodes ord) ->m(tab+n2w i)%w=panSem.Word w|}.
intros m n Same Read i w At;rewrite Same;[exact(Read i w At)|exists i,w;auto].
Defined.
End Q36.
Module Q3O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QaG QaL QnO Qak QQ Qa5 Qap QZ QZb QT5 QbD Q2f Q2Z QQp QOV Qa2 QYT QbY Q0k Qf7 Qby.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition Yf9f {F}(t:state 64 F)(e:word 64):=exists l data tab,Yj t e 88=panSem.Word l/\Yj t l 0=panSem.Word data/\w2n tab+88<=w2n data/\w2n data<=w2n l/\
(Ybh t ->Yj t e 136=panSem.Word tab).
Theorem Yf9g {F}(s t:state 64 F)fp e msg rv:mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->Yf9f t e.
Proof.
intros M(sp&Fp&Sp&Ord&Ceiling)Ev Mg Room Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcN4 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(YcO _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l/\Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs&Mge).
destruct(YbK entry u _(Var Local(strlit "logs"))_ _(Ybe entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Store(YQ _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(YcNB u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->Yj last l i=Yj z l i).
{ intros i I;unfold Yj;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- rewrite Yq by lia;lia. }
 
destruct(YcO _ _ _ _ _ _ Tail)as(u1&Put1&Tail1).
destruct(Ybl _ _ _ _ Put1)as(L1&G1).
destruct(YcO _ _ _ _ _ _ Tail1)as(u2&Put2&Tail2).
destruct(Ybl _ _ _ _ Put2)as(L2&G2).
assert(M2:mapped u2)by exact(YQ _ _ _ _ Put2(YQ _ _ _ _ Put1 Mu)).
assert(Fp2:FLOOKUP(globals u2)YAv=Some(ValWord fp))by(rewrite G2,G1,Gl;exact Fz).
assert(Sp2:FLOOKUP(globals u2)scratch_key=Some(ValWord data))by(rewrite G2,G1,Gl;exact Sz).
assert(E2:Ya u2(strlit "e")e)by(unfold Ya;rewrite L2,L1;exact Eu).
assert(Mg2:Ya u2(strlit "msg")msg)by(unfold Ya;rewrite L2,L1,Loc;exact Mge).
change(evaluate(Yd0s,u2)=(Some(panSem.Return rv),last))in Tail2.
destruct(Ybb _ _ _ _ _ _ _ _ Tail2)as(args2&b2&ls2&sh2&rv2&z2&last2& [= <-] &Look2&Call2&Body2&Elast).
assert(Fn2:FLOOKUP Yh(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M2),Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?en)=_=>set(entry2:=en)in Call2 end.
destruct(Yaw1 entry2 z2 fp data(n2w 20)(n2w 4)rv2(proj1 M2)eq_refl eq_refl Fp2 Sp2 Floor Call2)as(tab&low& -> &Lo&Hi&Ext&G&_).
destruct(YcO _ _ _ _ _ _ Body2)as(u3&Put3&Tail3).
lazymatch type of Put3 with evaluate(_,?st)=_=>set(pre:=st)in Put3 end.
assert(Ew:Ya pre(strlit "e")e/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbK pre u3 _(Var Local(strlit "del"))_ _(Ybe pre _ e(n2w 136)Ew)Dw Put3)as(_&Pub3&_).
destruct(Ybl _ _ _ _ Put3)as(L3&G3).
assert(E3:Ya u3(strlit "e")e)by(unfold Ya;rewrite L3;exact Ew).
assert(M3:mapped u3)by exact(YQ _ _ _ _ Put3(YQ _ _ _ _ Call2 M2)).
assert(A3:scratch_below u3 fp e).
{ exists low;rewrite G3;change(globals pre)with(globals z2);rewrite G,!FLOOKUP_UPDATE;split;[exact Fp2|split;[reflexivity|lia]]. }
change(Yf9f last e).
exists l,data,tab;split;[|split;[|split;[lia|split;[lia|]]]].
- unfold Yj;rewrite Fr;[exact Pub|rewrite Yq by lia;lia].
- rewrite Fields by lia;exact D.
- intros(w&End).
assert(Gempty:FLOOKUP(globals last2)(strlit "evm_empty")=FLOOKUP(globals u3)(strlit "evm_empty")).
{ refine(YbI _ _(Ybx _ 1)Yd0t _ u3 last2 _(proj1 M3)Tail3);vm_compute;reflexivity. }
subst last.
change(FLOOKUP(globals last2)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
change(memory last2(e+n2w 136)%w=panSem.Word tab).
rewrite(Yd0u u3 last2 fp e(e+n2w 136)%w rv M3 A3(ex_intro _ w End)E3).
+exact Pub3.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L3;exact Mw.
+split;[rewrite Yq by lia;lia|reflexivity].
+exact Tail3.
Qed.
Lemma Yf9h {F}:YcNE(fun(t:state 64 F)e=>Yf9f t e)after_bitmap.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
exact(Yf9g s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.
 
Theorem Yf9i {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\YdT child/\Yf9f t child.
Proof.
intros M Msg Run.
destruct(YcNG(fun(x:state 64 F)e=>Yf9f x e)s t msg ret Yf9h M Msg Run)as(child& -> &_&Cells&P).
exists child;split;[reflexivity|split;[exact Cells|exact P]].
Qed.
 
Definition Yf9j {F}(s:state 64 F)(parent:word 64):=exists l data tab,Yj s parent 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s parent 136=panSem.Word tab/\w2n tab+88<=w2n data.
End Q3O.
Module QEM.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT.
Definition YQt {F}(s:state 64 F)(tab a:word 64):=
(w2n tab<=w2n a/\w2n a<w2n tab+88) \/exists nodes cap,cap<134217728/\Yj s tab 40=panSem.Word nodes/\Yj s tab 80=panSem.Word(n2w cap) /\w2n nodes<=w2n a/\w2n a<w2n nodes+(cap+1)*32.
 
Theorem YUN {F}(s t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:YmV s tab okeys onodes oord ocap size stride ->memaddrs t=memaddrs s ->
(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,YQt s tab a ->memory t a=memory s a) ->YmV t tab okeys onodes oord ocap size stride.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)Dom Mono Keep.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_& (D40&V40) &_).
pose proof Dist as(Rt&Rn&_).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
assert(Hd:forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Oo;apply Keep;left;rewrite Yq by lia;lia. }
assert(Nd:forall j k,w2n j<=cap ->k<32 ->memory t(YbQ nodes j(n2w k))=memory s(YbQ nodes j(n2w k))).
{ intros j k Bj Kb;apply Keep;right;exists nodes,cap;split;[exact Cb|];split;[exact V40|split;[exact V80|]].
rewrite(Yri nodes j(n2w k)cap Rn Bj);[|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]].
rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia);lia. }
assert(Bd:forall i:word 64,0<w2n i<w2n next ->w2n i<=cap)by(intros i L;lia).
exists keys,nodes,ord,pos,next,root,tag,cap.
split;[split;[|split;[|split]]|].
- apply(Yf7A s t);[exact Dom| |exact O].
intros j k Lj K;apply Nd;[exact(Bd j Lj)|lia].
- apply(header_transfer s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Head].
- apply(Yf7E s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Lay].
- split;[rewrite Dom;exact(proj1 Rs)|unfold Yj;rewrite Hd by lia;exact(proj2 Rs)].
- split;[exact KN|split;[intros i k Bi In;rewrite Dom;exact(Mapped i k Bi In)|]].
repeat(split;[eassumption|]).
split;[exact(Mono _ Floor)|].
destruct Place as[Orig|(Sk&KE&NO&Fo)];[left;exact Orig|right;exact(conj Sk(conj KE(conj NO(Mono _ Fo))))].
Qed.
End QEM.
Module Q4l.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QLN QaP QT5 QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QaS QmI QZb Q3O QEM QAT QyQ Q0k Qby.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition Yf9k {F}(s:state 64 F)(p:word 64):=exists l data tab keys nodes ord cap size stride,Yj s p 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s p 136=panSem.Word tab/\
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
YmV s tab keys nodes ord cap size stride/\YrW tab keys nodes ord p stride cap.
 
Definition Yf9l {F}(s:state 64 F)(p a:word 64):=a=(p+n2w 88)%w \/a=(p+n2w 136)%w \/(exists l,Yj s p 88=panSem.Word l/\a=(l+n2w 0)%w) \/
(exists tab,Yj s p 136=panSem.Word tab/\YQt s tab a).
Theorem packet_frame {F}(s t:state 64 F)p:Yf9k s p ->memaddrs t=memaddrs s ->
(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,Yf9l s p a ->memory t a=memory s a) ->Yf9k t p.
Proof.
intros(l&data&tab&keys&nodes&ord&cap&size&stride&P88&L0&P136&Ord&Ready&Order)Dom Mono Keep.
exists l,data,tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(left;reflexivity);exact P88|].
split;[unfold Yj;rewrite Keep by(right;right;left;exists l;split;[exact P88|reflexivity]);exact L0|].
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact Ord|split;[|exact Order]].
apply(YUN s t tab keys nodes ord cap size stride Ready Dom Mono).
intros a A;apply Keep;right;right;right;exists tab;exact(conj P136 A).
Qed.
 
Theorem Yf9m {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Ybh t ->exists child,ret=ValWord child/\YdT child/\Yf9j t child.
Proof.
intros Map Ev Cont K Msg E Empty.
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
destruct(Yf9d entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&tab&fp& (sp&Fp&Sp&Ord) &Head&Fresh&Pub).
destruct(Yf9i entry u msg(ValWord child)Map eq_refl New)as(c&Eq&_& (l&data&tab' &P88&L0&Ord' &Dl&P136)).
injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n tab) /\ (forall a,w2n tab<=w2n a ->memory z a=memory u a)).
{ apply(YcNI v z tab child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Ord)))) (YaXa _ _ _ _(Cont:Yqo entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(_&Keep).
destruct Empty as(w&End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbI _ _(Ybx _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
assert(Eu:Ybh u)by(exists w;exact End).
pose proof(Pub Eu)as T1;pose proof(P136 Eu)as T2;rewrite T1 in T2;injection T2 as<-.
pose proof(proj1 Cells)as Room.
assert(Lo:w2n tab<=w2n child)by lia.
exists child;split;[exact Result|split;[exact Cells|]].
exists l,data,tab;split;[|split;[|split;[|lia]]].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact P88|rewrite Yq by lia;lia].
- change(memory z(l+n2w 0)%w=panSem.Word data);rewrite Keep;[exact L0|rewrite Yq by(pose proof(w2n_lt l);lia);lia].
- change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact T1|rewrite Yq by lia;lia].
Qed.
Local Transparent Yh.
 
 
End Q4l.
Module QVl.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx QoT QUG Qb9h QdE Qhy Qb5 Q7f QdV Qcx Qbl QcY Qby QJv Qah Qpi Qai.
Import QIe QaP Qad7 QDl QoR QiT QCT QhF Qcp Q9L QaMg Qmf QLT Qb9i Qb9v Qb9u QPR QRV Q9m Qzg Q0k Q8W Qd6 Qb9s QyQ QaMc QAT QzS QkH Qb9w.
 
Definition YIT {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=forall(x:state 64 F),memory x=memory s ->forall hp old fresh warm,YWC x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YiY x parent(Yf8Z bs tx msg((old++fresh)++warm)parent).
Lemma YT3 {F}(s u:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:memory u=memory s ->YIT s parent bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Mu Own x Mx;exact(Own x(eq_trans Mx Mu)). Qed.
End QVl.
Module QbA0.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx QoT QUG Qb9h QdE Qhy Qb5 Q7f QdV Qcx Qbl QcY Qby QJv Qah Qpi Qai.
Import QIe QaP Qad7 QDl QoR QiT QCT QhF Qcp Q9L QaMg Qmf QLT Qb9i Qb9v Qb9u QPR QRV Q9m Qzg Q0k Q8W Qd6 Qb9s QyQ QaMc QAT QzS QkH Qb9w QXR Qb9z QaS Q7A Qb9m QVl.
Lemma Yf9n {F}(s en:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->reached Ydb s(Yi guestFn_htab_union_into)en ->YaJ(w2n hp)(globals en).
Proof.
intros M((Ptr&_&Limit&_) &_)Visit.
exact(Yf8W s en _ hp M Ptr Limit Visit(proj1(proj2(proj2 collection_observers)))).
Qed.
End QbA0.
Module Q87.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qcl QaT QgQ QpU QG QU QbB Qac Qby.
Open Scope N_scope.
Import Qak QmG Qcc Qag QaF.
Local Abbreviation root:=Ydb.
Local Abbreviation union:= (Yi guestFn_htab_union_into).
Definition Yf9o:=Call(Some(None,None)) (strlit "htab_union_into")
[Ya9(strlit "ev")136;Yk4 136].
Definition named_union(f:funname) :=bool_decide(f=strlit "htab_union_into").
Definition union_header(p:prog 64) :=match p with|Dec a One(panLang.Load One(Op Add[Var Local b;_])) (Dec i One _ _) =>bool_decide(a=strlit "cap" /\ b=strlit "src" /\ i=strlit "i")
|_=>false end.
Definition Yf9p(p:prog 64) :=match p with|Call _ f _|DecCall _ _ f _ _=>named_union f|_=>false end.
Definition Yf9q(p:prog 64) :=match p with|Call _ f(panLang.Load One(Op Add[Var Global k;_])::_) =>named_union f&&bool_decide(k=strlit "ev")
|_=>false end.
Definition Yf9r f:=Ymw f&&negb(bool_decide(f=strlit "merge_tx_into_block" \/f=strlit "incorporate_tx_into_block" \/f=strlit "process_withdrawals")).
Example deletion_checks:forallb(YqQ union_header named_union) (functions guestAst)=true/\
forallb(YaG(YhY union_header(fun _=>false)) (fun _=>true)) (functions guestAst)=true/\
forallb(YaG(fun p=>Yf9p p&&negb(Yf9q p))Yf9r) (functions guestAst)=true/\
YeY Yf9q root=[Yf9o] /\
keeps_key(strlit "ev")Ymw root=true/\
FLOOKUP Yh(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh evaluate.
Theorem Yf9s {F}(start en:state 64 F)parent dst:code start=Yh ->YF start parent ->reached root start union en ->Ya en(strlit "dst")dst ->exists caller,reached root start Yf9o caller/\ memory en=memory caller/\
memaddrs caller(parent+n2w 136)%w/\ dst=Yaa(memory caller)parent 136.
Proof.
intros Code Ev R D. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Yf2 union_header(fun _=>false)named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf9p site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaU _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc4 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ya9(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(Yk4 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ya9 in T;cbn[eval]in T;rewrite(YdC caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists caller;split;[exact At|split;[reflexivity|split;[exact Dom|]]].
unfold Ya in D;cbn[locals set_locals]in D.
change(Some(ValWord(Yaa(memory caller)parent 136))=Some(ValWord dst))in D.
now injection D.
Qed.
End Q87.
Module QbA1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qcl QaT QgQ QpU QG QU QbB Qac Qby.
Open Scope N_scope.
Import Qak QmG Qcc Qag QaF Q87 Qlk.
Local Abbreviation root:=Ydb.
Definition Yf9t:=Store(Yfs(strlit "ev")96)
(Op Add[Ya9(strlit "ev")96;Yk4 96]).
Definition Yf9u:=Seq Yf9o(panLang.Return(Const(n2w 0))).
Definition Yf9v(p:prog 64):=match p with|Seq(Store _ _) (Seq c _) |Seq c(panLang.Return _) =>Yf9q c|_=>Yf9q p end.
Example deletion_tail_checks:forallb(YqQ Yf9v(fun _=>false)) (functions guestAst)=true/\
forallb(YaG(YhY Yf9v(Yi4 Yf9v)) (fun _=>true))
(functions guestAst)=true/\
YeY(Yi4 Yf9v)root=[Seq Yp2 YvD;YvD;Yf9u].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Lemma Yf9w {F}(start s:state 64 F)p:code start=Yh ->reached root start p s ->Yf9v p=true ->exists q u,reached root start q u/\child_run q u p s/\
(q=Seq Yp2 YvD \/q=YvD \/q=Yf9u).
Proof.
intros Code R Part. destruct deletion_tail_checks as(Decl&Parents&Sites).
destruct(Yf2 Yf9v(Yi4 Yf9v) (fun _=>false)Decl Parents root start s p Code eq_refl eq_refl R Part)as(q&u&At&Edge& [Mark|(f&args&ls&rt&Bad&_)]).
2:discriminate Bad.
pose proof(Yc4 _ _ _ _ _ Code At Mark)as Found.
rewrite Sites in Found;exists q,u;split;[exact At|split;[exact Edge|]].
destruct Found as[<-|[<-|[<-|[]]]];auto.
Qed.
Theorem Yf9x {F}(start caller:state 64 F):code start=Yh ->reached root start Yf9o caller ->exists s mid,reached root start(Seq Yp2 YvD)s/\
evaluate(Yp2,s)=(None,mid) /\evaluate(Yf9t,mid)=(None,caller).
Proof.
intros C R.
assert(E:reached root start Yf9u caller).
{ destruct(Yf9w start caller _ C R eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;assumption. }
assert(T:exists mid,reached root start YvD mid/\evaluate(Yf9t,mid)=(None,caller)).
{ destruct(Yf9w start caller _ C E eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;exists u;split;assumption. }
destruct T as(mid&Tail&Store).
destruct(Yf9w start mid _ C Tail eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;exists u,mid;split;[exact A|split;assumption].
Qed.
End QbA1.
Module QbA2.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qad QLO Qb9l Qf7 QOg QsU.
Import Qzg Qb9m Qlk Qbu Qds Qbn QDU Qah QaU QwG Qkx QqJ QaMW Qag Qcc ProtectedGlobal Qaa.
Import QYV.
 
Theorem Yf9y {F}(s t:state 64 F)parent entry cursor rv(P:footprint):mapped s ->YH parent ->Yo s cursor ->w2n cursor<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->YiY s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YiY t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep)E Log Run.
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf8T s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
destruct Words as(Base&N&Cap).
assert(Slot:YcMq s l P).
{ apply(YdWK s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ->Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YcMr s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yj;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
Theorem Yf9z {F}(start s t:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->reached Ydb start Yp2 s ->YiY s parent P ->evaluate(Yp2,s)=(None,t) ->YiY t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>YiY u parent P/\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->I x ->I y).
{ intros x y Data(Owned&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(Yf8X x y parent P Mem Owned)|now rewrite Mem]. }
refine(YbMj Ydb start I Yaah YOS Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YOS,Yaag;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yi guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydb start(Yi guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf8W start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf9y en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Ynd 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCt F _ Yy(fun _=>false)_ _ _ x z r(YP _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QbA2.
Module QDA.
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
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS QnQ QTb QAu QeQ QgT QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QaP Qaq QcK Qbd Qkt QakO Qaya Qayb QCw QhF Qb5 QAv Qrq Q7f QaE Qat Qce Qap Qayc QRV Qb9 QhO QQ4 QRG Qb9j Qb9k QLT Q9L QaMd QmG QbK Q8W Qad QLO Qb9l Qf7 QOg QsU.
Import Qzg Qb9m Qlk Qbu Qds Qbn QDU Qah QaU QwG Qkx QqJ QaMW Qag Qcc ProtectedGlobal Qaa.
Import QYV QbA2 Q0k QEM QAT QyQ QaS.
Lemma Y5m {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:Yo s hp ->YmV s tab ok onodes oo oc size stride ->YrW tab ok onodes oo parent stride oc ->forall a,YQt s tab a ->w2n a+8<=w2n hp \/ (scratchStart<=w2n a/\ w2n a<w2n tab+88).
Proof.
intros Hp(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)
(Low&OEnd&NEnd&KEnd&Tab)a[Header|(ns&c&Small&V&C&Range)].
- right;change(w2n Yz)with scratchStart in Hi;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-;subst c.
destruct Place as[(_& -> &_& -> &L&_)|(_&_&End&h&H&Bound&_)].
+right;change(w2n Yz)with scratchStart in L;lia.
+left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Definition YxY {F}(s:state 64 F)(tab parent:word 64):footprint:=fun a=>a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/YQt s tab a.
End QDA.
Module QbA3.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx QoT QUG Qb9h QdE Qhy Qb5 Q7f QdV Qcx Qbl QcY Qby QJv Qah Qpi Qai.
Import QIe QaP Qad7 QDl QoR QiT QCT QhF Qcp Q9L QaMg Qmf QLT Qb9i Qb9v Qb9u QPR QRV Q9m Qzg Q0k Q8W Qd6 Qb9s QyQ QaMc QAT QzS QkH Qb9w QXR Qb9z QaS Q7A Qb9m QbA0 QEM Qbf Q87 QVl.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=let dst:=Yaa(memory s)parent 136 in
forall caller,reached Ydb s Yf9o caller ->memaddrs caller(parent+n2w 136)%w ->memory caller(parent+n2w 136)%w=memory s(parent+n2w 136)%w/\
exists keys nodes ord cap size stride,YmV s dst keys nodes ord cap size stride/\
YrW dst keys nodes ord parent stride cap/\
(forall a,YQt s dst a ->memory caller a=memory s a) /\
(forall ns,Yj s dst 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Yh8 bs tx msg items a ->YNI s dst stride a).
End QbA3.
Module Q2k.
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
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QbK QWx QoT QUG Qb9h QdE Qhy Qb5 Q7f QdV Qcx Qbl QcY Qby QJv Qah Qpi Qai.
Import QIe QaP Qad7 QDl QoR QiT QCT QhF Qcp Q9L QaMg Qmf QLT Qb9i Qb9v Qb9u QPR QRV Q9m Qzg Q8W Qd6 Qb9s QyQ QaMc QAT QzS QkH Qb9w QXR Qb9z QaS Q7A Qb9m QbA0 QEM Qbf Q87 QbA1 QDA QbA3 Q0k Qlk Qae Qad QbA2 QYV.
 
Definition YfA0 {F}(s:state 64 F)bs tx msg items parent:=let dst:=Yaa(memory s)parent 136 in
YiY s parent(YxY s dst parent) /\
(forall entry,reached Ydb s(Seq Yp2 YvD)entry ->forall a,YAZ parent a ->memory entry a=memory s a) /\
exists keys nodes ord cap size stride,YmV s dst keys nodes ord cap size stride/\
YrW dst keys nodes ord parent stride cap/\
(forall ns,Yj s dst 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Yh8 bs tx msg items a ->YNI s dst stride a).
Lemma YfA1 {F}(start:state 64 F)parent hp bs tx msg items:mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->YfA0 start bs tx msg items parent ->parent_deletion_sites start bs tx msg items parent.
Proof.
intros M Fr Ev Hp Lim(Own&Pre&keys&nodes&ord&cap&size&stride&R&Order&Arrays);unfold parent_deletion_sites;intros caller Call Dom.
set(dst:=Yaa(memory start)parent 136)in*.
set(P:=YxY start dst parent).
destruct(Yf9x start caller(proj1 M)Call)as(entry&mid&At&Loop&Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y5m start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n Yz)with scratchStart in Lim.
pose proof Order as(_&_&_&_&Top).
assert(Low:forall a,YQt start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:YiY entry parent P)by exact(Yf8b start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf9z start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n Yz);exact Lim)Bp
ltac:(left;reflexivity)AL Owned Loop)as(_&Keep).
assert(Out:forall a,P a ->YAZ parent a).
{ intros a A i I E;cbn in I;assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_&_&_&_&Check&_).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check AT))Ev)as Emid.
pose proof(YaL8 _ _ _ _ _ _(YdC mid _ parent 96 Emid)Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|split;[|exact Arrays]]].
intros a A;apply All;now right;right.
Qed.
End Q2k.
Module Qs5.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QaS QmI QZb Q3O QEM QAT QyQ Q0k Qby.
Import Q4l Q2k QYV QLN QT5 QDA Qzg QLO QaP Qf7 Qae.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition owned_packet {F}(s:state 64 F)(p:word 64):=exists tab keys nodes ord cap size stride,Yj s p 136=panSem.Word tab/\YmV s tab keys nodes ord cap size stride/\
YrW tab keys nodes ord p stride cap/\YiY s p(YxY s tab p).
 
Theorem YfA2 {F}(s u:state 64 F)parent:owned_packet s parent ->memory u=memory s ->memaddrs u=memaddrs s ->
(forall low,YaJ low(globals s) ->YaJ low(globals u)) ->let dst:=Yaa(memory u)parent 136 in
YiY u parent(YxY u dst parent) /\
exists keys nodes ord cap size stride,YmV u dst keys nodes ord cap size stride/\
YrW dst keys nodes ord parent stride cap.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own)Mem Dom Mono dst.
assert(Dst:dst=tab)by(unfold dst,Yaa;rewrite Mem;change(theWord(Yj s parent 136)=tab);rewrite P136;reflexivity).
rewrite Dst;split.
- assert(Cells:YxY u tab parent=YxY s tab parent)by(unfold YxY,YQt,Yj;rewrite Mem;reflexivity).
rewrite Cells;exact(Yf8X s u parent _ Mem Own).
- exists keys,nodes,ord,cap,size,stride;split;[|exact Order].
apply(YUN s u tab keys nodes ord cap size stride R Dom Mono).
intros a _;rewrite Mem;reflexivity.
Qed.
 
Definition Yed {F}(s:state 64 F)(p a:word 64):=
(exists tab,Yj s p 136=panSem.Word tab/\YxY s tab p a) \/
(exists l,Yj s p 88=panSem.Word l/\exists i,List.In i[0;8;16] /\a=(l+n2w i)%w).
Lemma YfA3 {F}(s t:state 64 F)tab p:w2n tab+88<=dimword 64 ->(forall a,YQt s tab a ->memory t a=memory s a) ->forall a,YxY t tab p a<->YxY s tab p a.
Proof.
intros Room Keep.
assert(H40:Yj t tab 40=Yj s tab 40)by(unfold Yj;apply Keep;left;rewrite Yq by lia;lia).
assert(H80:Yj t tab 80=Yj s tab 80)by(unfold Yj;apply Keep;left;rewrite Yq by lia;lia).
intros a;unfold YxY,YQt;rewrite H40,H80;tauto.
Qed.
Theorem owned_packet_frame {F}(s t:state 64 F)p:owned_packet s p ->memaddrs t=memaddrs s ->
(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,Yed s p a ->memory t a=memory s a) ->owned_packet t p.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order& (l&data&count&c&P88& (V0&V8&V16) &Rest))Dom Mono Keep.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,YxY s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YQt s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YUN s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|]].
exists l,data,count,c;split;[unfold Yj;rewrite Del by(left;reflexivity);exact P88|].
split;[unfold Yfg;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl&Lp&Pos&Fit&Span&Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(YfA3 s t tab p Room Bd x));exact Px|exact Wx].
Qed.
End Qs5.
Module QbA4.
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
Import QT QN QU QaY Qaw QnO Qgy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Qb9U QY Qak.
Import Parameters.
Import QyQ QaG QaL Qa5 Qg1.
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
Import QN QU QaY Qiy Qaw Qgy QaG.
Import alignment.
Import QnO QLs QJ2 Qiy.
Import Q3f.
Theorem YfA4 {F}(s t:state 64 F)fp sp ret:code s=Yh ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yi guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord sp 24 4/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof. exact(Yf9Y s t fp sp ret). Qed.
End QbA4.
Module Q2l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ QZb QbA4.
 
Definition YfA5 {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab/\w2n tab+88<=w2n child/\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord child 24 4/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w) /\scratch_below t fp ord) /\
(Ybh t ->Yj t child 136=panSem.Word tab).
Lemma YfA6 {F}:YcNE(@YfA5 F)Yd0s.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&rv&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Yf9a entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab& -> &Count).
destruct(Yaw1 entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(base&low& [= <-] &Lo&Hi&Ext&G&_).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbK pre u _(Var Local(strlit "del"))_ _(Ybe pre _ child(n2w 136)Ew)Dw Put)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Put)as(L&Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Put(YQ _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yq by lia;lia).
destruct(Yd0v u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last&Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(YfA4 entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' &keys&nodes&ord& [= <-] &At&An&Layout&Fields&Cur&Fo).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split;[unfold YrW in*;intuition lia|split].
+intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y23 in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Yd0v u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)as(_&Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
+pose proof Layout as(L1&L2&L3&L4&L5);pose proof Ord as(O1&O2);cbn in L2,L3,L4.
assert(Au2:scratch_below u fp ord).
{ exists ord;rewrite Gu;change(globals pre)with(globals z);split;[rewrite G,!FLOOKUP_UPDATE;auto|split;[exact Cur|lia]]. }
destruct(Yd0v u last fp ord child tab ret Mu Au2 Eu Room ltac:(lia)Tail)as(Last2&_).
exact Last2.
- intros(w&End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbI _ _(Ybx _ 1)Yd0t _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x&X&Y&H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(Yd0u u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+exact Pub.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+split;[rewrite Yq by lia;lia|reflexivity].
+exact Tail.
Qed.
Theorem YfA7 {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yd8(w2n child)(globals t) /\YdT child/\YfA5 t child.
Proof.
apply(YcNG YfA5).
apply(YcNF _ 4 after_bitmap eq_refl eq_refl).
exact YfA6.
Qed.
 
Theorem YfA8 {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec tab fp,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdT child/\
FLOOKUP(globals t)YAv=Some(ValWord fp) /\w2n tab+88<=w2n child/\(Ybh t ->Yj t child 136=panSem.Word tab) /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord child 24 4/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj t tab i=panSem.Word w) /\w2n rec+104<=w2n ord).
Proof.
intros Map Ev Cont K Msg E.
destruct(Ybpf s t ret(proj1 Map)E)as(_&saved&CurSaved&EndOrder).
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
destruct(YfA7 entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&tab&fp& (sp&Fp&Sp&Ord) &Head&Fresh&Pub).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Fl:exists fl,(exists sp',FLOOKUP(globals u)YAv=Some(ValWord fp) /\FLOOKUP(globals u)scratch_key=Some(ValWord sp') /\w2n fp<=w2n sp'<=w2n fl) /\
w2n fl<=w2n tab/\(scratchStart<=w2n fp ->exists keys nodes ord,fl=ord/\aligned 3 tab=true/\aligned 3 nodes=true/\YrW tab keys nodes ord child 24 4/\
(forall i w,List.In(i,w)(Y23 keys nodes ord) ->Yj u tab i=panSem.Word w))).
{ destruct(N.le_gt_cases scratchStart(w2n fp))as[Floor|No].
- destruct(Fresh Floor)as(keys&nodes&ord&At&An&Geom&Fields& (sp2&Fp2&Sp2&Ord2)).
exists ord;split;[exists sp2;exact(conj Fp2(conj Sp2 Ord2))|split;[unfold YrW in Geom;cbn in Geom;lia|]].
intros _;exists keys,nodes,ord;auto.
- exists tab;split;[exists sp;exact(conj Fp(conj Sp Ord))|split;[lia|intros H;lia]]. }
destruct Fl as(fl& (sp' &Fpu&Spu&Ordu) &FlTab&FlFresh).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n fl) /\ (forall a,w2n fl<=w2n a ->memory z a=memory u a)).
{ apply(YcNI v z fl child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp' (conj Fpu(conj Spu Ordu)))) (YaXa _ _ _ _(Cont:Yqo entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Gap) &Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved))in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as<-.
pose proof(proj1 Cells)as Room.
assert(Gfp:FLOOKUP(globals z)YAv=FLOOKUP(globals v)YAv).
{ refine(YbI _ _(Ybx _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child,ptr,tab,fp;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
split;[exact(eq_trans Gfp Fp)|split;[exact Head|split]].
- intros(w&End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbI _ _(Ybx _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[apply Pub;exists w;exact End|rewrite Yq by lia;lia].
- intros Floor;destruct(FlFresh Floor)as(keys&nodes&ord& -> &At&An&Geom&Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|split;[exact Geom|split;[|exact Gap]]]].
intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y23 in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory z(tab+n2w i)%w=panSem.Word w);rewrite Keep;[exact(Fields i w In)|rewrite Yq by lia;lia].
Qed.
End Q2l.
Module QiJ.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QaS QmI QZb Q3O QEM QAT QyQ Q0k Qby.
Import Q4l Q2k QYV QLN QT5 QDA Qzg QLO QaP Qf7 Qae.
Import Qs5 Q2l.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition YBU {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,Yj s p 136=panSem.Word tab/\YmV s tab keys nodes ord cap size stride/\
YrW tab keys nodes ord p stride cap/\YiY s p(YxY s tab p) /\
w2n r+104<=w2n ord/\(forall l,Yj s p 88=panSem.Word l ->w2n tab+88<=w2n l).
Lemma YfA9 {F}(s:state 64 F)p r:YBU s p r ->owned_packet s p.
Proof. intros(tab&keys&nodes&ord&cap&size&stride&A&B&C&D&_&_);exists tab,keys,nodes,ord,cap,size,stride;auto. Qed.
 
Local Transparent Yh.
Theorem YfAA input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yi guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y8 t ->Ybh t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YdT child/\
(w2n child<=scratchEnd ->YBU t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yh)by(change(code s0=Yh);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YP _ _ Code _ _ At)|rewrite(YbD _ _ _ _ At);exact(YR _ _ _ D)]).
assert(Prev:Yqo s)by(apply(Yez input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(Yez input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(YfA8 s t parent kind msg ret M Ev Prev Kind Msg Run)as(child&rec&tab&f& -> &_&Cur&_&Cells&Key&Ext&Pub&Fresh).
destruct(Yf9m s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
rewrite(Pub Empty)in L136;injection L136 as<-.
destruct(YcNK s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as<-.
destruct Below as(sp' &Fp' &Sp' &Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as<-.
assert(Heap:YaJ sourceBase(globals t))by(exists hp;split;[exact Hpg|split;[exact Lo|rewrite YE2,<-YeWc;exact HpHi]]).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi.
destruct(Fresh Low)as(keys&nodes&ord&Al&An&Order&Fields&Rb).
pose proof(Yf7r t tab keys nodes ord child Mt Order Fields Al An Hi Heap)as R.
pose proof(proj1 Cells)as Room.
pose proof(Y5m t child hp tab keys nodes ord 4 20 24 Hpg R Order)as Band.
exists tab,keys,nodes,ord,4,20,24;split;[exact(Pub Empty)|split;[exact R|split;[exact Order|split;[|split;[exact Rb|]]]]].
2:{ intros l2 L2;rewrite G88 in L2;injection L2 as<-;lia. }
exists l',data',0,4;split;[exact G88|split;[exact(conj G0(conj G8 G16))|]].
split;[lia|split;[exact L24|split;[lia|split;[lia|split;[lia|]]]]].
pose proof Ord as Tab.
intros x Px Wx.
assert(Wl:w2n data'<=w2n x).
{ destruct Wx as[(i&I& ->)|(Wl&_)];[|exact Wl].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
destruct Px as[->|[->|B]].
- rewrite Yq in Wl by lia;destruct Wx as[(i&I&E)|(_&Wh)].
+apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by lia;lia.
+rewrite Yq in Wh by lia;lia.
- rewrite Yq in Wl by lia;destruct Wx as[(i&I&E)|(_&Wh)].
+apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by lia;lia.
+rewrite Yq in Wh by lia;lia.
- destruct(Band x B)as[H|H];lia.
Qed.
 
Lemma YfAB {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:Yo s hp ->YmV s tab ok onodes oo oc size stride ->YrW tab ok onodes oo parent stride oc ->forall a,YQt s tab a ->w2n a+8<=w2n hp \/w2n oo<=w2n a.
Proof.
intros Hp(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)
(Low&OEnd&NEnd&KEnd&Tab)a[Header|(ns&c&Small&V&C&Range)].
- right;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-;subst c.
destruct Place as[(_& -> &_& -> &L&_)|(_&_&End&h&H&Bound&_)].
+right;lia.
+left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Theorem YfAC {F}(s:state 64 F)p r hp:YBU s p r ->Yo s hp ->YH p ->forall a,Yed s p a ->w2n a+8<=w2n hp \/w2n r+104<=w2n a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh)Hp(Pf&Roof&_)a A.
change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Off:forall i,i<=136 ->w2n(p+n2w i)%w=w2n p+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(YfAB s p hp tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;lia].
- pose proof(Lh l L)as Tl.
destruct Own as(l' &data&count&c&L' &_&Sl&Lp&_).
rewrite L in L';injection L' as<-.
right;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QiJ.
Module QbA5.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QmI QZb Q3O QAT QyQ Q0k Qby.
Import Q4l Q2k QLN QT5 QLO QaP Qf7.
Import Qs5 QiJ QbA2 QYV Qad Qae QDA QEM Qzg QbH Qdk QaS Qf4 Qip.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfAD:=map strlit["memcpy";"lst_push"].
Definition YfAE:=fold_left Yqn YfAD YMp.
Example log_heap_checked:arena_check YfAE(Yi guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfAF {F} low:@Y7c(YaJ low)F(Yi guestFn_log_append).
Proof.
refine(YpQ _(YsP low)_ _ _ log_heap_checked).
exact(YoE Yqn(@YsC(YaJ low)F)
(@YCP(YaJ low)(YsP low)F)YfAD
YMp(YbJD low)).
Qed.
Lemma YfAG {F}(s:state 64 F)p(P Q:footprint):
(forall a,Q a ->P a) ->YiY s p P ->YiY s p Q.
Proof.
intros Sub(l&data&count&cap&A&B&C&D&E&G&H&Disj);exists l,data,count,cap.
repeat(split;[assumption|]);intros x Qx W;exact(Disj x(Sub x Qx)W).
Qed.
 
Theorem active_log_packet {F}(s t:state 64 F)ev rec entry cursor rv:YBU s ev rec ->mapped s ->YH ev ->Yo s cursor ->w2n cursor<=w2n Yz ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YBU t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh)M Fr Hp Lim E Log Run.
set(P:=YxY s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y5m s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf9y s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(YfAF low s t _ M A Run I)).
assert(Bd:forall a,YQt s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YUN s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|]]]].
- apply(YfAG t ev P);[|exact Own'].
intros a A;exact(proj1(YfA3 s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yj in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
End QbA5.
Module QLv.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qf7 QPN QOg QsU QaP Qae Qad QQ QZ QaL QaG QY QT QN Qbc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YB4 {F}(s:state 64 F)l(P:footprint):=exists hp data n cap,Yo s hp/\Yfg s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\
w2n data+8*cap<=w2n hp<=w2n Yz/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem YfAH {F}(s z t:state 64 F)l P key e rv value:mapped s ->YB4 s l P ->evaluate(Yi guestFn_lst_push,YLX s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YB4 t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMq s l P).
{ apply(YdWK s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(YeB3(YLX s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdWL s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbK writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yab hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yab hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yab hp(n2w(8*cap*2))),base,(n+1),capacity;split.
+unfold Yo;rewrite(proj2(Ybl _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold Yfg,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End QLv.
Module QG1.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QZb Q3O QyQ Q0k Qby.
Import Q4l Q2k QLN QT5 QLO QaP Qf7.
Import Qs5 QiJ QbA2 QYV Qad Qae QDA QEM Qzg QbH Qdk QaS Qf4 Qip.
Import QbA5 QXR Q7A QAT QzS QmI.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition YfAI {F}(s:state 64 F)(p tab:word 64)stride:=forall l data c,Yj s p 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w c) ->c<dimword 64 ->
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
(w2n data<scratchStart ->forall i,i<c ->YaJ(w2n data+8*i+8)(globals s) /\YNI s tab stride(n2w(w2n data+8*i))).
Lemma YfAJ {F}(s:state 64 F)tab ok on oo oc size stride(a x ns:word 64)c:YmV s tab ok on oo oc size stride ->YNI s tab stride a ->w2n a<=w2n x<w2n a+8 ->c<134217728 ->Yj s tab 40=panSem.Word ns ->Yj s tab 80=panSem.Word(n2w c) ->w2n ns<=w2n x ->w2n x<w2n ns+(c+1)*32 ->False.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &_)Clear Ax Small N40 C80 Lo Hi.
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&_&_&Os).
destruct(Clear keys ns ord c(proj2 Ks)N40(proj2 Os)C80 Small)as(_&Apart&_).
unfold Yth in Apart;lia.
Qed.
Lemma ready_heap {F}(s:state 64 F)tab ok on oo oc size stride:YmV s tab ok on oo oc size stride ->exists hp,Yo s hp/\w2n hp<=w2n Yz.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&_&_&_&_&_&_&_&_&_&_&_&_&_& (hp&H&_&B) &_).
exists hp;split;[exact H|exact B].
Qed.
Theorem YfAK {F}(s t:state 64 F)ev tab keys nodes ord cap size stride b value ret:Yj s ev 136=panSem.Word tab ->YmV s tab keys nodes ord cap size stride ->YrW tab keys nodes ord ev stride cap ->YiY s ev(YxY s tab ev) ->(forall l,Yj s ev 88=panSem.Word l ->w2n tab+88<=w2n l) ->YfAI s ev tab stride ->mapped s ->YH ev ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t ev 136=panSem.Word tab/\YmV t tab keys nodes ord cap size stride/\
YiY t ev(YxY t tab ev) /\(forall l,Yj t ev 88=panSem.Word l ->w2n tab+88<=w2n l) /\
YfAI t ev tab stride.
Proof.
intros P136 R Order Own Lh Clear M Fr T K V Run.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Yf7m s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(Rt&Dom).
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(w2n_lt ev)as Evb.
change(w2n Yz)with scratchStart in*.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
{ intros a A;apply(Yf7n s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
- change(w2n Yz)with scratchStart;lia.
- unfold YFl,Yth;repeat split;right;lia. }
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(K88:Yj t ev 88=Yj s ev 88)by(unfold Yj;apply Keep;rewrite Off by lia;lia).
assert(K136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply Keep;rewrite Off by lia;lia).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(YGG low s t _ M A Run I)).
destruct Own as(l&data&count&c&L88& (V0&V8&V16) &Sl&Lp&Pos&Fit&Span&Disj).
pose proof(Lh l L88)as Tl.
assert(KL:forall i,i<=16 ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;rewrite Yq by lia;lia).
assert(ClearT:YfAI t ev tab stride).
{ intros l' d' c' A88 A0 A16 Cb;rewrite K88 in A88;rewrite L88 in A88;injection A88 as<-.
rewrite KL in A0,A16 by lia.
destruct(Clear l d' c' L88 A0 A16 Cb)as(Sc&Hp);split;[exact Sc|].
intros Low i Ri;destruct(Hp Low i Ri)as(Al&Cl);split;[exact(Mono _ Al)|].
apply(Yf9T s t tab keys nodes ord b _ cap size stride value ret R M T K V Run);[|exact Cl].
rewrite w2n_n2w,N.mod_small;[exact Al|destruct Al as(h&_&Hb&Hl);change(w2n Yz)with 2952790016 in Hl;change(dimword 64)with 18446744073709551616;lia]. }
destruct(ready_heap t tab keys nodes ord cap size stride Rt)as(hp2&Hp2&HpHi).
change(w2n Yz)with scratchStart in HpHi.
split;[unfold Yj in*;rewrite K136;exact P136|split;[exact Rt|split;[|split;[|exact ClearT]]]].
- exists l,data,count,c;split;[rewrite K88;exact L88|split;[unfold Yfg;rewrite !KL by lia;exact(conj V0(conj V8 V16))|]].
repeat(split;[assumption|]).
intros x Px Wx.
destruct Px as[->|[->|B]];[exact(Disj _(or_introl eq_refl)Wx)|exact(Disj _(or_intror(or_introl eq_refl))Wx)|].
assert(Lx:w2n tab+88<=w2n x \/(w2n data<scratchStart/\w2n data<=w2n x<w2n data+8*c)).
{ destruct Wx as[(i&I& ->)|(Wl&Wh)].
- left;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- destruct(N.le_gt_cases scratchStart(w2n data))as[Sd|Hd].
+left;pose proof(proj1(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))Sd);lia.
+right;lia. }
destruct Lx as[Hi|(Hd&Lo&Hi)].
+destruct(Y5m t ev hp2 tab keys nodes ord cap size stride Hp2 Rt Order x B)as[H|H];lia.
+set(i:=(w2n x-w2n data)/8).
assert(Ix:8*i<=w2n x-w2n data<8*i+8)by(unfold i;pose proof(N.div_mod(w2n x-w2n data)8 ltac:(lia));pose proof(N.mod_lt(w2n x-w2n data)8 ltac:(lia));lia).
assert(Ic:i<c)by(unfold i in*;lia).
destruct(proj2(ClearT l data c ltac:(rewrite K88;exact L88)ltac:(rewrite KL by lia;exact V0)ltac:(rewrite KL by lia;exact V16)ltac:(change(dimword 64)with 18446744073709551616;lia))Hd i Ic)as((h&Hh&Hb) &Cl).
change(w2n Yz)with scratchStart in Hb.
assert(Aw:w2n(n2w(w2n data+8*i):word 64)=w2n data+8*i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct B as[Hdr|(ns&c2&Small&N40&C80&Rlo&Rhi)].
*lia.
*apply(YfAJ t tab keys nodes ord cap size stride _ x ns c2 Rt Cl ltac:(rewrite Aw;lia)Small N40 C80 Rlo Rhi).
- intros l' A;rewrite K88 in A;exact(Lh l' A).
Qed.
End QG1.
Module QbA6.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QZb Q3O QyQ Q0k Qby.
Import Q4l Q2k QLN QT5 QLO QaP Qf7.
Import Qs5 QiJ QbA2 QYV QDA QEM Qzg QbH Qdk QaS Qf4 Qip.
Import QbA5 QXR Q7A QAT QzS QmI.
Import QN QT QU Qak QY QaY QaG QaL Qa5 QjU QsU QLv Qay QQ Qaw QaC QPN Qae Qad QZ Qa2 Qd6 QaI Qas QG1 Qb9l Qlk.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem YfAL {F}(s t:state 64 F)ev l hp n cap rv:mapped s ->Ya s(strlit "e")ev ->Yj s ev 88=panSem.Word l ->Yj s l 8=panSem.Word(n2w n) ->Yj s l 16=panSem.Word(n2w cap) ->n<=cap ->16*cap<dimword 64 ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->exists stop,Yo t stop/\w2n hp+(if n<?cap then 0 else 16*cap)<=w2n stop<=w2n Yz.
Proof.
intros M E List Len K Fit Size H Limit Run.
pose proof(proj1 M:code s=Yh)as C.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(Ytb s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&End);apply Ypj in End;subst last.
destruct(YeB3(YLX s l)z l hp n cap 8 slot M H Limit
ltac:(change(dimword 64)with 18446744073709551616 in*;lia)Fit ltac:(change(dimword 64)with 18446744073709551616 in*;lia)eq_refl eq_refl Len K Call)as(Frontier&Gain).
exists(if n<?cap then hp else Yab hp(n2w(8*cap*2)));split.
- unfold Yo in*;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(if n<?cap then hp else Yab hp(n2w(8*cap*2))))).
rewrite(proj2(Ybl _ _ _ _ Put));exact Frontier.
- destruct(n<?cap);lia.
Qed.
 
Lemma YfAM {F}(s:state 64 F)tab ok on oo oc size stride p hp a:YmV s tab ok on oo oc size stride ->YrW tab ok on oo p stride oc ->Yo s hp ->w2n hp<=w2n a ->w2n a+8<=scratchStart ->YNI s tab stride a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)
(S1&S2&S3&S4&S5)Hp Lo Up k n o c Kc Nc' Oc Cc Small.
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ks)in Kc;rewrite(proj2 Ns)in Nc';rewrite(proj2 Os)in Oc.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in Cc.
injection Kc as<-;injection Nc' as<-;injection Oc as<-;injection Cc as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
subst c;unfold Yth.
destruct Place as[(Ek&En&Eo&Ec&_&_)|(Sk&KE&NO&h&H&Bound&_)].
- subst;lia.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Theorem YfAN {F}(s t:state 64 F)ev tab keys nodes ord cap size stride entry cursor rv:Yj s ev 136=panSem.Word tab ->YmV s tab keys nodes ord cap size stride ->YrW tab keys nodes ord ev stride cap ->YiY s ev(YxY s tab ev) ->YfAI s ev tab stride ->mapped s ->YH ev ->Yo s cursor ->w2n cursor<=w2n Yz ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YfAI t ev tab stride.
Proof.
intros P136 R Order Own Clear M Fr Hp Lim E Log Run.
set(P:=YxY s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y5m s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf9y s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_&Keep).
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I;unfold Yj;apply Keep;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Tr:forall a,YNI s tab stride a ->YNI t tab stride a).
{ intros a C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(YfAF low s t _ M A Run I)).
destruct Own as(l&data&count&c&L88& (V0&V8&V16) &Sl&Lp&Pos&Fit&Span&Disj).
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf8T s t ev entry l data cursor count c rv M Hp Lim ltac:(change(w2n Yz)with scratchStart;exact Sl)Pos Fit Span
ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log L88(conj V0(conj V8 V16))Run)as(Header&Count&End&Stored&Grew).
destruct(YfAL s t ev l cursor count c rv M E L88 V8 V16 Fit Size Hp Lim Run)as(stop&Hs&Gain).
intros l' d' c' A88 A0 A16 Cb.
assert(Ll:l'=l).
{ unfold Yj in A88;rewrite Keep in A88 by(left;reflexivity);change(Yj s ev 88=panSem.Word l')in A88;rewrite L88 in A88;injection A88 as<-;reflexivity. }
subst l'.
destruct Header as(H0&H8&H16).
rewrite H0 in A0;injection A0 as<-.
change(w2n Yz)with scratchStart in*.
destruct(count<?c)eqn:Room.
- assert(H16':Yj t l 16=panSem.Word(n2w c))by exact H16;rewrite H16' in A16.
assert(Ec:(n2w c:word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c'.
destruct(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))as(Sc&Hc);split;[exact Sc|].
intros Low i Ri;destruct(Hc Low i Ri)as(Al&Cl);exact(conj(Mono _ Al)(Tr _ Cl)).
- assert(H16':Yj t l 16=panSem.Word(n2w(2*c)))by exact H16;rewrite H16' in A16.
specialize(Grew eq_refl);change(w2n Yz)with scratchStart in Grew.
assert(Ec:(n2w(2*c):word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c'.
split;[intros Bad;lia|intros _ i Ri].
split.
+exists stop;split;[exact Hs|split;[lia|change(w2n Yz)with scratchStart;lia]].
+apply Tr;apply(YfAM s tab keys nodes ord cap size stride ev cursor _ R Order Hp);rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbA6.
Module QoS.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QaS QmI QZb Q3O QEM QAT QyQ Q0k Qby.
Import Q4l Q2k QYV QLN QT5 QDA Qzg QLO QaP Qf7 Qae.
Import Qs5 Q2l QiJ QbO Qbl.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma YlG root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r/\YH p.
Proof.
intros N;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E.
induction N as[ev0 root Frame Gap|root stack parent prev tail0 child rec0 Old IH Frame Below Gap];intros ev rec tail E;injection E as E1 E2 E3;subst;[intros p r[]|].
pose proof(YaN _ _ _ Old)as((Fp&Pg&_) &_).
intros p r[Eq|In];[injection Eq as<- <-;split;[exact Below|exact Fp]|].
destruct(IH parent prev tail0 eq_refl p r In)as(Hi&Fr);split;[lia|exact Fr].
Qed.
 
End QoS.
Module QfQ.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QZb Q3O QyQ Q0k Qby.
Import Q4l Q2k QLN QT5 QLO QaP Qf7.
Import Qs5 QiJ QbA2 QYV QDA QEM Qzg QbH Qdk QaS Qf4 Qip.
Import QbA5 QXR Q7A QAT QzS QmI.
Import QN QT QU Qak QY QaY QaG QaL Qa5 QjU QsU QLv Qay QQ Qaw QaC QPN Qae Qad QZ Qa2 Qd6 QaI Qas.
Import QG1 Qb9l Qlk QbA6 QoS QbO Q2l.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Ycu {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,Yj s p 136=panSem.Word tab/\YmV s tab keys nodes ord cap size stride/\
YrW tab keys nodes ord p stride cap/\YiY s p(YxY s tab p) /\
w2n r+104<=w2n ord/\(forall l,Yj s p 88=panSem.Word l ->w2n tab+88<=w2n l) /\YfAI s p tab stride.
Lemma YeM {F}(s:state 64 F)p r:Ycu s p r ->YBU s p r.
Proof. intros(tab&keys&nodes&ord&cap&size&stride&A&B&C&D&E&G&_);exists tab,keys,nodes,ord,cap,size,stride;auto 8. Qed.
Lemma YfAO {F}(s t:state 64 F)tab stride a:
(forall i,i<88 ->Yj t tab i=Yj s tab i) ->YNI s tab stride a ->YNI t tab stride a.
Proof. intros Hdr C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). Qed.
Theorem Yns {F}(s t:state 64 F)p r:Ycu s p r ->memaddrs t=memaddrs s ->
(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,Yed s p a ->memory t a=memory s a) ->Ycu t p r.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order& (l&data&count&c&P88& (V0&V8&V16) &Rest) &Rb&Lh&Clear)Dom Mono Keep.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,YxY s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YQt s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i)by(intros i I;unfold Yj;apply Bd;left;rewrite Yq by lia;lia).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Del;left;reflexivity).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YUN s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split]]]].
- exists l,data,count,c;split;[rewrite K88;exact P88|].
split;[unfold Yfg;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl&Lp&Pos&Fit&Span&Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(YfA3 s t tab p Room Bd x));exact Px|exact Wx].
- intros l' L;rewrite K88 in L;exact(Lh l' L).
- intros l' d' c' A88 A0 A16 Cb;rewrite K88,P88 in A88;injection A88 as<-.
rewrite Hd in A0,A16 by(cbn;auto).
destruct(Clear l d' c' P88 A0 A16 Cb)as(Sc&Hc);split;[exact Sc|].
intros Lo i Ri;destruct(Hc Lo i Ri)as(Al&Cl);exact(conj(Mono _ Al)(YfAO s t tab stride _ Hdr Cl)).
Qed.
 
Theorem YfAP {F}(s t:state 64 F)ev rec entry cursor rv:Ycu s ev rec ->mapped s ->YH ev ->Yo s cursor ->w2n cursor<=w2n Yz ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Ycu t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Clear)M Fr Hp Lim E Log Run.
pose proof(YfAN s t ev tab keys nodes ord cap size stride entry cursor rv P136 R Order Own Clear M Fr Hp Lim E Log Run)as ClearT.
set(P:=YxY s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y5m s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf9y s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(YfAF low s t _ M A Run I)).
assert(Bd:forall a,YQt s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YUN s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split;[|exact ClearT]]]]].
- apply(YfAG t ev P);[|exact Own'].
intros a A;exact(proj1(YfA3 s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yj in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
Theorem YfAQ {F}(s t:state 64 F)ev rec b value ret:Ycu s ev rec ->mapped s ->YH ev ->Ya s(strlit "t")(Yaa(memory s)ev 136) ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ycu t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Clear)M Fr T K V Run.
assert(Tt:Ya s(strlit "t")tab)by(unfold Yaa in T;change(theWord(Yj s ev 136))with(Yaa(memory s)ev 136)in T;unfold Yaa in T;change(memory s(ev+n2w 136)%w)with(Yj s ev 136)in T;rewrite P136 in T;exact T).
destruct(YfAK s t ev tab keys nodes ord cap size stride b value ret P136 R Order Own Lh Clear M Fr Tt K V Run)as(P' &R' &Own' &Lh' &Clear').
exists tab,keys,nodes,ord,cap,size,stride;auto 8.
Qed.
 
Local Transparent Yh.
Theorem YfAR input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yi guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y8 t ->Ybh t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YdT child/\
(w2n child<=scratchEnd ->Ycu t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yh)by(change(code s0=Yh);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YP _ _ Code _ _ At)|rewrite(YbD _ _ _ _ At);exact(YR _ _ _ D)]).
assert(Prev:Yqo s)by(apply(Yez input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(Yez input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(YfAA input ctxt s0 k s t kind msg ret D At Kind Msg Run Arena Empty)as(child&rec& -> &Cur&Cells&Pk).
destruct(Yf9m s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
destruct(YcNK s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
destruct Below as(sp' &Fp' &Sp' &Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as<-.
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi;destruct(Pk Hi)as(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh).
rewrite P136 in L136;injection L136 as<-.
exists tab,keys,nodes,ord,cap,size,stride;split;[exact P136|split;[exact R|split;[exact Order|split;[exact Own|split;[exact Rb|split;[exact Lh|]]]]]].
intros l2 d2 c2 A88 A0 A16 Cb;rewrite G88 in A88;injection A88 as<-;rewrite G0 in A0;injection A0 as<-.
split;[intros _;exact Ord|intros Bad;lia].
Qed.
 
Definition YyC {F}(s:state 64 F)(tail:list(word 64*word 64)):=forall p r,List.In(p,r)tail ->Ycu s p r.
Theorem YfAS {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Yo s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r a,List.In(p,r)tail ->Yed s p a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YyC t tail.
Proof.
intros N Pk Hp Dom Mono High Heap p r In.
destruct(YlG _ _ _ _ _ N p r In)as(Above&Fr).
apply(Yns s t p r(Pk p r In)Dom Mono).
intros a A;destruct(YfAC s p r hp(YeM s p r(Pk p r In))Hp Fr a A)as[H|H].
- exact(Heap p r a In A H).
- apply High;lia.
Qed.
 
Lemma YfAT {F}(s:state 64 F)ev rec tail:Ycu s ev rec ->YyC s tail ->YyC s((ev,rec)::tail).
Proof. intros A T p r[E|In];[injection E as<- <-;exact A|exact(T p r In)]. Qed.
End QfQ.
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
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QZb Q3O QyQ Q0k Qby.
Import Q4l Q2k QLN QT5 QLO QaP Qf7.
Import Qs5 QiJ QbA2 QYV QDA QEM Qzg QbH Qdk QaS Qf4 Qip.
Import QbA5 QXR Q7A QAT QzS QmI.
Import QN QT QU Qak QY QaY QaG QaL Qa5 QjU QsU QLv Qay QQ Qaw QaC QPN Qae Qad QZ Qa2 Qd6 QaI Qas.
Import QG1 Qb9l Qlk QbA6 QoS QbO Q2l.
Import QfQ Qaq.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yev {F}(s:state 64 F)(p b:word 64)(len:N):=exists tab keys nodes ord cap,Yj s p 136=panSem.Word tab/\Yj s tab 32=panSem.Word keys/\Yj s tab 40=panSem.Word nodes/\
Yj s tab 48=panSem.Word ord/\Yj s tab 80=panSem.Word(n2w cap) /\cap<134217728/\w2n nodes<scratchStart/\
b=keys/\w2n keys+len=w2n ord+(cap+1)*8.
 
Theorem YJH {F}(s:state 64 F)p r hp a:YBU s p r ->YH p ->Yo s hp ->Yed s p a ->w2n a+8<=w2n hp ->exists b len,Yev s p b len/\YB b len a.
Proof.
intros(tab&ok&on&oo&oc&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A Below.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof R as(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Order as(S1&S2&S3&S4&S5).
pose proof(ready_heap s tab ok on oo oc size stride R)as(h&Hh&HhLim).
unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
change(w2n Yz)with scratchStart in*.
pose proof(w2n_lt p)as Pb.
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|[Hdr|(ns&c&Small&V&C&Lo&Up)]]].
+exfalso;assert(w2n(p+n2w 88)%w=w2n p+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia);lia.
+exfalso;assert(w2n(p+n2w 136)%w=w2n p+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia);lia.
+exfalso;lia.
+pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(proj2 Ns)in V;injection V as<-;subst c.
destruct Place as[(Ek&En&Eo&Ec&_&_)|(Sk&KE&NO&h2&H2&Bound&_)].
*exfalso;subst;lia.
*unfold Yo in Hp;rewrite Hp in H2;injection H2 as<-.
exists keys,(w2n ord+(cap+1)*8-w2n keys);split.
-- exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[lia|split;[reflexivity|lia]]]]]]]].
-- unfold YB;lia.
- exfalso;destruct Own as(l' &data&count&c&L' &_&Sl&Lp&_).
rewrite L in L';injection L' as<-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Theorem YfAU {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Yo s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->memory t a=memory s a) ->YyC t tail.
Proof.
intros N Pk Hp Dom Mono High Seg.
apply(YfAS s t root stack ev rec tail hp N Pk Hp Dom Mono High).
intros p r a In A Below.
destruct(YlG _ _ _ _ _ N p r In)as(_&Fr).
destruct(YJH s p r hp a(YeM s p r(Pk p r In))Fr Hp A Below)as(b&len&Rs&Cw).
exact(Seg p r b len In Rs a Cw).
Qed.
End Qkk.
Module QbA7.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ Q3f QAT QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ.
Import Parameters.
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
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qap QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD QYE QbH Qaw QaC.
Import Qa2 ProtectedGlobal QYT Q1I Qno QT5 QTt.
Import QJ2 QLs QyQ QZb QAT.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QZb Q3O QyQ Q0k Qby.
Import Q4l Q2k QLN QT5 QLO QaP Qf7.
Import Qs5 QiJ QbA2 QYV QDA QEM Qzg QbH Qdk QaS Qf4 Qip.
Import QbA5 QAT QzS QmI.
Import QN QT QU Qak QY QaY QaG QaL Qa5 QjU QsU QLv Qay QQ Qaw QaC QPN Qae Qad QZ Qa2.
Import QG1 Qb9l Qlk QbA6 QoS QbO Q2l.
Import QfQ Qaq Qoy Qas Qh3 Qfp.
Import QWw QnQ Qb9z QXR Qd6 Qbd QaA QacU Qa9 QaW QaR QaI.
Import Qkk Q7A Qbh.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem YfAV {F}(s:state 64 F)(bs tx msg fence first hp:word 64)rows owns(p tab ok on oo:word 64)oc size stride:Yc1 s hp owns rows ->Yo s hp ->w2n hp<=w2n Yz ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n hp ->Yj s p 136=panSem.Word tab ->YmV s tab ok on oo oc size stride ->YrW tab ok on oo p stride oc ->
(forall b len,Yev s p b len ->owns b len/\w2n msg+176<=w2n b) ->forall a,Yh8 bs tx msg rows a ->YaJ(w2n a+8)(globals s) /\YNI s tab stride a.
Proof.
intros Gr Hp Lim B1 B2 B3 B4 B5 P136 R Order Res a A.
assert(Below:w2n a+8<=w2n hp).
{ destruct A as[Bc|[Tc|[Mc|(r&b&len&I&Seg&W)]]];unfold YB in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Limit);lia. }
split;[exists hp;split;[exact Hp|split;[lia|exact Lim]]|].
change(w2n Yz)with scratchStart in Lim.
apply(Yf9V s tab ok on oo oc size stride p a R Order ltac:(lia)).
intros ns N40 Low k n o c K N O C Small.
pose proof R as(keys&nodes&ord&pos&next&root&tag&cap& (O0&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O;rewrite V80 in C.
injection K as<-;injection N as<-;injection O as<-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
rewrite(proj2 Ns)in N40;injection N40 as<-.
destruct Place as[(Ek&En&Eo&Ec&Hl&_)|(Sk&KE&NO&h&H&Bound&_)].
- exfalso;change(w2n Yz)with scratchStart in Hl;lia.
- assert(Seg0:Yev s p keys(w2n ord+(cap+1)*8-w2n keys)).
{ exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[exact Low|split;[reflexivity|lia]]]]]]]]. }
destruct(Res _ _ Seg0)as(Own&Mlow).
destruct A as[Bc|[Tc|[Mc|(r&b&len&I&Seg&W)]]];unfold YB in*;unfold Yth.
+lia.
+lia.
+lia.
+pose proof(proj2(proj1 Gr r I)keys _ b len Own Seg)as Ap;unfold YV in Ap;lia.
Qed.
 
End QbA7.
Module QbA8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaI Qbh QaR Qas Qaq Qa3 Qd6 Qa9 Qbd Qbq QcK Qdc QaW Qae Qad QaQ QaH QbA QbP.
Open Scope N_scope.
Theorem Y6k {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) ->Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first after.
Proof.
intros Cover(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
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
*split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:Yc1 s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready&Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide d size Segment)as(_&_&End).
unfold YV;right;lia. }
apply(YkI s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QbA8.
Module QbA9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaI Qbh QaR Qas Qaq Qa3 Qd6 Qa9 Qbd Qbq QcK Qdc QaW Qae Qad QaQ QaH QbA QbP.
Open Scope N_scope.
Import QbA8 Qbd QaA QacU Qa9 QaW QaR QaI Qd6.
 
Theorem YfAW {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) ->Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first after.
Proof.
intros Cover(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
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
*split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:Yc1 s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready&Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide d size Segment)as(_&_&End).
unfold YV;right;lia. }
apply(YkI s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QbA9.
Module QbAA.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem YfAX {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret hp:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Yo s hp ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i) \/exists ns os stop cap,2<=cap/\cap<134217728/\Yj s tab 80=panSem.Word(n2w cap) /\Yf7Y t tab hp ns os stop cap stride/\
Yj t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M Hp T K V Run.
destruct(Yf7k cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall pos' next' root' live' tag',Yf7H t tab keys nodes ord pos' next' root' size stride cap live' tag' ->forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i).
{ intros pos' next' root' live' tag' Post' i I.
destruct Post as(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_).
destruct Post' as(_&Head' & (_&_&_&_&_&_&_&_&Ks' &Ns' &_&Os') &_).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- rewrite(proj2 Ks),(proj2 Ks');reflexivity.
- rewrite(proj2 Ns),(proj2 Ns');reflexivity.
- rewrite(proj2 Os),(proj2 Os');reflexivity.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf7P s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &_)).
left;exact(Same _ _ _ _ _ Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
pose proof Post as(O&Head&Lay&Rs).
destruct Floor as(h&Hpg&Lo&Up).
unfold Yo in Hp;rewrite Hp in Hpg;injection Hpg as<-.
assert(PlaceX:(w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hp in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf7f s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hp Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Post'|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+left;exact(Same _ _ _ _ _ Post').
+right;exists ns,os,hp',cap;split;[exact C2|split;[exact Cb|]];split;[exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Arr|]].
destruct Post' as(_&Head' &_).
exact(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.
Import QbA7 QbA9 QnQ Qkk Qbd QaA QacU Qa9 QaW QaR QaI Qd6 QzS.
 
Theorem YfAY {F}(s t:state 64 F)bs tx msg fence first owns p tab keys nodes ord cap size stride b value ret:Y7 s bs tx msg fence first owns ->YH p ->Yj s p 136=panSem.Word tab ->YmV s tab keys nodes ord cap size stride ->YrW tab keys nodes ord p stride cap ->
(forall b len,Yev s p b len ->owns b len/\w2n msg+176<=w2n b) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let after:=fun b len=>owns b len \/Yev t p b len in
Y7 t bs tx msg fence first after/\
(forall b len,Yev t p b len ->after b len/\w2n msg+176<=w2n b).
Proof.
intros Rt Fr P136 R Order Res M T K V Run after.
pose proof Rt as(hp&_&_&_&H&Ah&Hi&B1&B2&B3&B4&B5&_).
destruct(YoX s t hp ret M H Ah Hi Run)as(G&stop&Hs&As&Span).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
assert(K136:Yj t p 136=Yj s p 136).
{ unfold Yj;apply(Yf7n s t tab keys nodes ord b _ cap size stride value ret R M T K V Run).
- change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YFl,Yth;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;right;lia. }
pose proof(YfAX s t tab keys nodes ord b cap size stride value ret hp R M H T K V Run)as Cls.
assert(Cover:(forall b len,Yev t p b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) /\
(forall b len,Yev t p b len ->w2n msg+176<=w2n b)).
{ split;intros b0 len(tab' &k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len);rewrite K136,P136 in Q136;injection Q136 as<-;
(destruct Cls as[Same|(ns&os&st&c0&C2&Cb0&C80s&Arr&C80t)];
[assert(Rs:Yev s p k len)by(exists tab,k,n,o,c;rewrite<-!Same by(cbn;auto);auto 12);destruct(Res _ _ Rs)as(Ow&Ml)|]).
- left;exact Ow.
- destruct Arr as(A32&A40&A48&L1&L2&L3&L4&_&_&_&Hst).
change(Yj t tab 32=panSem.Word hp)in A32;change(Yj t tab 48=panSem.Word os)in A48.
rewrite K32 in A32;injection A32 as ->;rewrite O48 in A48;injection A48 as ->.
rewrite C80 in C80t;assert(Ec:(n2w(2*c0):word 64)=n2w c)by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
unfold Yo in Hst,Hs;rewrite Hs in Hst;injection Hst as<-.
right;lia.
- exact Ml.
- destruct Arr as(A32&_).
change(Yj t tab 32=panSem.Word hp)in A32;rewrite K32 in A32;injection A32 as ->;lia. }
destruct Cover as(Cover&Msg).
split.
- apply(YfAW s t bs tx msg fence first hp stop owns after);
[intros b0 len[Old|New];[now left|exact(Cover b0 len New)]|exact Rt|exact H|exact Hs|exact As|exact Span|exact(G(strlit "bs")(or_introl eq_refl))|exact(G(strlit "ts")(or_intror(or_introl eq_refl)))
|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
intros o f w Bo Fo Wo Gr a A.
destruct(YfAV s bs tx msg fence first hp _ owns p tab keys nodes ord cap size stride Gr H Hi B1 B2 B3 B4 B5 P136 R Order Res a A)as(Al&Cl).
exact(Yf9P s t tab keys nodes ord b a cap size stride value ret R M T K V Run Al Cl).
- intros b0 len S;split;[right;exact S|exact(Msg b0 len S)].
Qed.
End QbAA.
Module QOd.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z.
Import Q7A Q2j QbAA Qkk QfQ QiJ QoS QbO Qaq Qip QzS.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma YHd {F}(s:state 64 F)p r b len a:YBU s p r ->Yev s p b len ->YB b len a ->YaJ(w2n a+8)(globals s).
Proof.
intros(tab&ok&on&oo&oc&size&stride&P136&R&Order&_)(tab' &k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len) (Lo&Hi).
rewrite P136 in Q136;injection Q136 as<-.
destruct R as(keys&nodes&ord&pos&next&root&tag&cap& (O0&Head&Lay&Rs) &_&_&_&_&_&_&Cb' &_&_&_&_&_&_&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ns)in N40;injection N40 as<-;rewrite(proj2 Os)in O48;injection O48 as<-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C80;injection C80 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
destruct Place as[(_&_&_&_&Hl&_)|(_&_&_&h&H&Bound&Top)].
- exfalso;change(w2n Yz)with scratchStart in Hl;lia.
- exists h;split;[exact H|split;[lia|exact Top]].
Qed.
 
Theorem YfAZ {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret hp:nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Yo s hp ->YmV s tab keys nodes ord cap size stride ->YrW tab keys nodes ord ev stride cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->YNI s tab stride a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YyC t tail.
Proof.
intros N Pk Hp R Order M T K V Sep Run.
destruct(Yf7m s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(_&Dom).
pose proof Order as(O1&O2&O3&O4&O5).
apply(YfAU s t root stack ev rec tail hp N Pk Hp Dom).
- intros low A;exact(YGG low s t _ M A Run I).
- intros a A;apply(Yf7n s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
+destruct(YaN _ _ _ N)as((Fe&_) &_);pose proof Fe as(Pf&_);change(w2n Yz)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
+unfold YFl,Yth;repeat split;right;lia.
- intros p r b0 len In Rs a Cw.
exact(Yf9P s t tab keys nodes ord b a cap size stride value ret R M T K V Run(YHd s p r b0 len a(YeM s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.
 
Theorem YfAa {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret:nested_frames root stack((ev,rec)::tail) ->YyC s tail ->YmV s tab keys nodes ord cap size stride ->YrW tab keys nodes ord ev stride cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->YNI s tab stride a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall p r b0 len,List.In(p,r)tail ->Yev t p b0 len ->forall a,YB b0 len a ->YNI t tab stride a.
Proof.
intros N Pk R Order M T K V Sep Run p r b0 len In Rt a Cw.
pose proof Order as(O1&O2&O3&O4&O5).
destruct(YlG _ _ _ _ _ N p r In)as(Above&Fr).
pose proof(YeM s p r(Pk p r In))as(tab' &ok&on&oo&oc&size' &stride' &P136&R' &Order' &_&Rb&_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YaN _ _ _ N)as((Fe0&Gap0&_) &_).
assert(Keep:forall x,w2n ev+280<=w2n x ->w2n x<w2n p+280 ->memory t x=memory s x).
{ intros x A B;apply(Yf7n s t tab keys nodes ord b x cap size stride value ret R M T K V Run).
- destruct(YaN _ _ _ N)as((Fe&_) &_);pose proof Fe as(Pf&_);change(w2n Yz)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
- destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
unfold YFl,Yth;repeat split;right;lia. }
assert(Hdr:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yev s p b0 len).
{ destruct Rt as(tb&k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(Hdr 136 ltac:(lia)))in Q136;rewrite P136 in Q136;injection Q136 as<-.
rewrite(proj1(Hdr 32 ltac:(lia)))in K32;rewrite(proj1(Hdr 40 ltac:(lia)))in N40;rewrite(proj1(Hdr 48 ltac:(lia)))in O48;rewrite(proj1(Hdr 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf9T s t tab keys nodes ord b a cap size stride value ret R M T K V Run(YHd s p r b0 len a(YeM s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.
Import QkH QPf QXR QG1 Qby.
 
 
Theorem YfAb {F}(s t:state 64 F)ev rec tab rv:mapped s ->YH ev ->Ya s(strlit "dst")tab ->Yj s ev 136=panSem.Word tab ->Ycu s ev rec ->evaluate(Yi guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->Ycu t ev rec.
Proof.
intros M Fr Dst P136 Pk Run.
set(P:=fun st:state 64 F=>Ycu st ev rec/\Yj st ev 136=panSem.Word tab).
enough(H:P(Yl t))by exact(proj1 H).
refine(YbkP s P(proj1 M)_ t rv Run(conj Pk P136)).
intros entry finish v At Set_(Pe&Q136).
destruct(YbkV s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Tl:Ya entry(strlit "t")(Yaa(memory entry)ev 136)).
{ unfold Yaa;change(memory entry(ev+n2w 136)%w)with(Yj(Yl entry)ev 136);rewrite Q136;exact T. }
pose proof(YfAQ entry finish ev rec key(Word val)v Pe Me Fr Tl K V Set_)as Pf.
split;[exact Pf|].
destruct Pf as(tab' &_&_&_&_&_&_&P' &_).
destruct Pe as(tab0&k0&n0&o0&c0&z0&st0&P0&R0&O0&_).
change(Yj entry ev 136=panSem.Word tab)in Q136;change(Yj entry ev 136=panSem.Word tab0)in P0;rewrite Q136 in P0;injection P0 as E0;subst tab0.
destruct(Yf7m entry finish tab _ _ _ key _ _ _(Word val)v R0 Me T K V Set_)as(_&_).
pose proof O0 as(_&_&_&_&Top).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite(Yf7n entry finish tab _ _ _ key _ _ _ _(Word val)v R0 Me T K V Set_);[exact Q136| |].
- change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(L1&L2&L3&L4&L5);lia.
- unfold YFl,Yth;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(_&A1&A2&A3&A4);repeat split;right;lia.
Qed.
End QOd.
Module QwS.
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
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X.
Import Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z.
Import Q7A Q2j QbAA Qkk QfQ QiJ QoS QbO Qaq Qip QzS.
Import QOd QbV Qa8 Qs5 QDA QEM.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YfAc {F}(s:state 64 F)tab ok on oo oc size stride:YmV s tab ok on oo oc size stride ->Yj s tab 8=panSem.Word(n2w stride) /\stride<1048576.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&_) &_&_&_&_&_&_&_&Sb&_).
split;[exact(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))|exact Sb].
Qed.
 
Definition YfAd {F}(s:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall tab stride,Yj s ev 136=panSem.Word tab ->Yj s tab 8=panSem.Word(n2w stride) ->stride<1048576 ->forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->YNI s tab stride a.
Definition Yuh {F}(s:state 64 F)(ev rec:word 64)(tail:list(word 64*word 64)):=Ycu s ev rec/\YyC s tail/\YfAd s ev tail.
Lemma YfAe {F}(s:state 64 F)ev tail tab keys nodes ord cap size stride:YfAd s ev tail ->Yj s ev 136=panSem.Word tab ->YmV s tab keys nodes ord cap size stride ->forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->YNI s tab stride a.
Proof. intros Sep P136 R;destruct(YfAc s tab keys nodes ord cap size stride R)as(S8&Sb);exact(Sep tab stride P136 S8 Sb). Qed.
 
Theorem YfAf {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->Yo s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,w2n rec+104<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev s p b len ->forall a,YB b len a ->memory t a=memory s a) ->Yuh t ev rec tail.
Proof.
intros N(Act&Tl&Sep)Hp Dom Mono High Seg.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
split;[|split].
- apply(Yns s t ev rec Act Dom Mono).
intros a A;destruct(YfAC s ev rec hp(YeM s ev rec Act)Hp Fe a A)as[H|H].
+destruct(YJH s ev rec hp a(YeM s ev rec Act)Fe Hp A H)as(b&len&Rs&Cw).
exact(Seg ev rec b len(or_introl eq_refl)Rs a Cw).
+exact(High a H).
- apply(YfAU s t root stack ev rec tail hp N Tl Hp Dom Mono).
+intros a A;apply High;lia.
+intros p r b len In;exact(Seg p r b len(or_intror In)).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(YlG _ _ _ _ _ N p r In)as(Above&Fr).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i)by(intros i I;unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(YeM s p r(Tl p r In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yev s p b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YfAO s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.
 
Theorem YSD {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->Yo s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,Yed s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->memory t a=memory s a) ->Yuh t ev rec tail.
Proof.
intros N(Act&Tl&Sep)Hp Dom Mono Own High Seg.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
split;[exact(Yns s t ev rec Act Dom Mono Own)|split].
- exact(YfAU s t root stack ev rec tail hp N Tl Hp Dom Mono High Seg).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(YlG _ _ _ _ _ N p r In)as(Above&Fr).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply Own;left;exists tab0;split;[exact P136|right;left;reflexivity]).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i I;unfold Yj;apply Own;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Hdr in T8 by lia.
pose proof(YeM s p r(Tl p r In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yev s p b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YfAO s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.
Import QDA QG1 QiJ.
 
Theorem YRQ {F}(s:state 64 F)(ev rec base:word 64)cap(hp:word 64):YBU s ev rec ->YH ev ->Yo s hp ->scratchStart<=w2n base ->w2n base+32*cap<=w2n ev ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*cap<=w2n rec+104 ->forall a,Yed s ev a ->w2n a+8<=w2n base \/w2n base+32*cap<=w2n a.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp Lo Hi Place a A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
pose proof(Lh l L88)as Tl.
assert(Pl:w2n l+24<=w2n base \/w2n base+32*cap<=w2n rec+104)by(destruct Place as[P|P];[left;exact(P l L88)|right;exact P]).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yz)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y5m s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H].
+left;lia.
+destruct(YfAB s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- rewrite L88 in L';injection L' as<-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Import QHF QdH Qb0 Qce QdZ Qqn.
 
Theorem YfAg {F}(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->Yo s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yaz s ev rec ->
(forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yi guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yuh t ev rec tail.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye2e s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(YSD s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaJ in*;rewrite G;exact A.
- intros a A;apply Keep;unfold YlI.
destruct(YRQ s ev rec b(w2n c)hp(YeM s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold YlI;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold YlI.
destruct(YHd s p r b0 len a(YeM s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yz)with scratchStart in Hi2;left;lia.
Qed.
End QwS.
Module QbAB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0L Qaw QTt QaG QaL QnO Qak QQ Qa5 Qap QZ QZb QT5 QbD Q2f Q2Z QQp QOV Qa2 QYT QbY Q0k Qf7 Qby.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 Qa5q Qa5s.
Import QQ Qa64 QbD QTt QaAX QaAZ QaAa Qa5t Q3O QaAb.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Theorem YfAh {F}(s t:state 64 F)fp sp e msg rv:mapped s ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->exists l,Yj t e 88=panSem.Word l/\w2n l+24<=w2n sp.
Proof.
intros M Fp Sp Ord Ceiling Ev Mg Room Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcN4 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(YcO _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l/\Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs&Mge).
destruct(YbK entry u _(Var Local(strlit "logs"))_ _(Ybe entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybl _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Store(YQ _ _ _ _ Call M))).
exists l;split;[|lia].
change(memory last(e+n2w 88)%w=panSem.Word l);rewrite(proj2(YcNB u last fp data e(e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)).
exact Pub.
Qed.
 
Theorem YfAi {F}(s t:state 64 F)e msg fp sp ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->evaluate(Y0V,s)=(Some(panSem.Return ret),t) ->exists l,Yj t e 88=panSem.Word l/\w2n l+24<=w2n sp.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybe s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbUv entry z len rv Map eq_refl Call)as Fit.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YQ _ _ _ _ Put(YQ _ _ _ _ Call Map:mapped next))).
assert(Fu:FLOOKUP(globals u)YAv=Some(ValWord fp)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact Fp. }
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord bm)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YfAh u last fp bm e msg ret MapU Fu Su Low ltac:(lia)Eu Mu Room End)as(l&Pl&Hl).
exists l;split;[exact Pl|lia].
Qed.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa63 Qa65 QbD Qa66 Qa5n Qa5m QaAb QaAX QaAc QaAY.
 
Theorem YfAj {F} (s t:state 64 F)e msg sm fm ret:mapped s ->Ybh s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->aligned 3 e ->w2n e+280<=dimword 64 ->evaluate(YaMb,s)=(Some(panSem.Return ret),t) ->exists base,w2n base+1024<=w2n e/\child_arena t base/\Yj t e 8=panSem.Word base/\Yj t e 16=panSem.Word(n2w 0) /\Yj t e 232=panSem.Word(n2w 32) /\Yj t e 128=panSem.Word(n2w 0) /\
exists l,Yj t e 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(Yqx _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y48 s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzS in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YyZ(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yqi(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\
Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YcO _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybl _ _ _ _ Put)as[Lx Gx].
destruct(YbK entry x _(local_arg "stack_mark")_ sm(Ybe _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcO _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybl _ _ _ _ Put8)as(Ly&Gy).
destruct(YbK x y _(local_arg "stk")_ stack(Ybe _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcO _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybl _ _ _ _ Put232)as(Lw&Gw).
destruct(YbK y w _(panLang.Const(n2w 32))_(n2w 32) (Ybe _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yh).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(YawL _ _ _ _ Tail(YQ _ _ _ _ E Map))).
destruct(YbUo _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)as(u&last&R208&R224&Keep&MapU&Eu&Mu& (q&sp&Gu&Spw&Order) &Out& -> &End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as(f&p&Fp&Sp&Ord&Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as<-;injection Low as<-;specialize(Cap Ord);change(w2n stack+1024<=w2n p)in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as(oldfp&oldsp&Gfp&Gsp&Ordered&Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as<-;rewrite Gz,Gfp in Low;injection Low as<-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as<-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:Ybh u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
destruct Au as(lowF&hiF&Fptr&Sptr&Ord&Bound).
assert(W16:Yj w e 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yj w e 128=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YbUx _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
destruct(YfAi u last e msg lowF stack ret(MapU Mw)Eu Mu Fptr Sptr Ord Bound Bounds End)as(l&L88&Lb).
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yj last e 8=panSem.Word stack/\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0) /\
exists l,Yj last e 88=panSem.Word l/\w2n l+24<=w2n stack).
cut(Yj last e 8=panSem.Word stack/\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0));
[intros(A1&A2&A3&A4);exact(conj A1(conj A2(conj A3(conj A4(ex_intro _ l(conj L88 Lb))))))|].
rewrite !K,!Keep by(unfold YbUm;auto).
repeat split;[unfold Yj;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa67 QbD QaAc QbY QW2.
 
Theorem YfAk {F} (s t:state 64 F)msg ret:mapped s ->Ybh s ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child/\w2n child+280<=dimword 64/\w2n fp<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child/\child_arena t base/\Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0) /\
exists l,Yj t child 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;destruct(YbUz _ _ _ _ _ _ _ _ SM Look M)as(Gu&Cu&Smark).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m' &v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YbUz mid _ _ _ _ _ _ _ FM Look' M')as(Gv&Cv&Fmark).
destruct(Ybb _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzS in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyZ(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp&fp&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as<-;injection Smark as<-.
set(e:=Yqi(n2w 280)sp)in*;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(YYH _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
assert(Ma:mapped entry)by(exact(YawL _ _ _ _ Rest(YQ _ _ _ _ E Map))).
assert(Em:Ybh entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:YdT e).
{ apply YkQ.
- exact(YbPY _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbPY _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(YfAj entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base&Limit&FinalArena&Slot&Height&Cap&Output&Logs).
pose proof(proj1 Cells)as End;exists fp,sp,e,base.
cut(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord e/\w2n e+280<=dimword 64/\w2n fp<=w2n e/\(w2n fp<=w2n sp ->w2n e+280<=w2n sp) /\
w2n base+1024<=w2n e/\child_arena last'' base/\Yj last'' e 8=panSem.Word base/\Yj last'' e 16=panSem.Word(n2w 0) /\Yj last'' e 232=panSem.Word(n2w 32) /\Yj last'' e 128=panSem.Word(n2w 0));
[intros(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10(conj A11(conj A12 Logs))))))))))))|].
repeat split;assumption||reflexivity.
Qed.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa67 QbD QnO Qgp QYC Qa2 Qa68 QcZ QW2 QaAd Qx9.
 
Theorem YfAl {F} (s t:state 64 F)parent kind msg ret:mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec base l,ret=ValWord child/\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n base/\
w2n base+1024<=w2n child/\Yj t child 8=panSem.Word base/\Yj t child 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Ev Cont K Msg E.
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
destruct(YfAk entry u msg val Map Empty eq_refl New)as(fp&sp&child&base&Fp&Sp& -> &Room&Low&Gap&Size&Arena&Base&Height&Cap&Output& (l&L88&Lb)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base/\child_arena z ptr) /\ (forall a,w2n base<=w2n a ->memory z a=memory u a)).
{ apply(YbV1 v z child parent kind msg base ret Cv Arena(YaXa _ _ _ _(Cont:Yqo entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Below&NewArena) &Keep).
exists child,ptr,base,l;split;[exact Result|split;[exact Cur|split;[exact Below|split;[exact Size|split;[|split;[|exact Lb]]]]]].
- change(memory z(child+n2w 8)%w=panSem.Word base);rewrite Keep;[exact Base|rewrite Yq by lia;lia].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact L88|rewrite Yq by lia;lia].
Qed.
End QbAB.
Module QSf.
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
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV Qkz QkM QY Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qx9 QW2 QcZ QdH Qau Qk5 QZ Qah Qgk QV5 QIT QGE QBq QpL QPz QJw QaG QaL Qbl QcY QdZ Qxb Qo1 Qqn Qka Qqe Qad6 QmH Qae9 QSC Qrk QAF.
Import QSJ.
 
Definition YCH {F}(s:state 64 F)(ev rec l:word 64):=forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n l+24<=w2n base \/w2n base+32*w2n cap<=w2n rec+104.
Lemma YfAm {F}(s t:state 64 F)child rec l r:mapped s ->YH child ->YF s child ->Ygu s child ->Yuw s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->YCH s child rec l ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->YCH t child rec l.
Proof.
intros M Fc Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)
(base' &cap' &top' &B' &C' &Hi' &Below&Apart)Width Place Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(YdhB s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
intros b c Bb Cc;rewrite Bt in Bb;injection Bb as<-;rewrite Ct in Cc;injection Cc as<-;exact(Place base cap B C).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdDH s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(Yzg cap):word 64)=Yzg cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yzg;change(dimword 64)with 18446744073709551616;lia]).
intros b c Bb Cc;rewrite Bn in Bb;injection Bb as<-;rewrite Cn in Cc;injection Cc as<-;rewrite Sz;right;lia.
*destruct(YbUa s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YPr s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite(f_equal fst Eq:memory t=memory s)in Bb,Cc;exact(Place b c Bb Cc).
Qed.
Import QbAB.
Theorem YfAn {F} (s t:state 64 F)parent kind msg ret:mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec l,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
Yj t child 88=panSem.Word l/\YCH t child rec l.
Proof.
intros M Em Ev Cont K Msg E.
destruct(YfAl s t parent kind msg ret M Em Ev Cont K Msg E)as(child&rec&base&l&R&Cur&_&_&B8&L88&Lb).
exists child,rec,l;split;[exact R|split;[exact Cur|split;[exact L88|]]].
intros b c Bb Cc;rewrite B8 in Bb;injection Bb as<-;left;exact Lb.
Qed.
End QSf.
Module Q5S.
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
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QY Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qx9 QW2 QcZ Qau Qk5 QZ Qah QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF.
Import QSJ QSf QwS QOd Qkk QfQ QiJ QoS QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae Qad Qa2 QDA QG1 QdH Qb0 Qce QdZ Qqn Qgk QkM Qqe QaU.
Lemma YfAo {F}(s:state 64 F)ev rec hp a:YBU s ev rec ->YH ev ->Yo s hp ->Yed s ev a ->w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yz)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Below:forall a,w2n a<w2n ev ->forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
{ intros x X i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[]]]];lia);lia. }
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]].
+right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+destruct(Y5m s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(YfAB s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|].
right;split;[lia|apply Below;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;rewrite Li;split;[destruct I as[<-|[<-|[<-|[]]]];lia|apply Below;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
 
Import QeU QjV QaF.
 
Import Qgx Qd2 Qgq.
Lemma YfAp {F}(s:state 64 F)ev rec hp a:YBU s ev rec ->YH ev ->Yo s hp ->scratchStart<=w2n rec ->Yed s ev a ->YeF ev rec a.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp Rlow A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yz)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev)) ->YeF ev rec x).
{ intros x X;split;[intros i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);lia|intro E;subst x;rewrite R32 in X;lia]. }
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]].
+split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+apply Gen;destruct(Y5m s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(YfAB s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
apply Gen;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
 
Theorem YfAq {F}(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->Yo s hp ->mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->Yuh t ev rec tail.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(YnS s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->YeF ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(YSD s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(YfAp s ev rec hp a(YeM s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YHd s p q b len a(YeM s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb;lia.
Qed.
End Q5S.
Module QkJ.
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
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QmH QdV Qxb Qqn QVr QVA QSJ QVI QSC Qrk QAF QBe Qi1 Qjo QbO QpS Qa8 Qd5 Qbl.
Import QPz Qqy Qt2 Qqe QBq Qad6 QGE Qgk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yua {F}(s:state 64 F)(ev a:word 64):=forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a.
Definition YlY(ev rec a:word 64):=(w2n a+8<=scratchStart \/w2n rec+104<=w2n a) /\
forall i,List.In i[0;8;16;64;104;184;232] ->a<>(ev+n2w i)%w.
 
Lemma YCq {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlY ev rec a ->forall site f args,YcH f=true ->YN site f args ->YcF stmt s(fun x=>Y1o x ev rec/\Yua x ev a/\memory x a=value)site f args.
Proof.
intros M Fr Gap(Lev&Away)site f args Check Here x p ls rt o z At(Words&Ba&Old)Enter Body Good.
split;[exact(Ye1B stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
assert(Transfer:forall y:state 64 F,memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w ->memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w ->Yua y ev a).
{ intros y K8 K232 base cap B C;unfold Yj in B,C;rewrite K8 in B;rewrite K232 in C;exact(Ba base cap B C). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Ywq _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
assert(Keep:forall addr,(forall i,List.In i Y5U ->addr<>(ev+n2w i)%w) ->memory z addr=memory x addr).
{ intros addr Ap.
pose proof(YBO p en ev _ _ addr(proj1 Mx)Ex(Yy0 _ _ Globals)
(Ywq _ _ Calls)Foot Ap)as Safe.
exact(Yg3 p en addr(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body). }
split.
+apply Transfer;apply Keep;intros i I;apply Fd;[cbn;auto|cbn in I|-*;tauto|cbn;auto|cbn in I|-*;tauto].
+apply Keep;intros i I;apply Away;cbn in I|-*;tauto.
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QEh.YFi L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YCC en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp rv Ex Read Body)as(_&_&K).
split;[apply Transfer;apply K;[apply(Fd 8 ltac:(cbn;auto)16 ltac:(cbn;auto))|apply(Fd 232 ltac:(cbn;auto)16 ltac:(cbn;auto))]|apply K,Away;cbn;auto 8].
+pose proof(YO4 en z tag ex(proj1 Mx)Body)as Eq.
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
- apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hp&Lo&Floor&Ordered&Top).
destruct Bank as(base' &cap' &top' &B' &C' &Hp' &Below&Apart).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hp in Hp';injection Hp' as<-.
pose proof(Ba base cap B C)as Bb.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
*destruct(YdhB en z ev base sp cap fp top rv Mx Fr Ex B S C Room(proj2 Limit)Low Fit Hp Lo Floor Ordered Top Width Body)as(_&Bt&Ct).
pose proof(YYG en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
split.
-- intros b c Bz Cz;rewrite Bt in Bz;injection Bz as<-;rewrite Ct in Cz;injection Cz as<-;exact Bb.
-- apply Keep;[unfold YlI;lia|apply Away;cbn;auto].
*destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YdDH en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above&New).
pose proof(YdAU en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as Heap.
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
split.
++intros b c Bz Cz;rewrite Bn in Bz;injection Bz as<-;rewrite Cn in Cz;injection Cz as<-.
assert(Sz:w2n(n2w(Yzg cap):word 64)=Yzg cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yzg;change(dimword 64)with 18446744073709551616;lia]).
rewrite Sz;destruct Lev;lia.
++destruct Lev as[H|H];[exact(Heap a H)|apply Above;[lia|intros i I;apply Away;destruct I as[<-|[<-|[<-|[]]]];cbn;auto 8]].
-- destruct(YbUa en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] &_);discriminate Bad.
+change(tag=strlit "EvmErr")in Good;subst tag;destruct(YPr en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_&_&Eq).
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
Qed.
Theorem YfAr {F}stmt(s t:state 64 F)ev rec fuel r a:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y1o s ev rec ->Yua s ev a ->YlY ev rec a ->evaluate(stmt,s)=(r,t) ->YaX r ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Ba Cls Run Flow.
set(P:=fun x:state 64 F=>Y1o x ev rec/\Yua x ev a/\memory x a=memory s a).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Bx&Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(Yh7 x y ev rec Eq Stack)|split;[exact(Ydh9 x y ev rec Eq Bank)|exact(ProofBatch0067.QBe.Ye11 x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem]. }
exact(proj2(proj2(Yux stmt s P Transfer _(Yo1 stmt s P Transfer YcH(YCq stmt s ev rec a(memory s a)M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Ba eq_refl))Run Flow))).
Qed.
Import QwS Q5S QSf QfQ QiJ Qkk QOd Qs5 QbO QEL QoF Qdv Qki QDA QG1.
Lemma YfAs {F}(s:state 64 F)ev rec hp a:YBU s ev rec ->YH ev ->Yo s hp ->Yed s ev a ->w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\w2n a<w2n ev) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yz)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y5m s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(YfAB s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;left;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
 
Theorem YfAt {F}stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->Yo s hp ->Y1o s ev rec ->Yj s ev 88=panSem.Word l ->YCH s ev rec l ->evaluate(stmt,s)=(r,t) ->YaX r ->Yuh t ev rec tail.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Ytj stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->Yua s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YlY ev rec a ->Yua s ev a ->memory t a=memory s a)by(intros a K A;exact(YfAr stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YlY ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(YSD s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YQw YdAO YiF Yl2];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YRQ s ev rec base(w2n cap)hp(YeM s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YfAs s ev rec hp a(YeM s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YHd s p q b len a(YeM s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
 
Lemma Y3R {F} stmt(s:state 64 F)ev rec l:mapped s ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YcH f=true ->YN site f args ->YcF stmt s(fun x=>Y1o x ev rec/\YCH x ev rec l/\Yj x ev 88=panSem.Word l)site f args.
Proof.
intros M Fr Gap site f args Check Here x p ls rt o z At(Words&Pl&L88)Enter Body Good.
split;[exact(Ye1B stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
pose proof Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;88;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;destruct J as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !Off in E by lia;lia. }
assert(Transfer:forall y:state 64 F,(forall j,List.In j[8;88;232] ->memory y(ev+n2w j)%w=memory x(ev+n2w j)%w) ->YCH y ev rec l/\Yj y ev 88=panSem.Word l).
{ intros y K;split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite K in Bb,Cc by(cbn;auto);exact(Pl b c Bb Cc)|unfold Yj;rewrite K by(cbn;auto);exact L88]. }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Ywq _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
apply Transfer;intros j J.
pose proof(YBO p en ev _ _(ev+n2w j)%w(proj1 Mx)Ex(Yy0 _ _ Globals)
(Ywq _ _ Calls)Foot ltac:(intros i I;apply Fd;[exact J|cbn in I|-*;tauto]))as Safe.
exact(Yg3 p en _(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QEh.YFi L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YCC en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp rv Ex Read Body)as(_&_&K).
apply Transfer;intros j J;apply K;apply(Fd j J 16 ltac:(cbn;auto)).
+pose proof(f_equal fst(YO4 en z tag ex(proj1 Mx)Body):memory z=memory en)as Mem.
apply Transfer;intros j J;rewrite Mem;reflexivity.
- apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfAm en z ev rec l o Mx Fr Ex St Bank Width Pl Body Good)as Pz.
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hp&Lo&Floor&Ordered&Top).
split;[exact Pz|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
*pose proof(YYG en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
unfold Yj;rewrite Keep;[exact L88|unfold YlI;rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia].
*destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YdDH en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above&_).
unfold Yj;rewrite Above;[exact L88|rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Off in E by lia;lia].
-- destruct(YbUa en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] &_);discriminate Bad.
+change(tag=strlit "EvmErr")in Good;subst tag;destruct(YPr en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_&_&Eq).
unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);exact L88.
Qed.
Theorem YfAu {F}stmt(s t:state 64 F)ev rec l fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y1o s ev rec ->YCH s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(stmt,s)=(r,t) ->YaX r ->YCH t ev rec l/\Yj t ev 88=panSem.Word l.
Proof.
intros Check M Fr Gap Live Pl L88 Run Flow.
set(P:=fun x:state 64 F=>Y1o x ev rec/\YCH x ev rec l/\Yj x ev 88=panSem.Word l).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Px&Lx);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(Yh7 x y ev rec Eq Stack)|split;[exact(Ydh9 x y ev rec Eq Bank)|exact(ProofBatch0067.QBe.Ye11 x y Eq Record)]]|].
split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Px b c Bb Cc)|unfold Yj in*;now rewrite Mem]. }
exact(proj2(Yux stmt s P Transfer _(Yo1 stmt s P Transfer YcH(Y3R stmt s ev rec l M Fr Gap)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Pl L88))Run Flow)).
Qed.
End QkJ.
Module QbAC.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QoJ QgC Qax QcG Qco Qmd QbL Qfl QfE Qao QaS QJ Qaf QN QT Qad Qae.
Import QadR Qpz FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Import QAT QXR QzS QY Qak QZ.
 
Lemma YfAv {F}(s:state 64 F)tab ok on oo oc size stride a:YmV s tab ok on oo oc size stride ->
(forall keys ord cap,Yj s tab 32=panSem.Word keys ->Yj s tab 48=panSem.Word ord ->Yj s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->w2n keys<=w2n ord ->w2n a+8<=w2n keys \/w2n ord+(cap+1)*8<=w2n a) ->forall ns,Yj s tab 40=panSem.Word ns ->w2n ns<scratchStart ->YNI s tab stride a.
Proof.
intros R Apart ns N40 Heap keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
rewrite(proj2 Ns)in N40;injection N40 as<-.
change(w2n Yz)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&_)];[lia|].
destruct(Apart keys' ord' cap'(proj2 Ks)(proj2 Os)V80 Cb ltac:(nia))as[Lo|Hi'];unfold Yth;repeat split;lia.
Qed.
End QbAC.
Module QbAD.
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
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc Qkx QqJ Qei QGX QaZ QcY Qbl.
Import asm.
Import lemmas.
Import QQV Qact Qce QoF QOX.
Section SwapInvariantMem.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya5 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->evaluate(Yi guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma YfAw(s t:state 64 F)item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->P s ->evaluate(swap_call,s)=(r,t) ->YaX r ->P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yi guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yi guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YfAx(s t:state 64 F)item r:mapped s ->YH ev ->Ya s(strlit "item")item ->P s ->evaluate(Yi guestFn_op_swap,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhL _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya9(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycg x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya9(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YfAw x u item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(YfAw x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YfAy b(s t:state 64 F)r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdCe b Range)as L.
unfold QQV.routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCg(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCg;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yi guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCi b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCj b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YfAx en u _ result M Fr A(data s en eq_refl eq_refl Live)Body G)as Lu.
apply(data u t End);[|exact Lu].
rewrite(proj1(evaluate_invariants _ _ _ _ Run)).
exact(eq_sym(proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
End SwapInvariantMem.
End QbAD.
Module QPS.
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
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA QmH QdV Qxb Qqn QVr QVA QSJ QVI QSC Qrk QAF QBe Qi1 Qjo QpS Qa8 Qd5 Qbl.
Import QPz Qqe QBq Qad6 QGE Qgk.
Import QkJ QbAD QNR QHF QwS Q5S QSf QfQ QiJ QOd QG1 QbO Qb0 Qce QdZ QdH QaS Qae Qt2 Qqy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YRg {F}(x:state 64 F)ev rec tail:Yuh x ev rec tail ->exists hp,Yo x hp.
Proof.
intros((tab&keys&nodes&ord&cap&size&stride&_&R&_) &_).
destruct(ready_heap x tab keys nodes ord cap size stride R)as(hp&H&_);exists hp;exact H.
Qed.
Lemma YfAz {F}(x y:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->Yy y=Yy x ->memaddrs y=memaddrs x ->Yuh x ev rec tail ->Yuh y ev rec tail.
Proof.
intros N D A Px;destruct(YRg x ev rec tail Px)as(hp&Hp).
pose proof(f_equal fst D:memory y=memory x)as Mem;pose proof(f_equal snd D:globals y=globals x)as Gl.
apply(YfAf x y root stack ev rec tail hp N Px Hp A);[intros low L;unfold YaJ in*;rewrite Gl;exact L|intros;rewrite Mem;reflexivity|intros;rewrite Mem;reflexivity].
Qed.
 
Theorem YfB0 {F} b(s t:state 64 F)root stack ev rec tail l r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->Yaz s ev rec ->Yuh s ev rec tail ->YCH s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yaz t ev rec/\Yuh t ev rec tail/\YCH t ev rec l/\Yj t ev 88=panSem.Word l.
Proof.
intros Range O M N Live Ps Pl L88 Run Flow.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>Yaz x ev rec/\Yuh x ev rec tail/\YCH x ev rec l/\Yj x ev 88=panSem.Word l).
change(P t).
refine(YfAy ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A(Sx&Px&Plx&Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(Yep x y ev rec D Sx)|split;[exact(YfAz x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yj in*;rewrite Mem;exact Lx].
- intros x(Sx&_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx(Sx&Px&Plx&Lx)E Good.
destruct(YRg x ev rec tail Px)as(hp&Hp).
pose proof Sx as(St&Bk&R).
split;[exact(YZo stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(YfAt stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(YfAu stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj(Sx&Px&Plx&Lx)E.
destruct(YRg x ev rec tail Px)as(hp&Hp).
destruct(Ye2i x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye2e x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold YlI;rewrite Off by lia;lia).
split;[exact Sy|split].
+apply(YfAg x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1].
+split;[intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yj in*;rewrite Fk by lia;exact Lx].
- exact(conj Live(conj Ps(conj Pl L88))).
Qed.
Import Qfa Qe5 Qf5 Qgx Qd2 QaJ Qat QaE Qtm.
 
Theorem YfB1 {F}(s t:state 64 F)root stack ev rec tail l b:144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->Yaz s ev rec ->Yuh s ev rec tail ->YCH s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(YA,s)=(None,t) ->Yaz t ev rec/\Yuh t ev rec tail/\YCH t ev rec l/\Yj t ev 88=panSem.Word l.
Proof.
intros Range Fetch M N Live Ps Pl L88 Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(en:=YaZ s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yaz z ev rec/\Yuh z ev rec tail/\YCH z ev rec l/\Yj z ev 88=panSem.Word l).
{ intros z r Run Good;exact(YfB0 b en z root stack ev rec tail l r Range eq_refl M N Live Ps Pl L88 Run Good). }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Plz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcE z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Gl:globals t=globals u)by exact(f_equal(@globals 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YRg z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:Yuh u ev rec tail)by exact(YfAq entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(YfAz u t root stack ev rec tail N(f_equal(@Yy _)End)Ad Pu)|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QPS.
Module QbAE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qka QdZ Qce Qac Qah QQ QG Qbe Qaf QT QN Qap QZ QY QbD QaF QdH Qbn QaU QeF Qe0 Qei QbZ QU Qam QJ Qsk Qaqo Qaqr Qaqq Qaqx Qaqt Qaqw Qaqv Qaqu Qaqs Qaqp Q6l QIA Qbk Qfe QaJ QGX Qacs QdA Qak QiX QaC QcY Qao QFH QbB Qaqz Qbl.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import extra.
Import QQ QG QaU Qah Qar1 Q51 QWe QMT Qce QoF Qgd QxX QtV.
Section ExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya5 s ev rec.
Hypothesis Data:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ye2p;Ye3A;Ye3J] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye2o a b,x)=(r,u) ->YaX r ->P u.
Local Lemma Same_mem(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)). Qed.
Theorem YfB2(x t:state 64 F)key a b i j mx r:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->P x ->evaluate(Ye2q key a b,x)=(r,t) ->Yaf r ->P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(H:eval x(Ya9(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycg x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye2m key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye2m eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye2n key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye2n;change(match eval x(Ya9(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye2m key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye2q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Same_mem x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye2o a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ye2p u t r(or_introl eq_refl) (YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YfB3(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->P s ->evaluate(Ye2w,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yh(strlit "decode_single")=Some([(strlit "x",One)],(Yi guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye2w in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydq(arithmetic_reader 1)(YbV 1)(Yi guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye2u en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye2v,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2v,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(YfB2 x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem YfB4(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye2y,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yh(strlit "code_imm")=Some([],(Yi guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye2y in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydq(arithmetic_reader 1)(YbV 1)(Yi guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Yfh v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye2w,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2w,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(YfB3 x last imm res Mu Fr Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem YfB5(s t:state 64 F)i j r:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->evaluate(Ye37,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yh(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye37 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydq(arithmetic_reader 1)(YbV 1)(Yi guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(Yad6 false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye36,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye36,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YRA false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadA false i j)as Bound;cbn iota in Bound.
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(YfB2 x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YRA false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem YfB6(s t:state 64 F)imm r:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->P s ->evaluate(Ye3E,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye3E in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye3A,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Checked Ye3A s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ye3D s x _ _ Q R Branch)as Facts.
pose proof(Ye35 imm Small)as Fit;unfold Ye33 in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(YfB5 x t _ _ r(YQ _ _ _ _ Branch M)Fr I J Bi Bj(Same_mem s x E Live)Run Flow).
Qed.
Theorem YfB7(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye3G,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye3G in Run;destruct(Ye3H _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye3H _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye3H _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye3H _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye3H _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same_mem t5 t ltac:(congruence)).
exact(YfB6 s5 t5 imm r M Fr Small eq_refl eq_refl(Same_mem s s5 eq_refl Live)E5 Flow).
Qed.
Lemma YfB8(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye3K,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye3K in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye3J,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Checked Ye3J s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye3J Yi guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(YfB7 s t imm r M Fr Imm Small Live E Good).
Qed.
Theorem YfB9(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye3M,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yh(strlit "code_imm")=Some([],(Yi guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye3M in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydq(arithmetic_reader 1)(YbV 1)(Yi guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye32 en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye3K,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye3K,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(YfB8 x last imm res Mu Fr Nval Small(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
End ExtendedSwapsMem.
Section ChargedExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya5 s ev rec.
Hypothesis Data:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye2o a b,x)=(r,u) ->YaX r ->P u.
Local Lemma YfBA stmt s t r:In stmt[Ye2p;Ye3A;Ye3J] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem YfBB(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yi guestFn_op_swapn,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye2y,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfB4 ev rec P Stack Data YfBA Positions x t r(YQ _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YfBC(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yi guestFn_op_exchange,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye3M,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfB9 ev rec P Stack Data YfBA Positions x t r(YQ _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwapsMem.
Lemma YfBD {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r:
(exists cost,YfU op dispatcher=Some(cost,Some(Ykj f))) ->lookup_code Yh f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros(cost&Route)Look Op M Move Body Run Flow.
destruct(YkY _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykj in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QbAE.
Module Qes.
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
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QlM QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS.
Import QPz Qqe QBq Qad6 QGE Qgk.
Import QkJ QbAD QwS Q5S QSf QfQ QiJ QOd QG1 QaS.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qd5 QJg QLg Qgq QkD Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qj2 Qfa Qe5 Qf5 Qgx Qd2 QaJ Qat QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition xinv {F}(ev rec:word 64)tail l(x:state 64 F):=Yaz x ev rec/\Yuh x ev rec tail/\YCH x ev rec l/\Yj x ev 88=panSem.Word l.
Lemma Yhq {F}(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yy y=Yy x ->memaddrs y=memaddrs x ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N D A(Sx&Px&Plx&Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(Yep x y ev rec D Sx)|split;[exact(YfAz x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yj in*;rewrite Mem;exact Lx].
Qed.
Lemma YfBE {F}stmt(x y:state 64 F)root stack ev rec tail l fuel rr:nested_frames root stack((ev,rec)::tail) ->Yeh(effect_function YcH fuel)stmt=true ->mapped x ->xinv ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaX rr ->xinv ev rec tail l y.
Proof.
intros N Checked Mx(Sx&Px&Plx&Lx)E Good.
destruct(YaN _ _ _ N)as((Fx&Gap&_) &_).
destruct(YRg x ev rec tail Px)as(hp&Hp).
pose proof Sx as(St&Bk&R).
split;[exact(YZo stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(YfAt stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(YfAu stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
Qed.
Lemma YfBF {F}(x y:state 64 F)root stack ev rec tail l i j sp rv:nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l x ->evaluate(Yi guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinv ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Sx&Px&Plx&Lx)E.
destruct(YaN _ _ _ N)as((Fx&Gap&_) &_).
pose proof Fx as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YRg x ev rec tail Px)as(hp&Hp).
destruct(Ye2i x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye2e x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold YlI;rewrite Off by lia;lia).
split;[exact Sy|split].
+apply(YfAg x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1].
+split;[intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yj in*;rewrite Fk by lia;exact Lx].
Qed.
 
Lemma YfBG {F}(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->xinv ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yi guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Yhq u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(YfBF en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yi guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
 
Theorem YfBH {F} exchange(s t:state 64 F)root stack ev rec tail l:eval s Yaq=Some(ValWord(n2w(YKO exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(en:=YaZ s(n2w(YKO exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinv ev rec tail l z).
{ intros z r Run Good;destruct(Ye3x exchange)as(Route&Look).
apply(YfBD en z _ _ _(xinv ev rec tail l)r Route Look eq_refl M(fun x y D A=>Yhq x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinv ev rec tail l entry)by exact Live.
destruct exchange;
[refine(YfBC ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|refine(YfBB ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinv ev rec tail l x)=>proj1(proj1 w))
|exact(fun x y D A=>Yhq x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>YfBG x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>YfBE stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(n2w(YKO exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as(Lz&Pz&Plz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcE z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YRg z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:Yuh u ev rec tail)by exact(YfAq entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(YfAz u t root stack ev rec tail N(f_equal(@Yy _)End)Ad Pu)|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qes.
Module QV7.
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
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS.
Import QPz Qqe QBq Qad6 QGE Qgk.
Import QkJ QbAD Q5S QSf QG1.
Import QBF QGX Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QcW QbZ QNk QBe Qkf Qa8 Qd5 QJg QLg QkD Qcw Qai QcM Qbx QG Qav Qa1 Qaj Qcg Qau Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qj2 Qgx Qd2.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby Qgq Qqy Qh5 Qes Qfa Qbb QQ Qkk Qaq QwS QfQ QiJ QOd QbO QaS Qae Qb0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yz6 {F}(x y:state 64 F):mapped x ->mapped y ->memaddrs y=memaddrs x.
Proof. intros(_&A)(_&B);rewrite A,B;reflexivity. Qed.
 
Theorem YfBI {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinv ev rec tail l s ->evaluate(YPM,s)=(r,t) ->Yaf r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcE s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCT s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCV s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCU x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCW x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yz)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:Yaz u ev rec).
{ apply(Ye1W s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->Yev s p b len ->forall a,YB b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YBU s p q)by(destruct In as[E|In];[injection E as<- <-;exact(YeM s ev rec Act)|exact(YeM s p q(Tl p q In))]).
destruct(YHd s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(YfAf s u root stack ev rec tail hp N Ps Hp(Yz6 s u M Mu)).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
pose proof(YfBE YQZ u z root stack ev rec tail l 2 r N immediate_tail_checked Mu Lu Tail Flow)as Lz.
apply(Yhq z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply Yz6;[exact(YQ _ _ _ _ Tail Mu)|exact(YQ _ _ _ _ Run M)].
Qed.
Import QaZ Qgd QYr Q0M Q1b Qag Qce Qaqf QHE Qaqg QGX Qzq QcW QbZ Qe5 Qf5 Qgx Qd2 QaJ Qat QaE Q5S.
Lemma YfBJ {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinv ev rec tail l s ->evaluate(Yi guestFn_op_push,s)=(r,t) ->Yaf r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVC s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPM,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(YfBE(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(YfBE(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhL s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yar _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(YfBI u t root stack ev rec tail l hp nbytes r(YQ _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem YfBK {F} b(s t:state 64 F)root stack ev rec tail l hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->xinv ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinv ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbtK b Range)as L.
unfold routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yi guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtN b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtg b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YfBJ en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(Yhq u t root stack ev rec tail l N End);[|exact Lu].
apply Yz6;[exact(YQ _ _ _ _ Body M)|exact(YQ _ _ _ _ Run M)].
Qed.
 
Lemma YfBL {F}(z t:state 64 F)root stack ev rec tail l exn:mapped z ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l z ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yv0,z)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Mz N(Lz&Pz&Plz&Lxz)Er Handler.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Yhz z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcE z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YRg z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:Yuh u ev rec tail)by exact(YfAq entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(YfAz u t root stack ev rec tail N(f_equal(@Yy _)End)Ad Pu)|].
split.
- intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
- unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem YfBM {F}(s t:state 64 F)root stack ev rec tail l hp b:95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaZ s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinv ev rec tail l z).
{ intros z r Run Good;exact(YfBK b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(YfBL caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Import Qb0 QeF QPS QCx Qj2 QNR Qtm.
 
Theorem YfBN {F}(s t:state 64 F)root stack ev rec tail l op fuel:YwC YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaZ s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinv ev rec tail l z).
{ intros z r Run Flow;unfold YwC in Check;destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkY _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(YfBE leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(YfBL caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
 
Theorem YfBO {F}(s t:state 64 F)root stack ev rec tail l hp b:Yp9 b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YfBH false s t root stack ev rec tail l Fetch M N Live Call).
+exact(YfBH true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
pose proof Live as(Ls&Ps&Pl&L88).
exact(YfB1 s t root stack ev rec tail l b(conj Lo Up)Fetch M N Ls Ps Pl L88 Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(YfBM s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(YfBN s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QV7.
Module QbAF.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QxC QdG Qe5 QaJ Qac QzM QaMT QJ.
Theorem YTE {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yh/\ reached(Yi guestFn_frame_start)s prologue entry/\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yl before=Yl z) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yh/\evaluate(Y0C,handler)=(None,before))) /\
evaluate(Y4v,before)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yh(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:reached(Yi guestFn_frame_start)s prologue entry)by(exact(YcLR s C Tick)).
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y0C in B2 end.
destruct(evaluate(Y0C,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(Yiq Y0C eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End QbAF.
Module QOq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Ast.
Import Qk1 QdZ QaiS Qjz QVN QV2 Qc7 Qdj Qa2 ProtectedGlobal Qg2 Qag Qsc QkV QN QQ QG Qaa QJ QU QY Qap QZ.
Open Scope N_scope.
Lemma YfBP {F}(s t:state 64 F)ev:Ygu s ev ->
(forall a,Yevf ev a ->memory t a=memory s a) ->
(exists fp top,FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\scratchStart<=w2n fp/\w2n fp<=w2n top<=w2n ev) ->Ygu t ev.
Proof.
intros(base&sp&cap&oldfp&oldtop&B&S&C&Size&Limit&Floor&Fit&_)Cells(fp&top&Fp&Top&Lower&Order&Upper).
assert(W:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Cells;exists i;auto).
exists base,sp,cap,fp,top;rewrite !W by(cbn;auto);repeat split;try assumption;lia.
Qed.
Lemma YfBQ {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->Ygu s ev ->globals t=globals s ->
(forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a) ->Ygu t ev.
Proof.
intros Fr Gap St G Keep;apply(YfBP s t ev St).
- intros a W;apply Keep;pose proof(proj2(Yevg ev rec a Fr Gap W))as Above.
intro E;subst a;rewrite Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- destruct St as(b&h&cap&fp&top&_&_&_&_&_&_&_&T&Fp&Lo&Ord&Hi).
exists fp,top;rewrite G;auto.
Qed.
Lemma YfBR {F}(s t:state 64 F)ev raised v:code s=Yh ->Ygu s ev ->evaluate(YaY,s)=(Ydy raised v,t) ->
(forall a,Yevf ev a ->memory t a=memory s a) ->Ygu t ev.
Proof.
intros C Stack Run Cells;apply(YfBP s t ev Stack Cells).
destruct Stack as(b&h&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
assert(Initial:Yd8(w2n ev)(globals s))by(exists fp,top;auto).
assert(Marks:Ybq9 s(w2n ev)0)by(intros st sh tail R _;exact(YbqG s st _ _ C Initial R eq_refl)).
destruct(YbqC s(w2n ev)0 C Marks(YaY,s)(reached_root _ _)depth_locally_safe _ _ Run
ltac:(destruct raised;exact Logic.I)(N.le_0_l _)Initial)as(f&p&Fz&Tz&Bounds).
pose proof(YbI _ _(@YmU _ _)_ depth_keeps_frame_floor s t _ C Run)as K.
rewrite K,Fp in Fz;injection Fz as<-;exists fp,p;rewrite K;auto.
Qed.
End QOq.
Module QNz.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qrk Qh4 Qct Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno Qc7 QcM Qw3 Qg2 QJm QgP QgE QdZ Qam QZ Qak QQ QbD Qbl QPW Qab QbC QaG QaL.
Definition YfBS {F}(s t:state 64 F)ev:=forall a,Yevf ev a ->memory t a=memory s a.
End QNz.
Module Q1t.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QxC QdG Qe5 QaJ Qac QzM QbAF Qde QJ.
Lemma YfBT {F}(s t:state 64 F)ret:evaluate(Y4v,s)=(Some(panSem.Return ret),t) ->YSi t \/ (FLOOKUP(locals s)(strlit "done")=Some(ValWord(n2w 0)) /\ Yl t=Yl s).
Proof.
intro E;cbv[Y4v Yi guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "done"))as[[[w]| |]|]eqn:D in E;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z in E;cbn in E.
- apply bool_decide_spec in Z;subst w;right;split;[exact D|].
change(match evaluate(panLang.Skip,s)with(Some a,u)=>(Some a,u)|(None,u)=>evaluate(panLang.Return(panLang.Const(n2w 0)),u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-;reflexivity.
- rewrite Z in E;cbn in E;left;lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[r u]eqn:Put end.
assert(Fall:r=None).
{ destruct r as[out|];[injection E as ->_;lazymatch type of Put with evaluate(?p,_)=_=>exact(False_rect _(Yiq p eq_refl _ _ _ Put))end|reflexivity]. }
subst r;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-.
assert(Rec:exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Put as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate Check;eexists;reflexivity. }
destruct Rec as(rec&R).
destruct(YbK s u(Yfs(strlit "cur_cont")32)(panLang.Const(n2w 1))_(n2w 1)(YdC _ _ _ _ R)eq_refl Put)as(Dom&Cell&_).
destruct(Ybl _ _ _ _ Put)as(_&G).
change(YSi u);unfold YSi,Ya9;apply(YLf u _(rec+n2w 32)%w _);[apply YdC;rewrite G;exact R|rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Dom|exact Cell].
Qed.
End Q1t.
Module QbAG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qah QQ QdG QW1.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Continuation.
Context {F:Type}.
Definition YfBU(r:option(result 64)) :=match r with|None=>True|Some(panSem.Return v) =>v=ValWord(n2w 0) |_=>False end.
Definition YfBV(p:prog 64):=forall(s t:state 64 F)r,mapped s ->evaluate(p,s)=(r,t) ->YfBU r ->Yy t=Yy s.
Lemma YfBW p:YlJ YbSb p=true ->YfBV p.
Proof. intros A s t r M E _;exact(Yf7 _ YbSd p A s t r(proj1 M)E). Qed.
Lemma zero_seq a b:YfBV a ->YfBV b ->YfBV(Seq a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[x|]u]eqn:H;[injection E as<- <-;exact(A _ _ _ M H Z)|].
exact(eq_trans(B u t r(YQ _ _ _ _ H M)E Z)(A s u None M H Logic.I)).
Qed.
Lemma zero_if g a b:YfBV a ->YfBV b ->YfBV(If g a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as _<-;reflexivity].
destruct(negb _);[exact(A _ _ _ M E Z)|exact(B _ _ _ M E Z)].
Qed.
Lemma zero_dec x sh e p:YfBV p ->YfBV(Dec x sh e p).
Proof.
intros P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as _<-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;lazymatch type of B with evaluate(_,?st)=_=>exact(P st u o M B Z)end.
Qed.
Lemma zero_bind key sh f args p:YbSb f=true ->YfBV p ->YfBV(DecCall key sh f args p).
Proof.
intros A P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _<-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as _<-;reflexivity].
destruct(clock s=?0);[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
pose proof(YbSd _ A _ _ _ _ L(set_locals ls(dec_clock s))u o(proj1 M)B)as Eq.
destruct o as[res|];[destruct res|];try solve[injection E as _<-;exact Eq].
destruct(_&&_)%bool;[|injection E as _<-;exact Eq].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?st)=_=>exact(eq_trans(P st y z(YQ _ _ _ _ B M)Y Z)Eq)end.
Qed.
Lemma YfBX f args(s t:state 64 F)v:evaluate(Call(Some(None,None))f args,s)<>(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try discriminate;destruct(negb _);discriminate.
Qed.
Lemma YfBY g f args:YfBV(Seq(If g(Call(Some(None,None))f args)Skip)(panLang.Return(Const(n2w 1)))).
Proof.
intros s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If g _ _,s))as[[o|]u]eqn:H.
- injection E as<- <-;destruct o;try contradiction;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[exfalso;eapply YfBX;exact H|].
rewrite evaluate_eqn in H;discriminate.
- rewrite evaluate_eqn in E;injection E as<- <-;discriminate Z.
Qed.
Theorem YfBZ:YfBV Ykq.
Proof.
apply zero_dec;apply zero_seq;[apply zero_if;[apply zero_bind;[reflexivity|apply zero_if;[apply YfBY|apply YfBW;reflexivity]]|apply YfBW;reflexivity]|apply YfBW;reflexivity].
Qed.
End Continuation.
End QbAG.
Module QbAH.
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
Import Qaj Qam Qbe Qq5 QdN Qbu QaU Qbn Qao QaY Q1t QbAG Qw2 QfI.
Definition transfer_writer f:=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
End QbAH.
Module QbAI.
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
Import QcP QgE Qak QbB Qaf QU QgP QaL QaG QZ Qde QdU Qay.
Local Opaque evaluate Yh guestAst.
Import QY Qag Qdu Qcc Qm8 QdG Qah.
Definition YfBa:=let fs:=call_closure 5000[] [strlit "run_precompile";strlit "precompile_index"]in fun f=>memb f fs.
Example dispatch_journal_check:List.forallb(entry_ok(strlit "journal_n")YfBa)(functions guestAst)=true/\
keeps_key(strlit "journal_n")YfBa Ykq=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfBb {F}(s t:state 64 F)ev msg r:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->Yj s msg 136=panSem.Word(n2w 0) ->evaluate(prologue,s)=(r,t) ->r<>Some Error ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run Good.
destruct(Yays s t ev msg r Ev Ptr Run Good)as(Dp&Dm).
destruct(Yayq s t ev msg r Ev Dp Ptr Dm NoTransfer Run)as(u&Tail&End).
rewrite(f_equal snd End:globals t=globals u).
exact(Yar _ _(proj1 dispatch_journal_check)(Ykq,YC2 s msg)C(proj2 dispatch_journal_check)r u Tail).
Qed.
End QbAI.
Module QbAJ.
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
Import QcP QgE Qak QbB Qaf QU QgP QaL QaG QZ Qde QdU Qay.
Local Opaque evaluate Yh guestAst.
Import QY Qag Qdu Qcc Qm8 QdG Qah QbAF QbAI QxC QzM Qac.
Definition YfBc:=let fs:=call_closure 5000[] [strlit "frame_exception"]in fun f=>memb f fs.
Example catch_journal_checked:List.forallb(entry_ok(strlit "journal_n")YfBc)(functions guestAst)=true/\
keeps_key(strlit "journal_n")YfBc Y0C=true/\
keeps_key(strlit "journal_n")YfBc Y4v=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfBd {F}(s t:state 64 F)ev msg ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->Yj s msg 136=panSem.Word(n2w 0) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(YTE _ _ _ C Run)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,Yl u=Yl v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite<-(Same _ _ Entry);apply(YfBb en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact NoTransfer. }
assert(Cb:code before=Yh).
{ rewrite<-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(Yar _ _(proj1 catch_journal_checked)(Y4v,before)Cb(proj2(proj2 catch_journal_checked))_ _ Tail).
change(J before=J s).
destruct Path as[(v&B&_&S)|(err&handler&B&_&S&Ch&H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(Yar _ _(proj1 catch_journal_checked)(Y0C,handler)Ch(proj1(proj2 catch_journal_checked))_ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End QbAJ.
Module QbAK.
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
Import QcP QgE Qak QbB Qaf QU QgP QaL QaG QZ Qde QdU Qay.
Local Opaque evaluate Yh guestAst.
Theorem YfBe {F}(start x:state 64 F):code start=Yh ->reached QG.entry_call start Yce x ->exists w,eval x(Ya9(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord w).
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf2 _ _ _ D P QG.entry_call start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Yf2 _ _ _ D1 P1 QG.entry_call start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
apply YbN1 in Mark;subst p.
assert(Mem:exists w,Ya z(strlit "snapshot")w/\FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord w)).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
match goal with H:shape_of ?a=One|- _=>destruct(Yfh a H)as[w ->];exists w end.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
lazymatch goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>pose proof(Yt3 _ _ _ _ B)as Val;pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)as Data;change(FLOOKUP(globals last)(strlit "journal_n")=Some(ValWord w));rewrite(f_equal snd Data:globals last=globals st);exact Val end. }
destruct Mem as(w&Val&Journal);exists w.
assert(Store:evaluate(Yq0,z)=(None,x))by assumption.
assert(G:=proj2(Ybl _ _ _ _ Store)).
split;[|rewrite G;exact Journal].
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Store as E;rewrite evaluate_eqn in E;cbn[Yq0 evaluate_body Yfs eval extra.OPT_MMAP]in E;destruct(FLOOKUP(globals z)(strlit "cur_cont"))as[[[rec]| |]|]eqn:H;try discriminate E;eexists;reflexivity. }
destruct Rec as(rec&Cur).
destruct(YbK z x(Yfs(strlit "cur_cont")24)(Var Local(strlit "snapshot"))_ w(YdC z _ rec 24 Cur)Val Store)as(Domain&W&_).
apply(YLf x _(rec+n2w 24)%w _);[apply YdC;now rewrite G|rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact Domain|exact W].
Qed.
End QbAK.
Module QbAL.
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
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Local Opaque guestAst Yh evaluate.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Import Qgx QaAH QaRL QaJ Qa5B QaRK Qeg QdG.
Lemma YfBf {F}(s t:state 64 F)child rec ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YjR s child ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros M Ev Cur Quiet Run.
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdAF s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
pose proof(f_equal snd Same:globals before=globals s)as Gt;split.
+exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "cur_cont"))Gt)Cur).
+exact(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt).
- pose proof(YdAF s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yhz handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(YKU st u child rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
assert(K:FLOOKUP(globals u)(strlit "journal_n")=FLOOKUP(globals st)(strlit "journal_n")).
{ refine(YbI _ _(Ybx _ 5)YmF _ st u _(proj1 Mst)Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yy F)Res)as Before;change(Yy before=Yy u)in Before;injection Before as Bm Bg.
rewrite Bg;split;[exact Cu|exact(eq_trans K(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))]. }
destruct Pre as(R&K);destruct(YJV _ _ _ _ R Tail)as(Gl&Writes).
injection End as Mt Gt;now rewrite Gt,Gl.
Qed.
Definition YfBg {F}(s:state 64 F)rec:=exists w,Yj s rec 24=panSem.Word w/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem YfBh {F}(s t:state 64 F)child rec ret:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YjR s child ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YfBg s rec ->YfBg t rec.
Proof.
intros M Empty Ev Cur Fr Gap Q Run(w&At&Key).
destruct(YdAH _ _ _ _ _ M Empty Ev Cur Fr Gap Q Run)as(_&Keep).
pose proof(YfBf _ _ _ _ _ M Ev Cur Q Run)as Journal.
exists w;split;[|exact(eq_trans Journal Key)].
unfold Yj in*;rewrite Keep;[exact At|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq;assert(i<=192)by(repeat destruct In as[<-|In];try contradiction;lia).
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbAL.
Module QlO.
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
Import Qaj Qam QaMT Qaa QbS QJm Qeg Qgx Qa5B QdG Qac.
Local Opaque evaluate Yh guestAst.
Import Q1t QbAH Qab QbAJ QbAK QbAL QlL QF9 QaU Qap QbAF Qgx Qcc Qag.
Example prologue_keeps_active_pair:keeps_key(strlit "ev")Ymw prologue=true/\keeps_key(strlit "cur_cont")Ymw prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Y0D {F}(s t:state 64 F)ev rec a ret:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->YeF ev rec a ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\memory t a=memory s a.
Proof.
intros M Empty Ev Cur Fr Gap Away Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\memory before a=memory s a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z),
(Keep en z _ Site Entry B Logic.I),(f_equal memory Entry:memory en=memory s);exact(conj(proj2(Bind _ B))eq_refl).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[]eq_refl Mst Em V R Fr Gap Loc Hand)as(_&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(Safe a Away),(f_equal memory Hst:memory st=memory z),(Keep en z _ Site Entry B eq_refl),(f_equal memory Entry:memory en=memory s);auto. }
destruct Pre as(R&Word);destruct(YJV _ _ _ _ R Tail)as(G&W).
rewrite(f_equal globals End:globals t=globals last),(f_equal memory End:memory t=memory last),G.
split;[exact R|];destruct W as[->|(_&Safe)];[exact Word|rewrite Safe by exact(proj2 Away);exact Word].
Qed.
End QlO.
Module QmL.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qrk Qh4 Qct Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno Qc7 QcM Qw3 Qg2 QgP QgE QdZ Qam QZ Qak QQ QbD Qbl QPW Qab QbC QaG QaL QNz Qdj Qat QaE QbY QnZ Qgx QaU Qui Qah Qeg Qay QJm QdG QcZ QbS.
Definition YfBi {F}(start:state 64 F)lower:=forall s en fin ev rec v,reached QG.entry_call start preparation s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s YaY en ->Yy en=Yy s ->evaluate(YaY,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->YfBS en fin ev.
Import QlO Qw2 QdN Qbn Qbe QcD Q1t QaM Qao Qbu Qil.
End QmL.
Module Q0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Import QaqV Qacm QZ QaF Qacn QdH Qk1 QmL QNz QaA5 Qbl QPW Qaj Qav Qaa QaM Qai Qau QbS.
Definition YfBj(ev a:word 64):=exists i,List.In i[24;32;40] /\ a=(ev+n2w i)%w.
Definition YfBk(ev a:word 64):=Yevf ev a \/YfBj ev a.
Lemma YfBl ev a:YfBk ev a ->exists i,List.In i[8;16;232;24;32;40] /\ a=(ev+n2w i)%w.
Proof. intros[(i&I& ->)|(i&I& ->)];exists i;split;auto;cbn in*;tauto. Qed.
Lemma YfBm {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->YfBk ev a ->(off=192 \/off=200) ->Qacm.word_locals s ->word_value e=true ->evaluate(Store(Yfs(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(YfBl _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YLG _ e s t None(ev+n2w off)%w 8(YdC s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(YdB2 s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold YlI;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem YfBn {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yj en ev 112=panSem.Word msg ->YdT ev ->YH ev ->w2n msg+176<=scratchStart ->YfBk ev a ->
(forall p s,reached YaY en p s ->Qacm.word_locals s) ->Ye0I en a ->evaluate(YaY,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(YfBl _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@YmB F a(memory en a)).
assert(Plan:Yd0 YaY en P YaY).
{ refine(Yyp YaY en P(Yw5 a(memory en a))YZh YbQc _ _ YaY direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold YZh in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(Yw5 _ _ s z);[|exact Prior].
exact(Ydq no_reads Yhb p Pure s z outcome(proj1 Ms)Eval).
+apply YbQb in Stores;unfold P,YmB in*.
pose proof(proj2(Yal _ _(proj1 active_writer_table)YaY en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YKn _ _ _ _ _ Eval Flow)as ->.
*rewrite(YfBm s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(YfBm s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YboX en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YeI s ev 72 w Current Slot Read)as Value.
destruct(YbK s z _ _ _ _(Ybe s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YvZ in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,YmB in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yw5 _ _ s z);[|exact Prior].
exact(Ydq _ Yhb(Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
Lemma YfBo {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->Qacm.word_locals s ->Qacm.word_locals t.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E W;[injection E as<-;exact W|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;exact(IH _ _ E W).
Qed.
End Q0c.
Module QbAM.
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
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw.
Lemma YfBp {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->reached YaI en(Store a e)s ->YbRL a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRL in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(YbRC en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKz Y27 Yob dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRH a e Frame)as(i&Inside& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfs(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdC s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i Inside). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YCn _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem YfBq input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->(forall i,List.In i[48;56;80;64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall p args,YN p(strlit "compute_jumpdests")args ->YcF YaI en(YmB addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f YbeZ ->YN p f args ->YcF YaI en(YmB addr(memory en addr))p f args) ->evaluate(YaI,en)=(r,t) ->Yaf r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@YmB F addr(memory en addr))end.
assert(Keep:Yd0 YaI en P YaI).
{ refine(Yyp _ _ P(Yw5 addr(memory en addr))YbpS YbpU _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold YbpS in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure s z o(YP _ _ C _ _ Visit)E)Val).
+apply YbeW in Copy;subst p.
refine(YbMg YaI en P(Yw5 addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(YbeT start u b ls rt addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YP _ _ C _ _ At)as Cu;unfold P,YmB in*;rewrite(Yg3 b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+destruct p;try discriminate Direct;unfold P,YmB in*;rewrite(YfBp en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor(fun i H=>Away i(in_or_app[48;56;80] [64;72;184;192]i(or_introl H)))Visit Direct E);exact Val.
- intros p f args H Here;unfold YbpU in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+intros s b ls rt o z At Prior Enter E _;pose proof(YP _ _ C _ _ At)as Cu.
pose proof(Yer Y0W YbRK dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:Ye0 b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaU Y0W YbRK dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,YmB in*;rewrite(Yg3 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+intros s b ls rt o z At Prior Enter E _;pose proof(YP _ _ C _ _ At)as Cu.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i H;apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror H)). }
pose proof(YRB s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,YmB in*;rewrite(Yg3 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+unfold YbpT in Query;apply existsb_exists in Query as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End QbAM.
Module Q6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdj QJ QT QN QQ QY QtK QbY QaF Qga QCM.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QyM Qbi.
Definition YfBr(p:prog 64):=match p with|Dec a _ _(Dec b _ _(Dec c _ _(DecCall d _ _ _ _)))=>bool_decide(a=strlit "msg") &&bool_decide(b=strlit "te") &&bool_decide(c=strlit "benv") &&bool_decide(d=strlit "written")
|_=>false end.
Definition YfBs f:=negb(bool_decide(f=strlit "set_delegation")).
Example delegation_body_cut:forallb(cut_entry Yd3c YfBr YfBs)(functions guestAst)=true/\
Yfc Yd3c YfBr YfBs YaY=true/\
Yfc Yd3c YfBr YfBs Yct=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfBt {F}(en entry:state 64 F)ev msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->reached YaY en Yct entry ->exists te count,Yj en msg 8=panSem.Word te/\Yj en te 152=panSem.Word count/\count<>n2w 0.
Proof.
intros M E Cells Message At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init End At)as(q&x&Call&Site&_).
destruct(Yj en msg 8)as[te]eqn:T;destruct(Yj en te 152)as[count]eqn:N.
exists te,count;split;[reflexivity|split;[exact N|]].
intros ->;assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yd3i en x ev msg te q(proj1 M)E Dom Message T N Site);congruence.
Qed.
End Q6f.
Module QX5.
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
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK.
Import QXw Q6f.
Definition YfBu {F}(en:state 64 F)msg addr:=forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached YaY en Yct entry ->forall site s f args b ls rt,reached Yct entry site s ->YN site f args ->YbpC f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Theorem YfBv input ctxt s0 k en ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaY en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->scratchStart<=w2n addr ->
(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YfBu en msg addr ->forall site s args b ls rt,reached YaY en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Ev Cells Msg Floor Away Data site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof(YP _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached YaY en Yct entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfBt en entry ev msg Me Ev Cells Msg Body)as(te&count&Te&N&Pos).
pose proof(Yn _ _ _ _ _ _ Root Body)as Hit.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
apply(Ybp1 input ctxt s0 k entry ev addr D Hit(eq_trans G Ev)Floor Away).
intros p u f xs q loc sh V Call Sel H;destruct(YbpD f Sel)as[Id|[Id|Other]];[subst f|subst f|exact(Data te count Te N Pos entry Body p u f xs q loc sh V Call Other H)].
- exact(Ybp9 start u p xs q loc sh addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Hit V)Call H Floor).
- exact(YbpB input ctxt s0 k entry p u xs q loc sh addr D Hit V Call H Floor).
Qed.
End QX5.
Module QdF.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import QG QJ Qaf Qga Qao Qah QaN4 QZp Qc6 QeF.
Definition YfBw {F}(start:state 64 F):Prop:=forall en site s xs b ls rt,reached QG.entry_call start YaI en ->reached YaI en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->forall field h tab key,YDU(set_locals ls(dec_clock s))field h tab key ->YcPT(set_locals ls(dec_clock s))tab \/Yd7K(set_locals ls(dec_clock s))tab.
End QdF.
Module QbAN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation log_body:=(Yi guestFn_op_log).
Import Qax QcG Qco Qmd QbL Qfl QfE Qao Qdm.
Local Example log_floor_checks:YjY[]log_body=true/\Yhm log_body=true/\
excludes_site Yl1 Ymb log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfBx {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached log_body en p s ->Ydsh p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct log_floor_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached log_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ynf log_body en floor Code NoReset Ydsh(proj2(proj2(proj2 ProofBatch0065.Qan6.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma YfBy {F}(en entry caller:state 64 F)root p floor span key target:code en=Yh ->YaJ floor(globals en) ->reached log_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YN0 caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YP _ _ Code _ _ From)as EntryCode.
refine(Ydsg root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(YfBx en state floor _ Code Alloc(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Definition YfBz(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;panLang.Const off])_=>bool_decide(k=strlit "log") && (w2n off<=?32)
|_=>false end.
Definition YfC0(p:prog 64):=match p with|panLang.Call _ f[Var Local k;_;panLang.Const n]=>bool_decide(f=strlit "memcpy") &&bool_decide(k=strlit "log_address") &&(w2n n=?20)
|_=>false end.
Theorem YfC1 {F}(en caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->lreach log_body en p caller ->YfBz p=true ->YN0 caller(strlit "log")40 floor.
Proof. intros C A At Hit;exact(YfBy en en caller _ p floor 40(strlit "log")YfBz C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Theorem YfC2 {F}(en caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->lreach log_body en p caller ->YfC0 p=true ->YN0 caller(strlit "log_address")24 floor.
Proof. intros C A At Hit;exact(YfBy en en caller _ p floor 24(strlit "log_address")YfC0 C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Import QaT.
Import QU QZ.
Import Parameters.
Theorem YfC3 {F}(en caller:state 64 F)floor off value dst:code en=Yh ->YaJ floor(globals en) ->lreach log_body en(Store(increment(strlit "log")off)value)caller ->w2n off<=32 ->eval caller(increment(strlit "log")off)=Some(ValWord dst) ->floor<=w2n dst/\w2n dst+8<=scratchStart.
Proof.
intros C A At Small Address.
assert(Test:YfBz(Store(increment(strlit "log")off)value)=true).
{ change((true&& (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Small. }
destruct(YfC1 en caller floor _ C A At Test)as(base&Ptr&Low&High).
rewrite(Ybe caller _ base off Ptr)in Address;injection Address as<-.
replace(w2n(base+off)%w)with(w2n base+w2n off);[change(w2n Qad.Yz)with scratchStart in High;lia|].
symmetry;rewrite<-(n2w_w2n off)at 1;rewrite Yq by(change(w2n Qad.Yz)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Import extra.
Theorem YfC4 {F}(en caller:state 64 F)floor src dst from len:code en=Yh ->YaJ floor(globals en) ->lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "log_address");src;panLang.Const(n2w 20)])caller ->extra.OPT_MMAP(eval caller)[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]=Some[ValWord dst;ValWord from;ValWord len] ->floor<=w2n dst/\w2n dst+w2n len<=scratchStart.
Proof.
intros C A At Args;destruct(YfC2 en caller floor _ C A At eq_refl)as(base&Ptr&Low&High).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Ptr;rewrite Ptr in Args;destruct(eval caller src);[|discriminate];injection Args as<- _<-.
change(w2n(n2w 20:word 64))with 20;change(w2n Qad.Yz)with scratchStart in High;lia.
Qed.
End QbAN.
Module QbAO.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YKM:=(Yi guestFn_emit_transfer_log).
Import Qax QcG Qco Qmd QbL Qfl QfE Qao Qdm.
Local Example emitter_floor_checks:YjY[]YKM=true/\Yhm YKM=true/\
excludes_site Yl1 Ymb YKM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfC5 {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached YKM en p s ->Ydsh p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct emitter_floor_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached YKM en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ynf YKM en floor Code NoReset Ydsh(proj2(proj2(proj2 ProofBatch0065.Qan6.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma YfC6 {F}(en entry caller:state 64 F)root p floor span key target:code en=Yh ->YaJ floor(globals en) ->reached YKM en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YN0 caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YP _ _ Code _ _ From)as EntryCode.
refine(Ydsg root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(YfC5 en state floor _ Code Alloc(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Import QbAN.
Definition YfC7(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "memzero")
|_=>false end.
Definition YfC8(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be32")
|_=>false end.
Theorem YfC9 {F}(en caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->lreach YKM en p caller ->
(YfBz p=true ->YN0 caller(strlit "log")40 floor) /\
(YfC7 p=true ->YN0 caller(strlit "topics")96 floor) /\
(YfC8 p=true ->YN0 caller(strlit "data")32 floor).
Proof.
intros C A At;repeat split;intros Hit.
- exact(YfC6 en en caller _ p floor 40(strlit "log")YfBz C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(YfC6 en en caller _ p floor 96(strlit "topics")YfC7 C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(YfC6 en en caller _ p floor 32(strlit "data")YfC8 C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
Qed.
Definition YfCA(k:varname)(p:prog 64):=match p with|Store _(Var Local name)=>bool_decide(name=k)|_=>false end.
Lemma YfCB {F}(en caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->lreach YKM en p caller ->
(YfCA(strlit "topics")p=true ->YN0 caller(strlit "topics")96 floor) /\
(YfCA(strlit "data")p=true ->YN0 caller(strlit "data")32 floor).
Proof.
intros C A At;split;intros Hit.
- exact(YfC6 en en caller _ p floor 96(strlit "topics") (YfCA(strlit "topics"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "topics")96(YfCA(strlit "topics"))false YKM=true);vm_compute;reflexivity)At Hit).
- exact(YfC6 en en caller _ p floor 32(strlit "data") (YfCA(strlit "data"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "data")32(YfCA(strlit "data"))false YKM=true);vm_compute;reflexivity)At Hit).
Qed.
End QbAO.
Module QbAP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YKM:=(Yi guestFn_emit_transfer_log).
Import Qax QcG Qco Qmd QbL Qfl QfE Qao Qdm QbAO QbAN QHG QaT Qnq Qbb Qacp Qpm Qbt QZ QU Qaw QnV Qad.
Import finite_map.
Import lemmas.
Import QQB QaG QbG QdN Qbn.
Local Definition put off value:prog 64:=Store(increment(strlit "log")(n2w off))value.
Local Example record_stores:collect_sites YfBz YKM=
[put 0(Var Global(strlit "vm_system_address"));put 8(Var Local(strlit "topics"));put 16(Const(n2w 3));put 24(Var Local(strlit "data"));put 32(Const(n2w 32))].
Proof. reflexivity. Qed.
Theorem YfCC {F}(en x t:state 64 F)floor q r a:code en=Yh ->YhR en(strlit "vm_system_address") ->YaJ floor(globals en) ->lreach YKM en q x ->YfBz q=true ->evaluate(q,x)=(r,t) ->YaX r ->w2n a+8<=floor ->memory t a=memory x a.
Proof.
intros C Sys Floor Site Mark Run Flow Low.
destruct(proj1(YfC9 en x floor q C Floor Site)Mark)as(base&Log&Bound&High).
assert(Put:forall off val w,off<=32 ->eval x val=Some(ValWord w) ->q=put off val ->memory t a=memory x a).
{ intros off val w Lim Value ->;unfold put in Run.
pose proof(YKn _ _ _ _ _ Run Flow)as Normal;subst r.
apply(proj2(proj2(YbK x t _ _ _ w(Ybe _ _ base(n2w off)Log)Value Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(change(w2n Yz)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YfCB en x floor q C Floor Site)as(Topics&Data).
destruct(YqU _ _ _ _ _(Yac _ _ _ _ Site)Sys)as(address&Addr).
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite record_stores in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Put 0(Var Global(strlit "vm_system_address"))address ltac:(lia)Addr eq_refl).
- destruct(Topics eq_refl)as(w&V&_);exact(Put 8(Var Local(strlit "topics"))w ltac:(lia)V eq_refl).
- exact(Put 16(Const(n2w 3)) (n2w 3)ltac:(lia)eq_refl eq_refl).
- destruct(Data eq_refl)as(w&V&_);exact(Put 24(Var Local(strlit "data"))w ltac:(lia)V eq_refl).
- exact(Put 32(Const(n2w 32)) (n2w 32)ltac:(lia)eq_refl eq_refl).
Qed.
End QbAP.
Module QbAQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YKM:=(Yi guestFn_emit_transfer_log).
Import Qax QcG Qco Qmd QbL Qfl QfE Qao Qdm QbAO QbAN QHG QaT Qnq Qbb Qacp Qpm Qbt QZ QU Qaw QnV Qad.
Import finite_map.
Import lemmas.
Local Definition YfCD(off:N):exp 64:=if off=?0 then Var Local(strlit "topics")else increment(strlit "topics")(n2w off).
Local Definition copy_at off src len:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[YfCD off;src;Const(n2w len)].
Local Definition zero_at off len:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[YfCD off;Const(n2w len)].
Local Example topic_calls:collect_sites YfC7 YKM=[copy_at 0(Var Global(strlit "transfer_topic"))32;zero_at 32 12;copy_at 44(Var Local(strlit "sender"))20;zero_at 64 12;copy_at 76(Var Local(strlit "recipient"))20].
Proof. reflexivity. Qed.
Local Lemma YfCE {F}(s:state 64 F)base off:Ya s(strlit "topics")base ->eval s(YfCD off)=Some(ValWord(base+n2w off)%w).
Proof. intros Ptr;unfold YfCD;destruct(N.eqb_spec off 0)as[->|Diff];[rewrite(proj1 WORD_ADD_0);exact Ptr|exact(Ybe _ _ _ _ Ptr)]. Qed.
Local Example topic_decls:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)) /\
FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YfCF {F}(x z:state 64 F)src off size body ls rt v a base:code x=Yh ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yz ->off+size<=96 ->entry_call x(strlit "memcpy")[YfCD off;src;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(dst& -> &Addr&D).
destruct(Ydl x _ _ _ _ _ _ _ _ 2%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(n&_&Len&Nw).
rewrite(YfCE x base off Ptr)in Addr;injection Addr as<-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as<-.
change(w2n Yz)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(YXF _ z _ size v D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run);left;lia.
Qed.
Local Lemma YfCG {F}(x z:state 64 F)off size body ls rt v a base:code x=Yh ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yz ->off+size<=96 ->entry_call x(strlit "memzero")[YfCD off;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(dst& -> &Addr&D).
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(n&_&Len&Nw).
rewrite(YfCE x base off Ptr)in Addr;injection Addr as<-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as<-.
change(w2n Yz)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(en:=set_locals ls(dec_clock x))in*.
assert(Below:w2n a+8<=w2n(base+n2w off)%w)by lia.
pose proof(YdBy en(base+n2w off)%w size a D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia) (or_introl Below))as Sep.
exact(Yg3(Yi guestFn_memzero)en a C Sep(_,en)(reached_root _ _)eq_refl _ _ Run).
Qed.
Theorem YfCH {F}(en x z:state 64 F)floor q f args body ls rt v a:code en=Yh ->YaJ floor(globals en) ->lreach YKM en q x ->YfC7 q=true ->YN q f args ->entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->w2n a+8<=floor ->memory z a=memory x a.
Proof.
intros C Floor Site Mark Here Enter Run Low.
destruct(proj1(proj2(YfC9 en x floor q C Floor Site))Mark)as(base&Ptr&Bound&High).
pose proof(Yc2 _ _ _ _ C Site)as Cx.
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite topic_calls in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]];destruct Here as[Fname Arg];subst f args.
all:first[refine(YfCF x z _ _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia|refine(YfCG x z _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia].
Qed.
End QbAQ.
Module QbAR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbH Qdk QaS Qf4 Qad Qip QmG Qae QQ Qat QaE Qmf Qak QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import QkP ProtectedGlobal Qa2 QbX QcN QaR Qbo QsU QjA QZ QY Qab.
Import Parameters.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Abbreviation append:=(Yi guestFn_log_append).
Local Definition helpers:=map strlit["memcpy";"memzero";"bswap64";"st_be32";"st_be64";"u256_to_be32";"u256_is_zero";"lst_push";"log_append"].
Local Definition table:=fold_left Yqn helpers YMp.
Local Definition YfCI:=map strlit["bs";"ts";"bal_accounts";"bal_idx_accts"].
Local Example log_effects:forallb(fun p=>arena_check table p&&forallb(fun k=>call_global_check k(preserves_key k 8)p)YfCI)[emitter;append]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfCJ {F}(s t:state 64 F)b hp ret:List.In b[emitter;append] ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(b,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->exists top,table_heap_frame s t hp top/\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts").
Proof.
intros In M Ptr Al Limit E Words;pose proof log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena&Keys).
assert(Frontier:@Y7c(YaJ(w2n hp))F b).
{ refine(YpQ _(YsP(w2n hp))_ _ _ Arena).
exact(YoE Yqn(@YsC(YaJ(w2n hp))F)
(@YCP(YaJ(w2n hp))(YsP(w2n hp))F)helpers YMp(YbJD(w2n hp))). }
assert(Alignment:@Y7c YER F b).
{ refine(YpQ _ Y82 _ _ _ Arena).
exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)helpers YMp YbkA). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top&End&Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w&W&Alw);rewrite End in W;injection W as<-.
assert(Names:forall k,List.In k YfCI ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbI k _(Ybx k 8)_(proj1(forallb_forall _ _)Keys k K)s t _(proj1 M)E). }
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exists top;split;[constructor|split];try assumption;apply Names;cbn;tauto.
Qed.
Import Qap QU Qaf.
Import lemmas.
End QbAR.
Module QbAS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YKM:=(Yi guestFn_emit_transfer_log).
Import Qax QcG Qco Qmd QbL Qfl QfE Qao Qdm QbAO QbAN QHG QaT Qnq Qbb Qacp Qpm Qbt QZ QU Qaw QnV Qad.
Import finite_map.
Import lemmas.
Import QQB QaG QbG QdN Qbn QbAP QbAQ QbAR QaEo QcN QaR Qbo Qae QpQ QhC Qfb QdT QY QjA QsU QfI Qah Qac QQ.
Import Parameters.
Local Abbreviation append:=(Yi guestFn_log_append).
Local Definition names:=map strlit["u256_is_zero";"alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition allows f:=existsb(fun k=>bool_decide(k=f))names.
Local Definition leaf q:=Yqe q||YfBz q.
Local Example log_checked:YeN leaf allows YKM=true/\forallb YeH names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yh(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yi guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Yb9n:collect_sites YfC8 YKM=[Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "amount");Var Local(strlit "data")]].
Proof. reflexivity. Qed.
Definition YfCK {F}(en:state 64 F):=forall q x args b ls rt,lreach YKM en q x ->YN q(strlit "log_append")args ->entry_call x(strlit "log_append")args b ls rt ->let call:=set_locals ls(dec_clock x)in exists ev log l data,b=append/\Ya call(strlit "e")ev/\Ya call(strlit "log")log/\
Yj call ev 88=Word l/\Yj call l 0=Word data/\Yj call l 8=Word(n2w 0) /\Yj call l 16=Word(n2w 4) /\
scratchStart<=w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev.
Theorem YfCL {F}(en t:state 64 F)hp ret:mapped en ->YhR en(strlit "vm_system_address") ->Yo en hp ->w2n hp<=w2n Yz ->YfCK en ->evaluate(YKM,en)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros M Sys H Max Layout Run a Low.
assert(Floor:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 F=>memory x a=memory en a).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y).
{ intros x y D Prev;unfold P in*;now rewrite(f_equal fst D:memory y=memory x). }
refine(YevR YKM en P Same leaf allows _ _ YKM(proj1 log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+exact(ProofBatch0063.QhC.YdiD YKM en P Same(proj1 M)q Pure).
+intros x r y At Prior Ex Flow;unfold P in*;rewrite(YfCC en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(k&K&Eq);apply bool_decide_spec in Eq;subst k.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
destruct(YcD x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 log_checked)f K)Enter Ex Flow)as(value& ->).
unfold P in*;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct Enter as(vs&_&L&_);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@Ytn F 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+destruct Enter as(vs&_&L&_);rewrite C in L;exact(f_equal(fun m=>m a)(Ybn4 vs b ls rt(dec_clock x)y value L C Ex)).
+refine(YfCH en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
+refine(YfCH en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
+assert(Mark:YfC8 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(proj2(proj2(YfC9 en x(w2n hp)q(proj1 M)Floor At))Mark)as(data&D&B&High).
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite Yb9n in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter encode_decl eq_refl eq_refl)as(out& -> &Ep&Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as<-.
apply(proj2(YdPA(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yz);lia)Ex));left;lia.
+destruct(Layout q x args b ls rt At Here Enter)as(ev&log&l&data& -> &Ev&Lg&L&D&N&Cap&Above&Gap&Span).
apply(YcMp(set_locals ls(dec_clock x))y ev log l data(n2w 0)(n2w 4)value C Ev Lg L D N Cap ltac:(vm_compute;reflexivity)Ex a).
*intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);change(w2n Yz)with scratchStart in Max;lia.
*rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst a;change(w2n Yz)with scratchStart in Max;lia.
Qed.
Import Q75 QcN.
Theorem YfCM {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YhR en(strlit "vm_system_address") ->YfCK en ->evaluate(YKM,en)=(Some(panSem.Return ret),t) ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg M Init Owned Room Before Sys Layout Run.
pose proof(proj1 Init)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(YfCL en t h ret M Sys Ptr Max Layout Run)as Words.
destruct(YfCJ en t YKM h ret(or_introl eq_refl)M Ptr Al Max Run Words)as(top&Frame&Names&Ix).
split;[exact(YgM en t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M Init Owned Room Frame Names Ix)|].
intros a A;apply Words;pose proof(Before a A);pose proof(Fits _ _ Owned);lia.
Qed.
End QbAS.
