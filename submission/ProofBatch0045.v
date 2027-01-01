From Candidate Require Import ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0044 ProofBatch0003 ProofBatch0029 ProofBatch0040 ProofBatch0037 ProofBatch0002 ProofBatch0001 ProofBatch0004 ProofBatch0028 ProofBatch0032 ProofBatch0033 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0026 ProofBatch0010 ProofBatch0025 ProofBatch0034 ProofBatch0030 ProofBatch0006 ProofBatch0023 ProofBatch0013 ProofBatch0021 ProofBatch0017 ProofBatch0041 ProofBatch0009 ProofBatch0042 ProofBatch0011 ProofBatch0014 ProofBatch0022 ProofBatch0018 ProofBatch0043 ProofBatch0038 ProofBatch0008 ProofBatch0027 ProofBatch0031 ProofBatch0019 ProofBatch0020 ProofBatch0015.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module Q6m.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import QU.
Import Parameters.
Import Q57 Qax.
Lemma YcIq {F}(s t:state 64 F)hp nib nlen child ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 2) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C Hp Nib Nlen Ch Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(Yd8 _ _(n2w 56)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&ChE);destruct(YcG4 entry u hp nib nlen child ret Nd Ni Nl ChE Tail)as(Kind&Field).
exact(conj Kind Field).
Qed.
End Q6m.
Module QaL7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qa4.
Example key_preserves_workspaces:call_global_check(strlit "mpt_key_scratch")(preserves_key(strlit "mpt_key_scratch")16)(Yh guestFn_mpt_nibble_key)=true/\ call_global_check(strlit "mpt_hash_scratch")(preserves_key(strlit "mpt_hash_scratch")16)(Yh guestFn_mpt_nibble_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaL7.
Module QZr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QKX.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX.
Import QaM.
Definition YxP:=match YQ2 with Dec _ _ _(Seq arm _)=>arm|_=>panLang.Skip end.
Lemma YcIr {F} k sh f args q(s t:state 64 F)ret:evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(Some(panSem.Return ret),last) /\t=YcX s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End QZr.
Module QaL8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM QdH QZr.
Definition Ys5:=match YxP with If _ _ p=>p|_=>panLang.Skip end.
End QaL8.
Module QAr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Qsr.
Inductive trie_block_kind:=hashed_block|leaf_block|extension_block|branch_block.
Definition Yc6 kind:N:=match kind with hashed_block=>32|leaf_block=>64|extension_block=>56|branch_block=>176 end.
Definition Ynl kind:word 64:=n2w(match kind with hashed_block=>0|leaf_block=>1|extension_block=>2|branch_block=>3 end).
Definition YjO(limit:N)(live:word 64->Prop)(kind:word 64->trie_block_kind):= (forall n,live n ->w2n n+Yc6(kind n)<=limit) /\ (forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kind a)<=w2n b \/w2n b+Yc6(kind b)<=w2n a).
Definition Ygy(kinds:word 64->trie_block_kind)base newkind n:=if decide(n=base)then newkind else kinds n.
Lemma YcIs live kinds base hi k:YjO(w2n base)live kinds ->w2n base+Yc6 k<=hi ->YjO hi(fun x=>live x \/x=base)(Ygy kinds base k).
Proof.
intros(Fit&Sep)Room;assert(Old:forall n,live n ->Ygy kinds base k n=kinds n).
{ intros n In;unfold Ygy;destruct(decide _)as[->|];[|reflexivity].
specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia. }
assert(New:Ygy kinds base k base=k)by(unfold Ygy;destruct(decide _);congruence).
split.
- intros n[In| ->];[rewrite Old by exact In;specialize(Fit _ In);lia|now rewrite New].
- intros a b[A| ->] [B| ->]Ne;[rewrite !Old by assumption;exact(Sep a b A B Ne)|rewrite Old,New by assumption;left;exact(Fit a A)|rewrite New,Old by assumption;right;exact(Fit b B)|contradiction].
Qed.
Definition Y4A kinds live a:=exists n:word 64,live n/\(a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=QyY.slot_address n i|_=>False end).
Definition YET(live:word 64->Prop) (kind:trie_block_kind) (m:YxU)n:=match kind with|extension_block=>YfX live(theWord(m(n+n2w 48)%w)) |branch_block=>forall i,i<16 ->YfX live(Ylm m n i)|_=>True end.
Definition Ylx(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=Y4A kinds live;holds:=fun m=>forall n,live n ->theWord(m n)=Ynl(kinds n) /\YET live(kinds n)m n|}.
intros m m' Same Graph n In;destruct(Graph n In)as(Tag&Edges);split;[rewrite Same;[exact Tag|exists n;tauto]|].
destruct(kinds n)eqn:Kind;cbn[YET]in*;try exact I.
- rewrite Same;[exact Edges|exists n;split;[exact In|right;rewrite Kind;reflexivity]].
- intros i Lt;unfold Ylm;rewrite Same;[exact(Edges i Lt)|exists n;split;[exact In|right;rewrite Kind;exists i;auto]].
Defined.
Lemma YcIt limit kinds live m:YjO limit live kinds ->holds(Ylx kinds live)m ->YcG6 limit m live.
Proof.
intros(Fit&_)Graph n In;destruct(Graph n In)as(Tag&Edges);specialize(Fit n In);rewrite Tag.
destruct(kinds n);cbn[Yc6 YET]in*;split;[lia| |lia| |lia| |lia|];split;first[discriminate|intros;split;assumption|intros _ Bad;exfalso;apply Bad;reflexivity|intros Bad;exfalso;apply Bad;reflexivity|intros _ _ Bad;exfalso;apply Bad;reflexivity].
Qed.
End QAr.
Module QaL9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QyY Qaa.
Import Parameters.
Import QoR Qmh QgM.
Import QaX QAT QbX QAr Qmh Qgh QaB.
Lemma YcIu k n(a:word 64):w2n n+Yc6 k<=dimword 64 -> (a=n \/match k with extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=QyY.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n n+Yc6 k.
Proof.
intros Fit[->|Edge];[destruct k;cbn;lia|];destruct k;cbn[Yc6]in*;try contradiction.
- subst a;rewrite Yq by lia;lia.
- destruct Edge as(i&Lt& ->);unfold QyY.slot_address;rewrite Yq by lia;lia.
Qed.
Lemma YcIv limit kinds live n:limit<=dimword 64 ->YjO limit live kinds ->live n ->kinds n=leaf_block ->YiR(cells(Ylx kinds live))(fun a=>a=(n+n2w 48)%w \/a=(n+n2w 56)%w).
Proof.
intros Lim(Fit&Sep)In K a(b&Is&Edge)W.
pose proof(Fit n In)as Ncap;rewrite K in Ncap;cbn[Yc6]in Ncap.
destruct(decide(b=n))as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|[]];destruct W as[Eq|Eq];apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- pose proof(YcIu(kinds b)b a ltac:(specialize(Fit b Is);lia)Edge)as Range.
destruct(Sep b n Is In Ne)as[Before|After];try rewrite K in After;cbn[Yc6]in*;destruct W as[->| ->];rewrite Yq in Range by lia;lia.
Qed.
Definition YcIw:=Seq(panLang.Store(increment(strlit "node")(n2w 48))(Var Local(strlit "vptr"))) (Seq(panLang.Store(increment(strlit "node")(n2w 56))(Var Local(strlit "vlen")))(panLang.Return(Var Local(strlit "node")))).
Theorem YcIx {F}(s t:state 64 F)limit kinds live n ptr len ret:limit<=dimword 64 ->YjO limit live kinds ->live n ->kinds n=leaf_block ->holds(Ylx kinds live)(memory s) ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcIw,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\globals t=globals s/\holds(Ylx kinds live)(memory t).
Proof.
intros Lim Blocks In K Own N P L E;unfold YcIw in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(YmR v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
eapply(Y7K(Ylx kinds live)_(memory s)(memory v));[|exact(YcIv limit kinds live n Lim Blocks In K)|exact Own].
intros a No;rewrite S2,S1;repeat destruct(decide _);intuition congruence.
Qed.
End QaL9.
Module Q3P.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qwp Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Qwp QGF Qbe QTQ QAr.
Definition YcIy {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcGF h root sec)(memory s) /\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root.
Lemma YcIz {F}(s:state 64 F)h:YcIy s h ->YcIb s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Handle&Blocks&Graph&Child).
exists hp,out,dst,root,sec,live;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj Handle(conj(YcIt _ _ _ _ Blocks Graph)Child))))))))).
Qed.
End Q3P.
Module QaLA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ QgF.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QGF QAr QaL9.
Lemma YcJ0 hp kinds live out:YjO(w2n hp)live kinds -> (forall n,live n ->Yg2 out<=w2n n) ->owned_below(Ylx kinds live)hp/\YzR(Ylx kinds live)YcZ YcY out.
Proof.
intros(Fit&_)Above.
assert(Range:forall a,cells(Ylx kinds live)a ->Yg2 out<=w2n a/\w2n a+8<=w2n hp).
{ intros a(n&In&Edge);specialize(Fit n In);specialize(Above n In).
destruct(YcIu(kinds n)n a ltac:(pose proof(w2n_lt hp);lia)Edge);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YcGN;intros a R;exact(proj1(Range a R))].
Qed.
End QaLA.
Module QaLB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qmh QgM.
Import QaX QAT QbX QAr Qmh Qgh QaB QaL9.
Theorem YcJ1 {F}(s t:state 64 F)n ptr len ret:Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcIw,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\globals t=globals s/\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros N P L E;unfold YcIw in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(YmR v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
intros a A B;change(memory v a=memory s a);rewrite S2,S1;repeat destruct(decide _);congruence.
Qed.
End QaLB.
Module Qwu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaL9 Qs0 Qax.
Definition YQI:=match Yh guestFn__insert_into_leaf with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Lemma YcJ2 {F} g p(s t:state 64 F)ret:evaluate(If g p panLang.Skip,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);discriminate].
Qed.
Theorem YcJ3 {F}(s t:state 64 F)limit kinds live n ptr len ret:code s=Yi ->limit<=dimword 64 ->YjO limit live kinds ->live n ->kinds n=leaf_block ->holds(Ylx kinds live)(memory s) ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\globals t=globals s/\holds(Ylx kinds live)(memory t).
Proof.
intros C Lim Blocks In K Graph Nd P L Run;apply YcJ2 in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Tail& ->).
apply YcJ2 in Tail;rewrite C in Look.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YcIx entry u limit kinds live n ptr len ret Lim Blocks In K ltac:(rewrite Gz;exact Graph) (V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Tail)as(R&G&Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|exact Post]].
Qed.
End Qwu.
Module QaLC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Qs0 Qax QaLB Qwu.
Theorem YcJ4 {F}(s t:state 64 F)n ptr len ret:code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\globals t=globals s/\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros C Nd P L Run;apply YcJ2 in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Tail& ->).
apply YcJ2 in Tail;rewrite C in Look.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YcJ1 entry u n ptr len ret(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Tail)as(R&G&Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|]].
intros a A B;change(memory u a=memory s a);rewrite(Post a A B),Gz;reflexivity.
Qed.
End QaLC.
Module QaLD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qax.
Import QAr QaL9 Q5A Q0W.
Lemma YcJ5 live more k m n:(forall x,live x ->more x) ->YET live k m n ->YET more k m n.
Proof.
intros Grow Edges;destruct k;cbn[YET]in*;try exact I.
- destruct Edges as[Zero|In];[left;exact Zero|right;now apply Grow].
- intros i Lt;destruct(Edges i Lt)as[Zero|In];[left;exact Zero|right;now apply Grow].
Qed.
Lemma YcJ6 {F}(s t:state 64 F)base kinds live k ret:YjO(w2n base)live kinds ->holds(Ylx kinds live)(memory s) ->Y5q s t base(Yc6 k)ret ->theWord(memory t base)=Ynl k ->YET(fun x=>live x \/x=base)k(memory t)base ->let next:=Yac base(n2w(Yc6 k))in let more:=fun x=>live x \/x=base in let ks:=Ygy kinds base k in YjO(w2n next)more ks/\holds(Ylx ks more)(memory t).
Proof.
intros Bounds Old(_&Room&Limit&G&Outside)Tag Edges next more ks.
pose proof(YcIs live kinds base(w2n next)k Bounds Room)as B;split;[exact B|].
assert(Kept:holds(Ylx kinds live)(memory t)).
{ apply(holds_local _(memory s)(memory t));[|exact Old].
intros a(n&In&Edge);destruct Bounds as(Fit&_);specialize(Fit n In).
pose proof(YcIu(kinds n)n a ltac:(pose proof(w2n_lt base);lia)Edge)as Range;apply Outside;left;lia. }
intros n[In| ->].
- assert(Ne:n<>base)by(intro Eq;subst;destruct Bounds as(Fit&_);specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia).
unfold ks,Ygy;destruct(decide _)as[Bad|_];[contradiction|].
destruct(Kept n In)as(T&E);split;[exact T|eapply YcJ5;[intros;left;eassumption|exact E]].
- unfold ks,Ygy;destruct(decide _)as[_|Bad];[exact(conj Tag Edges)|contradiction].
Qed.
Theorem YcJ7 {F}(start s t:state 64 F)base kinds live nib nlen ptr len ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->YjO(w2n base)live kinds ->holds(Ylx kinds live)(memory s) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=base in let ks:=Ygy kinds base leaf_block in YjO(w2n(Yac base(n2w 64)))more ks/\holds(Ylx ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl V L E;destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&Hp&_&Lim&_).
rewrite Ptr in Hp;injection Hp as<-;pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
apply(YcJ6 s t base kinds live leaf_block ret Blocks Graph(Y5G s t base ret C Ptr Lim Sc E));[rewrite(YcIp s t base nib nlen ptr len ret C Ptr Ni Nl V L E);reflexivity|exact I].
Qed.
End QaLD.
Module QaLE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Qax.
Import QAr Q0W Qsr QaLD Q6l Q6m QaKZ QdS.
Theorem YcJ8 {F}(start s t:state 64 F)base kinds live ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->YjO(w2n base)live kinds ->holds(Ylx kinds live)(memory s) ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=base in let ks:=Ygy kinds base branch_block in YjO(w2n(Yac base(n2w(Yc6 branch_block))))more ks/\holds(Ylx ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Run;destruct(YN3 start s(Yh guestFn_node_new_branch)M B eq_refl At)as(hp&Hp&_&Lim&Al).
rewrite Ptr in Hp;injection Hp as<-;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcER s t base ret C Ptr Lim Al Run)as(Tag&Kids).
apply(YcJ6 s t base kinds live branch_block ret Blocks Graph(YaGj s t base ret C Ptr Lim Al Run));[rewrite Tag;reflexivity|].
intros i Lt;left;unfold Ylm,QyY.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Kids by lia;reflexivity.
Qed.
Theorem YcJ9 {F}(start s t:state 64 F)base kinds live nib nlen child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->YjO(w2n base)live kinds ->holds(Ylx kinds live)(memory s) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->YfX live child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=base in let ks:=Ygy kinds base extension_block in YjO(w2n(Yac base(n2w(Yc6 extension_block))))more ks/\holds(Ylx ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl Ch Valid Run;destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp&Hp&_&Lim&Al).
rewrite Ptr in Hp;injection Hp as<-;pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YcIq s t base nib nlen child ret C Ptr Ni Nl Ch Run)as(Tag&Link).
apply(YcJ6 s t base kinds live extension_block ret Blocks Graph(YaAN s t base ret C Ptr Lim Sc Run));[rewrite Tag;reflexivity|].
cbn[YET];rewrite Link;exact(YcGD live base child Valid).
Qed.
End QaLE.
Module QaLF.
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
Import QN QT QU QaM Qda Qbg QaN QJ QQ Qad Qbf QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaj QaM QgI QaA QaHM QaGo Qac QaB Qad Qae Qdd QZ QaGp QaGi QaGa Q1U QaGh Qa00.
Theorem YcJA {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybzr s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate(Ybzr,s)=(Some(panSem.Return ret),t) ->exists u last wit,reached QG.entry_call start Ybzq u/\evaluate(Ybzq,u)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals u=globals s/\Ya u(strlit "p")p/\Ya u(strlit "o_npr")(n2w 16) /\ Ya u(strlit "o_wit")wit/\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit/\ Ya u(strlit "len")n/\w2n wit<=w2n n.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaG Ybzs Ybzt s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybzc s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
assert(WitBound:w2n wit<=w2n n).
{ destruct(YbP _ _ _ _ _ Check Logic.I)as(vs&pc&ls&sh&val&z&A&Look&Call&_&Z).
rewrite Args in A;injection A as<-.
unfold lookup_code in Look;rewrite C,offsets_lookup in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybza entry z scratch(n2w 16)n 2 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(value&Cell&_&Hi).
pose proof(Ybz9 entry z _ C Call)as Data.
change(memory s(scratch+n2w 8)%w=panSem.Word value)in Cell.
rewrite Z in F1;change(memory z(scratch+n2w 8)%w=panSem.Word wit)in F1.
rewrite(f_equal fst Data:memory z=memory s),Cell in F1;injection F1 as<-;exact Hi. }
pose proof(YdJ _(Yb3 5)Ybzs eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "p")Ybzs eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybzt a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc1r _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Yc1r _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(YgT _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbzE 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YlY b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaS]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply YaS|split;[exact Bound|]].
split;[|exact WitBound].
unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|]].
unfold Ya;rewrite(QaN.Ybg(strlit "len")Ybzs eq_refl _ _ _ Check Logic.I);exact Len.
Qed.
End QaLF.
Module QaLG.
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
Import QN QT QU QaM QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaj QaM QgI QaGo Qad Qae QaGp QaLF.
Theorem YcJB {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybzr s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate(Ybzr,s)=(Some(panSem.Return ret),t) ->exists u last wit,reached QG.entry_call start Ybzq u/\evaluate(Ybzq,u)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals u=globals s/\Ya u(strlit "p")p/\Ya u(strlit "o_npr")(n2w 16) /\ Ya u(strlit "o_wit")wit/\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room Run.
destruct(YcJA start s t scratch p n si limit ret M R Sc Hp P Len Low Fit Room Run)as(u&last&wit&At&Eval&Data&G&Ptr&Npr&Wit&Bound&_).
exists u,last,wit;exact(conj At(conj Eval(conj Data(conj G(conj Ptr(conj Npr(conj Wit Bound))))))).
Qed.
End QaLG.
Module QaLH.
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
Import QaH3 Qae QaGu Qc6 QaS Qac.
Theorem YcJC {F}(start s t:state 64 F)si rq hp scratch ret:mapped start ->reached QG.entry_call start Yc0r s ->Ya s(strlit "si")si ->Yn s hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->w2n rq+80<=w2n hp ->w2n hp<=w2n Yy ->evaluate(Yc0r,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t) /\ (forall off,off<40 ->memory t(si+n2w off)%w=memory s(si+n2w off)%w) /\ (forall off,off+8<=80 ->memory t(rq+n2w off)%w=memory s(rq+n2w off)%w).
Proof.
intros M At Si H Sc Low Room Span Cap E.
assert(Bound:w2n hp<dimword 64)by apply w2n_lt.
split;[exact(Yqo _(Yts(w2n hp))_(decoder_heap_sound(w2n hp))Yc0r ltac:(vm_compute;reflexivity)s t _(path_mapped _ _ _ _ M At)ltac:(exists hp;split;[exact H|lia])E Logic.I)|].
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n si+40 \/w2n si+96<=w2n a) ->memory t a=memory s a).
{ intros a Above Below Sep;apply(Yc0s F start s t si a scratch ret M At);[|lia|exact Above|exact Sep|exact E].
split;[exact Si|];split;[intros key sh Bad;discriminate Bad|];split;[exact Sc|exists hp;auto]. }
split;intros off O;apply Keep;rewrite Yq by lia;lia.
Qed.
End QaLH.
Module QaLI.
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
Import QN QT QaM QJ QQ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qak QaGw QaH4 Qa4 QcA Qbl QfX Qae QaS Qac QaGr.
Lemma YcJD:prefix_target(YfK "rq") []Yc0J=Some Yc0N.
Proof. reflexivity. Qed.
Theorem YcJE {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yc0J,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp+80)(globals t).
Proof.
intros M H Cap E;destruct(Yhh _ _ _ _ YcJD _ _ _ _ _(reached_root _ _)E)as(b&last&Path&At&_&Run).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YbU(strlit "heap_ptr")_(YbM(strlit "heap_ptr")3) (before_mark(YfK "rq")Yc0J)ltac:(vm_compute;reflexivity)s pre _(proj1 M)Cut)as G.
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals b),G;exact H).
pose proof(Yc0t b last _ _ Yc03(n2w 80)hp ret eq_refl(path_mapped _ _ _ _ M At)Hb Cap Run)as Floor.
destruct(YsJ _ _ _ _ _ Path _ _ Run)as(z&Ez&Out);rewrite E in Ez;injection Ez as<-.
rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
End QaLI.
Module QaLJ.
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
Import QN QT QU Qaa QaM Qda Qbg Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaH3 Qae QaS Qac QaLH QLW QaGw QaLI QaGj Qdh QaO QaK Qa4.
Definition YcJF:=match find_binding(strlit "rq")Ybzf with Some q=>q|_=>panLang.Skip end.
Definition YcJG:list(exp 64):=[Op Add[loc "np";loc "o_rq"];Op Sub[loc "nlen";loc "o_rq"]].
Lemma YcJH(raw len:word 64)pc ls rt:lookup_code Yi(strlit "decode_requests")[ValWord raw;ValWord len]=Some(pc,(ls,rt)) ->pc=Yc0J/\ls=(FEMPTY|+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(Yc0J,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem YcJI {F}(start s t:state 64 F)si rq scratch raw len n ret(table:(word 64->word_lab 64)->word 64->Prop): (forall m m' ptr,table m ptr ->(forall off,off+8<=80 ->m'(ptr+n2w off)%w=m(ptr+n2w off)%w) ->table m' ptr) -> (forall(entry z:state 64 F)v,mapped entry ->Yn entry rq ->FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya entry(strlit "p")raw ->Ya entry(strlit "len")len ->evaluate(Yc0J,entry)=(Some(panSem.Return v),z) ->v=ValWord rq/\table(memory z)rq) ->mapped start ->reached QG.entry_call start YcJF s ->Ya s(strlit "si")si ->Yn s rq ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->w2n rq<=w2n Yy ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->extra.OPT_MMAP(eval s)YcJG=Some[ValWord raw;ValWord len] ->evaluate(YcJF,s)=(Some(panSem.Return ret),t) ->YaJ(w2n rq+80)(globals t) /\memory t(si+n2w 16)%w=panSem.Word(n2w n) /\memory t(si+n2w 32)%w=panSem.Word rq/\table(memory t)rq.
Proof.
intros Transport Decode M Site Si H Sc Low Room Hi Vh A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&Cont&Body& ->).
change(extra.OPT_MMAP(eval s)YcJG=Some vs)in Args;rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJH _ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Decode entry z val Ms H Sc eq_refl eq_refl Call)as(-> &Table).
destruct(YcJE entry z rq _ Ms H Hi Call)as(hp&Hz&Span&Bound).
assert(Addr:w2n(si+n2w 16)%w=w2n si+16)by(apply Yq;pose proof(w2n_lt rq);lia).
pose proof(Yc0P entry z scratch rq(si+n2w 16)%w _ Ms H Sc ltac:(lia)ltac:(lia)Hi Call)as Word.
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6)Yc0J eq_refl entry z _(proj1 Ms)Call);exact Sc. }
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Run).
lazymatch type of Put with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Sib:Ya b(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
destruct(YbT b u _(loc "rq")_ rq(Ybj _ _ _(n2w 32)Sib) (YaS _ _ _)Put)as(_&Ptr&Other).
destruct(Ybr _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start Yc0r u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(YcJC start u last si rq hp scratch ret M R ltac:(unfold Ya;rewrite Loc;exact Sib)ltac:(unfold Yn;rewrite Gl;exact Hz)ltac:(rewrite Gl;exact Sz)Low Room Span Bound Run)as((fin&Fg&Fin) &Fields&Rows).
assert(Slot:w2n(si+n2w 32)%w=w2n si+32)by(apply Yq;pose proof(w2n_lt rq);lia).
split;[exists fin;split;[exact Fg|lia]|].
split;[change(memory last(si+n2w 16)%w=panSem.Word(n2w n));rewrite Fields by lia;rewrite Other by(intro Eq;apply(f_equal w2n)in Eq;lia);exact(eq_trans Word Vh)|].
split;[change(memory last(si+n2w 32)%w=panSem.Word rq);rewrite Fields by lia;exact Ptr|].
change(table(memory last)rq);apply(Transport _ _ rq Table);intros off B;rewrite Rows by exact B;apply Other.
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaLJ.
Module QaLK.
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
Import QN QT QU Qaa QdV QaM Qda Qbg Qam QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaH3 Qac QLW QaGj QaO QaK QaLJ QaIa Q1U.
Import lemmas.
Lemma YcJJ(bytes:word 64)pc ls rt:lookup_code Yi(strlit "ssz_fixed_list_count") [ValWord bytes;ValWord(n2w 32);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->pc=Yh guestFn_ssz_fixed_list_count/\ls=(FEMPTY|+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 32)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem YcJK {F}(start s t:state 64 F)si vh rq ret:mapped start ->reached QG.entry_call start Ybzf s ->Ya s(strlit "si")si ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->w2n vh<=w2n rq ->w2n rq<=2^32 ->w2n si+96<dimword 64 ->evaluate(Ybzf,s)=(Some(panSem.Return ret),t) ->exists n u last,n=(w2n rq-w2n vh)/32/\n<=2^32/32/\reached QG.entry_call start YcJF u/\ evaluate(YcJF,u)=(Some(panSem.Return ret),last) /\globals last=globals t/\memory last=memory t/\ memory u(si+n2w 16)%w=panSem.Word(n2w n) /\globals u=globals s/\ forall k,k<>strlit "nvh" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M Site Si Vh Rq Ord Cap Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&Cont&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Rq,Vh in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJJ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(YbzB entry z val(n2w 32) (proj1 Ms)eq_refl ltac:(discriminate)Call)as Clean.
pose proof(Yc7A entry z(rq-vh)%w 32 val(proj1 Ms)eq_refl eq_refl ltac:(lia)Call)as Answer.
rewrite word_sub_w2n in Answer by(apply WORD_LS;exact Ord);subst val.
set(n:=(w2n rq-w2n vh)/32)in*.
destruct(Yc4 _ _ _ _ _ _ Body)as(b&P8&T8);destruct(Yc4 _ _ _ _ _ _ T8)as(c&P16&T16);destruct(Yc4 _ _ _ _ _ _ T16)as(u&P24&Run).
lazymatch type of P8 with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybr _ _ _ _ P8)as(Lb&Gb);destruct(Ybr _ _ _ _ P16)as(Lc&Gc);destruct(Ybr _ _ _ _ P24)as(Lu&Gu).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Lb;apply Yat;[discriminate|exact Si]).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;exact Sib).
assert(Nb:Ya b(strlit "nvh")(n2w n))by(unfold Ya;rewrite Lb;apply YaS).
destruct(YbT b c _(loc "nvh")_ _(Ybj _ _ _(n2w 16)Sib)Nb P16)as(_&W&_).
lazymatch type of T16 with evaluate(?p,c)=_=>assert(Rc:reached QG.entry_call start p c)by(eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ P8)]|exact(seq_right_run _ _ _ _ P16)])end.
assert(Ru:reached QG.entry_call start YcJF u)by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ P24)]).
assert(Saved:memory u(si+n2w 16)%w=memory c(si+n2w 16)%w).
{ eapply(YtE c u _ _ _(w2n si+24) (path_mapped _ _ _ _ M Rc)(Ybj _ _ _(n2w 24)Sic));[rewrite Yq by lia;lia|exact P24|rewrite Yq by lia;lia]. }
exists n,u,last;split;[reflexivity|];split;[unfold n;apply N.Div0.div_le_mono;lia|];split;[exact Ru|];split;[exact Run|].
split;[reflexivity|];split;[reflexivity|];split;[rewrite Saved;exact W|];split;[rewrite Gu,Gc,Gb;exact(f_equal snd Clean)|].
intros k Ne;rewrite Lu,Lc,Lb;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaLK.
Module QaLL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy Qbg QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ Qiv QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Qdo Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy Qdo QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QjB QaA QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj.
Theorem YcJL {F}(s t:state 64 F)scratch hp base len ret:mapped s ->Yn s hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(Yc0J,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\Yc7g(memory t)hp.
Proof.
intros M H Sc Room Fit P L Cap E;destruct(YaG Yc0K Yg5 s t ret eq_refl E)as(b&Gate&Rest).
destruct(YPV s b _ _(proj1 M)Gate)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&last&Init&Run& ->);injection Init as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
assert(No:@YaMa F(fun _=>False)request_loop)by(apply YaMb;intros x y v Run0;exact(Ys8(scratch_row Yc0L)eq_refl _ _ _ Run0)).
destruct(YdO request_loop(Seq Yc0M Yc0N)en last ret No Run)as(u&Scan&Rest2).
destruct(Yc07 Yc0L 5 scratch hp 0 en u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)Room Scan)as(_&Gu).
pose proof(YI _ _ _ _ Scan(M:mapped en))as Mu.
assert(Pe:Ya en(strlit "p")base)by(apply Yat;[discriminate|exact P]).
assert(Le:Ya en(strlit "len")len)by(apply Yat;[discriminate|exact L]).
pose proof(YhI(strlit "p")request_loop 0 eq_refl en base Pe)as Pu;pose proof(YhI(strlit "len")request_loop 0 eq_refl en len Le)as Lu;rewrite Scan,(proj1 WORD_ADD_0)in Pu,Lu.
destruct(YaG Yc0M Yc0N u last ret eq_refl Rest2)as(z&Check&Alloc).
pose proof(YdJ _(Yb3 4)Yc0M eq_refl u z _(proj1 Mu)Check)as Read.
assert(Hz:Yn z hp)by(unfold Yn;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gu;exact Sc).
pose proof(Yc7j u z scratch len(proj1 Mu)Su Lu Check)as Valid.
pose proof(proj1(Yy4 _ _ _ _ Check))as Lz.
exact(Yc7k z last scratch hp base len ret(YI _ _ _ _ Check Mu)Hz Fit ltac:(rewrite(f_equal snd Read:globals z=globals u);exact Su)ltac:(unfold Ya;rewrite Lz;exact Pu)ltac:(unfold Ya;rewrite Lz;exact Lu)Cap ltac:(rewrite(f_equal fst Read:memory z=memory u);exact Valid)Alloc).
Qed.
End QaLL.
Module QaLM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA QaJH QJ QaJI QaB Qbf QQ.
Theorem YcJM {F}(start s t:state 64 F)root scratch len(v:string->word 64)out:mapped s ->reached root start YcA4 s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->(forall k,In k YcA3 ->Ya s(strlit k)(v k)) ->w2n scratch+32<dimword 64 ->evaluate(YcA4,s)=(Some(panSem.Return out),t) ->exists u,reached root start YcA5 u/\mapped u/\locals u=locals s/\globals u=globals s/\ w2n(v "o_extra")<=w2n(v "o_txs") /\w2n(v "o_txs")<=w2n(v "o_wd") /\w2n(v "o_wd")<=w2n(v "o_bal") /\w2n(v "o_bal")<=w2n len/\ evaluate(YcA5,u)=(Some(panSem.Return out),t).
Proof.
intros M Site Sc L Vars Fit E;rewrite installed_offset_writes in E,Site.
destruct(YcA2 YcA3 0 _ s t scratch v out Sc Vars ltac:(change(w2n scratch+0+8*4<dimword 64);lia)E)as(b&Lb&Gb& (E0&E1&E2&E3&_) &_&Path&Run).
destruct(YaG Yc9z YcA5 _ _ _ eq_refl Run)as(u&Call&Tail).
pose proof(evaluate_code_invariant _ _ _ _ E)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code b=Yi)by(rewrite<-C2,C1;exact(proj1 M)).
pose proof(YcA1 b u scratch len _ _ _ _ C ltac:(rewrite Gb;exact Sc)ltac:(unfold Ya;rewrite Lb;exact L)E0 E1 E2 E3 Call)as(A&B&D&Z).
assert(R:reached root start YcA5 u)by(eapply reached_child;[exact(Path root start Site)|exact(seq_right_run _ _ _ _ Call)]).
assert(G:globals u=globals b).
{ pose proof(YdJ _(Yb3 5)Yc9z ltac:(vm_compute;reflexivity)b u None C Call)as Data;exact(f_equal snd Data). }
assert(Loc:locals u=locals b)by(destruct(YbP _ _ _ _ _ Call Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
assert(Mu:mapped u)by(pose proof(YI _ _ _ _ E M)as Mt;unfold mapped in*;destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_);rewrite<-(evaluate_code_invariant _ _ _ _ Tail),<-Dom;exact Mt).
exists u;repeat first[assumption|split|congruence].
Qed.
End QaLM.
Module QaLN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaM QgI QaO Qda QaK Qam QaGb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHm.
Definition YcJN:=match YbzJ with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma YcJO:Yc3s 64 YcJN.
Proof. repeat first[apply Yc3x;[lia|apply Yc3v|]|apply Yc3t]. Qed.
Theorem YcJP {F}(s t:state 64 F)pl wd len bal out:Ya s(strlit "pl")pl ->Ya s(strlit "nwd")wd ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->w2n pl+136<dimword 64 ->evaluate(YbzJ,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 56)%w=panSem.Word wd/\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w.
Proof.
intros P W L B Fit E;destruct(Yc4 _ _ _ _ _ _ E)as(u&P48&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(v&P56&Bal).
destruct(Yc4 _ _ _ _ _ _ Bal)as(y&P64&Final).
destruct(Yc4 _ _ _ _ _ _ Final)as(z&P72&Header).
pose proof(proj1(Ybr _ _ _ _ P48))as U;pose proof(proj1(Ybr _ _ _ _ P56))as V;pose proof(proj1(Ybr _ _ _ _ P64))as Y;pose proof(proj1(Ybr _ _ _ _ P72))as Z.
assert(Slots:forall st:state 64 F,locals st=locals s ->forall k w,Ya s k w ->Ya st k w)by(intros st K k w;unfold Ya;rewrite K;auto).
destruct(YbT u v _(loc "nwd")_ wd(Ybj _ _ _ _(Slots u U _ _ P))(Slots u U _ _ W)P56)as(_&A&_).
assert(D:eval y(Op Sub[loc "len";loc "o_bal"])=Some(ValWord(len-bal)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Y,V,U,L,B;reflexivity).
destruct(YbT y z _ _ _ _(Ybj _ _ _ _(Slots y ltac:(congruence)_ _ P))D P72)as(_&C&_).
pose proof(proj2(proj2(YcJO F v t pl wd out(Slots v ltac:(congruence)_ _ P)(Slots v ltac:(congruence)_ _ W)Fit Bal)))as Keep56.
pose proof(proj2(proj2(Yc3z F z t pl wd out(Slots z ltac:(congruence)_ _ P)(Slots z ltac:(congruence)_ _ W)Fit Header)))as Keep72.
split;[rewrite Keep56|rewrite Keep72];auto;left;rewrite Yq by lia;lia.
Qed.
End QaLN.
Module QaLO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qax QaM QgI Qbg QaGb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHm QaIa Q1U QaJG QaLN.
Import lemmas.
Lemma YcJQ(bytes:word 64)pc ls rt:lookup_code Yi(strlit "ssz_fixed_list_count") [ValWord bytes;ValWord(n2w 44);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->pc=Yh guestFn_ssz_fixed_list_count/\ ls=(FEMPTY|+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 44)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem YcJR {F}(s t:state 64 F)pl len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n pl+136<dimword 64 ->evaluate(Yc9w,s)=(Some(panSem.Return out),t) ->out=ValWord pl/\globals t=globals s/\ memory t(pl+n2w 56)%w=panSem.Word(n2w(w2n(bal-wd)%w/44)) /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w/\ forall a,w2n a<w2n pl+48 \/w2n pl+136<=w2n a ->memory t a=memory s a.
Proof.
intros Code P L B W Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as<-.
rewrite Code in Look;destruct(YcJQ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbzB st z val(n2w 44)Code eq_refl ltac:(discriminate)Call)as Clean;pose proof(Yc7A st z(bal-wd)%w 44 val Code eq_refl eq_refl ltac:(lia)Call)as ->end.
set(cnt:=n2w(w2n(bal-wd)%w/44):word 64).
set(b:=set_var(strlit "nwd")(ValWord cnt)(set_locals(locals s)z)).
change(evaluate(YbzJ,b)=(Some(panSem.Return out),last))in Run.
assert(K:forall k w,k<>strlit "nwd" ->Ya s k w ->Ya b k w)by(intros k w Ne Hw;unfold b;apply Yat;[congruence|exact Hw]).
assert(Nw:Ya b(strlit "nwd")cnt)by apply YaS.
destruct(Yc40 F b last pl cnt out(K(strlit "pl")_ ltac:(discriminate)P)Nw Fit Run)as(Out&Gl&Keep).
destruct(YcJP b last pl cnt len bal out(K(strlit "pl")_ ltac:(discriminate)P)Nw(K(strlit "len")_ ltac:(discriminate)L) (K(strlit "o_bal")_ ltac:(discriminate)B)Fit Run)as(A&C).
split;[exact Out|];split;[exact(eq_trans Gl(f_equal snd Clean))|];split;[exact A|];split;[exact C|].
intros a S;exact(eq_trans(Keep a S)(f_equal(fun obs=>fst obs a)Clean)).
Qed.
End QaLO.
Module QaLP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaM QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJG QaLO QaJ7 Qhu.
Import lemmas.
Theorem YcJS {F}(s t:state 64 F)pl hp scratch arr n len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->Yc9V(memory s)pl 24 ->memory s(pl+n2w 32)%w=panSem.Word arr ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n hp ->Yc8n(memory s)arr n ->evaluate(Yc9w,s)=(Some(panSem.Return out),t) ->out=ValWord pl/\globals t=globals s/\Yc9W(memory t)pl hp scratch.
Proof.
intros Code P L B W Ord Cap Low Room(extra&Bound&Word)Ptr Count N Sep Span Sizes E.
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YcJR s t pl len bal wd out Code P L B W Fit E)as(Out&G&WCount&BCount&Keep).
split;[exact Out|];split;[exact G|];split;[exact Low|];split;[exact Room|].
assert(Early:forall off,off<48 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w)by(intros off H;apply Keep;left;rewrite Yq by lia;lia).
split;[exists extra;rewrite Early by lia;auto|].
split;[exists(w2n(bal-wd)%w/44);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.le_trans with(m:=w2n bal-w2n wd);[apply N.div_le_upper_bound;lia|lia]|exact WCount]|].
split;[exists(w2n(len-bal)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact BCount]|].
exists arr,n;rewrite !Early by lia;split;[exact Ptr|];split;[exact Count|];split;[exact N|];split;[intros Pos;specialize(Sep Pos);lia|];split;[exact Span|].
intros j J;destruct(Sizes j J)as(bytes&Limit&Cell);exists bytes;split;[exact Limit|rewrite Keep;[exact Cell|right]].
unfold Ynm;rewrite Yq by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
End QaLP.
Module QaLQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaM QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJG QaJF QaLO QaJ7.
Import lemmas.
Import QaLP QaGc QJ Qae Qc6 QaGu QaS Qad QQ.
Lemma YcJT {F} low:@Yb6z(YaJ low)F YbzM.
Proof. apply(Yqo _(Yts low)_(decoder_heap_sound low));vm_compute;reflexivity. Qed.
Theorem YcJU {F}(start s t:state 64 F)pl hp scratch base lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start YbzM s ->Yn s hp ->w2n hp<=w2n Yy ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->Yc9V(memory s)pl 24 ->evaluate(YbzM,s)=(Some(panSem.Return out),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\out=ValWord pl/\Yc9W(memory t)pl fin scratch.
Proof.
intros Ms M Site H Hi Low Room P Base Lo W B L O1 O2 Cap(extra&Bound&Extra)E.
pose proof(YcJT(w2n hp)s t _ M ltac:(exists hp;split;[exact H|lia])E I)as(fin&Hp&Final).
destruct(Yc9v s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Yc9x b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
assert(Early:memory u(pl+n2w 24)%w=panSem.Word(n2w extra)).
{ rewrite Untouched;[rewrite(Frame start Ms Site ltac:(lia));[exact Extra|rewrite Yq by lia;lia]| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
pose proof(Inherit(strlit "pl")pl ltac:(discriminate)P)as Pu.
pose proof(Inherit(strlit "len")len ltac:(discriminate)L)as Lu.
pose proof(Inherit(strlit "o_bal")bal ltac:(discriminate)B)as Bu.
pose proof(Inherit(strlit "o_wd")wd ltac:(discriminate)W)as Wu.
pose proof(proj1(proj2(YcJR u last pl len bal wd out C Pu Lu Bu Wu Fit End)))as G.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord fin))in Hp.
rewrite<-Gl,G,Gu,Top in Hp;injection Hp as<-.
destruct(YcJS u last pl top scratch arr n len bal wd out C Pu Lu Bu Wu O2 Cap Low ltac:(lia)ltac:(exists extra;auto)Ptr Count ltac:(lia)Sep(proj1 Space)Lens End)as(Out&_&Hash).
exists top;split;[unfold Yn;rewrite<-Gl,G,Gu;exact Top|];split;[lia|];split;[exact Out|rewrite<-Mem;exact Hash].
Qed.
End QaLQ.
Module QaLR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM QgI QaO Qda QaK Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaJI QaB QQ QaLQ Qae Qad QaJ7 Q13 QaGc QG.
Import lemmas.
Definition YcJV {F}(t:state 64 F)pl scratch out:=exists fin,Yn t fin/\w2n fin<=w2n Yy/\ out=ValWord pl/\Yc9W(memory t)pl fin scratch.
Definition YcJW:=match YcA5 with Seq g _=>g|_=>panLang.Skip end.
Theorem YcJX {F}(start s t:state 64 F)hp hash pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start YcA5 s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->evaluate(YcA5,s)=(Some(panSem.Return out),t) ->YcJV t pl hash out.
Proof.
intros Ms M Site H Hi Low Room P Base X Lo W B L A C D Cap E.
destruct(YaG YcJW _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YPV s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(Yc4 _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybr _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybr _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbT b z _ _ _ _(Ybj b _ _(n2w 24)Pb)V Count)as(_&Written&_).
assert(R:reached QG.entry_call start YbzM z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
refine(YcJU start z t pl hp hash base lo wd bal len out Ms(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))R ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Low Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap _ Run).
exists(w2n(lo-extra)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact Written].
Qed.
End QaLR.
Module QaLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM QgI Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1 QaGZ QJ QaJI QQ QaLM Qae Qad QG.
Import lemmas.
Import QaLR.
Definition payload_word {F}(s:state 64 F)(k:string):word 64:=match FLOOKUP(locals s)(strlit k)with|Some(Val(panSem.Word w))=>w|_=>n2w 0 end.
Definition YcJY {F}(s:state 64 F)(keys:list string):=forall k,In k keys ->exists w,Ya s(strlit k)w.
Lemma YcJZ {F}(s:state 64 F)keys:YcJY s keys ->forall k,In k keys ->Ya s(strlit k)(payload_word s k).
Proof. intros Env k H;destruct(Env k H)as(w&W);unfold payload_word;rewrite W;exact W. Qed.
Definition YcJa keys(p:prog 64):=forall F(start s t:state 64 F)hp hash scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->YcJY s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->YcJV t pl hash out.
Lemma YcJb:YcJa YcA3 YcA4.
Proof.
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(YcJZ s YcA3 Vars)as Ready.
destruct(YcJM start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(YcJX start u t hp hash pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap Run);apply T,Ready;cbn;auto.
Qed.
Lemma YcJc keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->YcJa(key::keys)p ->YcJa keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yyk _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcJY b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp hash scratch pl base len out Ms M R H Hi Low Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap New Tail).
Qed.
Definition YcJd:=match Ybz7 with Seq _ q=>q|_=>panLang.Skip end.
Theorem YcJe:YcJa[]YcJd.
Proof.
do 4(apply YcJc;[discriminate|discriminate|discriminate|]).
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
apply(YcJb F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn[YcA3 List.In]in*;tauto.
Qed.
End QaLS.
Module QaLT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qax QaM QgI QaO Qbg Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaB QQ Qae Qad Q13 QG.
Import lemmas.
Import QaLR QaLS Qer.
Lemma YcJf a e p:YcJa[]p ->YcJa[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybr _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp hash scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap ltac:(intros k Bad;contradiction)Run).
Qed.
Definition YcJg:=Yh guestFn_decode_payload.
Definition YcJh:=match YcJg with Seq g _=>g|_=>panLang.Skip end.
Definition YcJi:=match YcJg with Seq _ q=>q|_=>panLang.Skip end.
Definition YcJj:=match YcJi with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YcJk:YcJa[]YcJj.
Proof. apply YcJf,YcJf,YcJe. Qed.
Theorem YcJl {F}(start s t:state 64 F)hp hash scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcJg s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YcJg,s)=(Some(panSem.Return out),t) ->YcJV t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(YaG YcJh YcJi _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YPV s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcJi s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybd _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(YaoZ _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yac hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcJj b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(YcJk F start b last top hash scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaS|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End QaLT.
Module QaLU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT Qaa QaM QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaJ7.
Import lemmas.
Import Qhu.
Lemma YcJm mem mem' pl hp hp' scratch scratch':Yc9W mem pl hp scratch ->w2n hp<=w2n hp' ->w2n scratch'<=w2n scratch -> (forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n hp ->mem' a=mem a) ->Yc9W mem' pl hp' scratch'.
Proof.
intros(Low&Room&X&W&B&arr&n&A&Nw&Small&Sep&Span&Sizes)H S Frame.
assert(Field:forall off,off+8<=136 ->mem'(pl+n2w off)%w=mem(pl+n2w off)%w).
{ intros off F;apply Frame;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Count:forall off,off+8<=136 ->Yc9V mem pl off ->Yc9V mem' pl off).
{ intros off Bound(x&Xb&Xv);exists x;rewrite Field by exact Bound;auto. }
split;[lia|];split;[lia|];split;[apply(Count 24);[lia|exact X]|];split;[apply(Count 56);[lia|exact W]|];split;[apply(Count 72);[lia|exact B]|].
exists arr,n;rewrite !Field by lia;split;[exact A|];split;[exact Nw|];split;[exact Small|];split;[intros P;specialize(Sep P);lia|];split;[lia|].
intros j J;destruct(Sizes j J)as(bytes&Cap&Cell);exists bytes;split;[exact Cap|rewrite Frame;[exact Cell| |]];unfold Ynm;rewrite Yq by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
Definition Y4X(pl:word 64):word 64:=n2w(w2n pl-32).
Lemma YcJn pl:32<=w2n pl ->w2n(Y4X pl)+32=w2n pl.
Proof. intros Low;unfold Y4X;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt pl);lia);lia. Qed.
End QaLU.
Module QaLV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM QgI QaO Qda QaK Qbg Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QaJ7 QG.
Import lemmas.
Import QaLT QaLU QaGj QLW Qac Qa4 ProtectedGlobal.
Lemma YcJo(raw n:word 64)pc ls rt:lookup_code Yi(strlit "decode_payload")[ValWord raw;ValWord n]=Some(pc,(ls,rt)) ->pc=YcJg/\ls=(FEMPTY|+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord n)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(YcJg,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem YcJp {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->exists u last hp,reached QG.entry_call start Ybzf u/\evaluate(Ybzf,u)=(Some(panSem.Return ret),last) /\ memory t=memory last/\globals t=globals last/\Yn u hp/\w2n hp<=w2n Yy/\Ya u(strlit "si")si/\ FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl/\Yc9W(memory u)pl hp(Y4X pl) /\ (forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJo _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y4X pl)+32=w2n pl)by(apply YcJn;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcJl start entry z pl(Y4X pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybj inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybr _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6)YcJg eq_refl entry z _(proj1 Ms)Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold Yn;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold Ya;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(YcJm(memory z)_ pl hp hp(Y4X pl) (Y4X pl)Layout ltac:(lia)ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n)in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaLV.
Module QaLW.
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
Import QN QT QU QaM QJ QQ QaX QG Qae Qad QaJ7 QaLU QaLV QaGj QaH5 QaH3 QaS QaGu Qc6 Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcJq {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\memory t si=panSem.Word pl/\Yc9W(memory t)pl fin(Y4X pl).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E.
destruct(YcJp start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap A E)as(u&last&hp&At&Run&Mem&Gl&Hu&Bound&Siu&Su&Word&Layout&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Floor:YaJ(w2n hp)(globals last)).
{ exact(Yqo _(Yts(w2n hp))_(decoder_heap_sound(w2n hp))Ybzf ltac:(vm_compute;reflexivity)u last _ Mu ltac:(exists hp;split;[exact Hu|lia])Run Logic.I). }
destruct Floor as(fin&Hfin&Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(Yc0q F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1(proj2 Layout))as PlRoom.
exists fin;split;[unfold Yn;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(Yc0v start u last si ret At Siu Run)|].
rewrite Mem;split;[rewrite Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(YcJm(memory u)_ pl hp fin(Y4X pl)(Y4X pl)Layout ltac:(lia)ltac:(lia)).
intros a Above Fit;rewrite YcJn in Above by lia;apply Keep;[lia|exact Fit|right;lia].
Qed.
End QaLW.
Module QaLX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaA QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8.
Lemma YcJr mem pl lo hi scratch:w2n lo<=w2n hi ->Yc9W mem pl lo scratch ->Yc9W mem pl hi scratch.
Proof.
intros Le(Sc&Gap&A&B&C&txs&n&P&Nw&Cap&Low&Room&Sizes);split;[exact Sc|];split;[lia|];split;[exact A|];split;[exact B|];split;[exact C|].
exists txs,n;repeat split;try assumption;lia.
Qed.
Lemma YcJs {F}(s t:state 64 F)hp si pl ch scratch:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc9W(memory s)pl hp scratch ->evaluate(Yc8N,s)=(None,t) ->Yc6x s t hp scratch ch.
Proof.
intros M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc8H 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc8O s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc9Y en z hp pl ch scratch rv M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YcJt(mem:word 64->word_lab 64)(si ch scratch:word 64):=w2n scratch+32<=w2n si/\w2n si+40<=w2n ch/\exists pl rq n,mem(si+n2w 0)%w=panSem.Word pl/\ mem(si+n2w 16)%w=panSem.Word(n2w n) /\n<=2^32/\mem(si+n2w 32)%w=panSem.Word rq/\ w2n scratch+32<=w2n rq/\w2n rq+80<=w2n ch/\Yc7g mem rq/\Yc9W mem pl ch scratch.
Theorem YcJu {F}(s t:state 64 F)ch si out scratch ret:mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJt(memory s)si ch scratch ->evaluate(YVM,s)=(Some(panSem.Return ret),t) ->Yc6x s t ch scratch out.
Proof.
intros M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc8N Yc8M).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(Yc8v YVM s s t(strlit "mark")alloc ch ret M H(reached_root _ _)E)as(b&z&Site&Mb&Lb&Db&Alloc&End).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yc8u YVM s b z(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch ret Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&fin&At&Mc&Lc&Mem&Next&Gap&High&Body&End2).
set(next:=Yac ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
destruct(YaG Yc8N _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Here:reached YVM s Yc8M u)by(eapply reached_child;[exact At|apply seq_right_run;exact Hash]).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaf _ _ Keys YVM s _ _(proj1 M)eq_refl At))as K.
pose proof(YcJs c u next si pl ch scratch Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcJr _ _ ch);[lia|exact Inputs])Hash)as W.
assert(Save:forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a)by(intros a Old Sep;rewrite(W a ltac:(lia)Sep ltac:(left;exact Old)),Mc0;reflexivity).
assert(Field:forall off,off+8<=40 ->memory u(si+n2w off)%w=memory s(si+n2w off)%w).
{ intros off B;assert(A:w2n(si+n2w off)%w=w2n si+off)by(apply Yq;lia);apply Save;[lia|right;lia]. }
pose proof(proj1(Yy4 _ _ _ _ Hash))as L.
assert(Tu:Yc7g(memory u)rq)by(apply(Yc8G c u next scratch ch rq);[rewrite Mc0;exact Table|exact Sr|lia|left;exact Gr|exact W]).
pose proof(Yc9b s u fin ch si rq out scratch n ret M H Hi Sc Here ltac:(unfold Ya;rewrite L;exact Sic)ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact Oc)Ss Sr Gs Gr Fit Room ltac:(rewrite(Field 16 ltac:(lia));exact Cnt)Cap ltac:(rewrite(Field 32 ltac:(lia));exact Rq)Tu Tail)as Rest.
intros a Old Sep D;rewrite End,End2,(Rest a Old Sep D);exact(Save a Old Sep).
Qed.
End QaLX.
Module QaLY.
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
Import QN QT QU QaM Qda QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaH3 Qae QaGj QaLJ QaLK QaLL QaIi QaIr QaLU QaLW QaLV QaLX.
Import lemmas.
Theorem YcJv {F}(start s t:state 64 F)si pl scratch hash np lo vh rq len ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->Ya s(strlit "np")np ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->w2n lo<=w2n vh ->w2n vh<=w2n rq ->w2n rq<=w2n len ->w2n len<=2^32 ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\YcJt(memory t)si fin hash.
Proof.
intros M Site Si H Sc Gap Low Room Hi Np Lo Vh Rq Len A B C Cap E.
assert(Args:extra.OPT_MMAP(eval s)Ybzd=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]).
{ cbn[Ybzd extra.OPT_MMAP loc eval];rewrite Np,Lo,Vh;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Bound:w2n(vh-lo)%w<=2^32)by(rewrite word_sub_w2n by(apply WORD_LS;lia);lia).
destruct(YcJq start s t si pl scratch(np+lo)%w(vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)as(fin&Hfin&High&Out&Obj&Layout).
destruct(YcJp start s t si pl scratch(np+lo)%w(vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)as(u&last&hp&At&Run&Mt&Gt&Hu&Hcap&Siu&Su&Ptr&Initial&Vars).
assert(K:forall k w,k<>strlit "pl" ->Ya s k w ->Ya u k w)by(intros k w Diff;unfold Ya;rewrite Vars by exact Diff;auto).
destruct(YcJK start u last si vh rq ret M At Siu(K(strlit "o_vh")_ ltac:(discriminate)Vh) (K(strlit "o_rq")_ ltac:(discriminate)Rq)B ltac:(lia)ltac:(pose proof(w2n_lt pl);lia)Run)as(n&c&z&Size&Max&Stage&Tail&Gz&Mz&Stored&Gc&Vc).
assert(Values:forall k w,k<>strlit "nvh" ->k<>strlit "pl" ->Ya s k w ->Ya c k w)by(intros k w N P Word;unfold Ya;rewrite Vc by exact N;apply K;assumption).
assert(ArgRq:extra.OPT_MMAP(eval c)YcJG=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]).
{ cbn[YcJG extra.OPT_MMAP loc eval];rewrite(Values(strlit "np")_ ltac:(discriminate)ltac:(discriminate)Np), (Values(strlit "o_rq")_ ltac:(discriminate)ltac:(discriminate)Rq),(Values(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)Len);change(Some[ValWord(np+(rq+n2w 0))%w;ValWord(len-rq)%w]=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(proj1(proj2 Initial))as PlRoom.
destruct(YcJI start c z si hp scratch(np+rq)%w(len-rq)%w n ret Yc7g ltac:(intros m m' ptr T Keep;apply(Yc8F _ _ _ T);intros off Row;apply Keep;destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia)ltac:(intros en end0 rv Map Hp Sc0 P L Call;exact(YcJL en end0 scratch hp(np+rq)%w(len-rq)%w rv Map Hp Sc0 ltac:(lia)Hcap P L ltac:(rewrite word_sub_w2n by(apply WORD_LS;lia);lia)Call))M Stage(Values(strlit "si")_ ltac:(discriminate)ltac:(discriminate)Si)ltac:(unfold Yn;rewrite Gc;exact Hu)ltac:(rewrite Gc;exact Su)Gap ltac:(lia)Hcap Stored ArgRq Tail)as((top&Top&TopFit) &Nvh&Rp&Table).
unfold Yn in Hfin;rewrite Gt,<-Gz,Top in Hfin;injection Hfin as<-.
exists top;split;[unfold Yn;rewrite Gt,<-Gz;exact Top|];split;[exact High|];split;[exact Out|].
split;[exact Low|];split;[lia|];exists pl,hp,n;rewrite(proj1 WORD_ADD_0);split;[exact Obj|];rewrite Mt,<-Mz;split;[exact Nvh|];split;[lia|];split;[exact Rp|];split;[lia|];split;[lia|];split;[exact Table|].
rewrite Mz,<-Mt;refine(YcJm _ _ pl top top(Y4X pl)hash Layout ltac:(lia)_ ltac:(intros;reflexivity));pose proof(YcJn pl ltac:(lia));lia.
Qed.
End QaLY.
Module QaLZ.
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
Import QN QT QU QaM QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qad Qae QaHN QaLG QaHj QaHM QaJK QaLY QaLX.
Theorem YcJw {F}(start s t:state 64 F)scratch hash si p len(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc1t s ->Yn s si ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->evaluate(Yc1t,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\YcJt(memory t)si fin hash.
Proof.
intros M Site H Sc Gap Low Hi P L Fit Cap E.
destruct(Yc1u start s t scratch p len si limit ret M Site Sc H P L Fit E)as(u&R1&E1&G1&P1&L1&Fit1).
destruct(YcJB start u t scratch(p+n2w 2)%w(len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn;rewrite G1;exact H)P1 L1 Gap Hi Fit1 E1)as(a&t2&wit&R2&E2&D2&G2&Pa&O&W&Fit2).
destruct(Yc3n start a t2 scratch(p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn;rewrite G2,G1;exact H)Pa O W Gap Hi E2)as(b&t3&R3&E3&D3&G3&Room&Top&Sib&Np&NL).
destruct(Yc1s start b t3 si((p+n2w 2)+n2w 16)%w(wit-n2w 16)%w ret R3 Sib Np NL E3)as(o&t4&lo&vh&rq&R4&E4&D4&G4&Sio&Npo&NLo&Lo&Vh&Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(YcAA start o t4 scratch lo vh rq(wit-n2w 16)%w ret M R4 So ltac:(pose proof(w2n_lt si);lia)Lo Vh Rq NLo E4)as(c&R5&E5&L5&G5&A&B&C).
assert(K:forall k w,Ya o k w ->Ya c k w)by(intros k w;unfold Ya;rewrite L5;auto).
set(pl:=Yac si(n2w 96))in*.
destruct(YcJv start c t4 si pl scratch hash((p+n2w 2)+n2w 16)%w lo vh rq(wit-n2w 16)%w ret M R5(K _ _ Sio)ltac:(unfold Yn;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite G5;exact So)Gap Low Room Top(K _ _ Npo)(K _ _ Lo)(K _ _ Vh)(K _ _ Rq)(K _ _ NLo)A B C ltac:(lia)E5)as(fin&Hp&CapF&Out&Hash).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;exists fin;split;[unfold Yn;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|].
split;[exact CapF|];split;[exact Out|rewrite(f_equal fst Final:memory t=memory t4);exact Hash].
Qed.
End QaLZ.
Module QaLa.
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
Import QN QT QaM Qda QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaj QaM QgI Qac QLW Qad Qae QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaLZ QaGq QfC Qa01 QaHB QLW QxR.
Lemma YcJx {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Theorem YcJy input(start s t:state 64 HostMemory)base scratch hash ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\YcJt(memory t)si fin hash.
Proof.
intros M R Hp Sc Low Hash Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(YcJx _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YcJw start en end_ scratch hash si base(n2w(LENGTH input))si ret M EndR Hnew(eq_trans Snew Sc)ltac:(lia)ltac:(lia)Limit eq_refl eq_refl ltac:(unfold Yy6 in Space;lia)ltac:(change(w2n Yy)with 2952790016 in Limit;lia)Run)as(fin&HpFin&Bound&Out&Layout)end.
exists fin;split;[change(Yn last fin);unfold Yn;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(YcJt(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
End QaLa.
Module QaLb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr.
Definition Y0h:=match Yh guestFn__insert_into_leaf with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ p))))=>p|_=>panLang.Skip end.
End QaLb.
Module QaLc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr.
Import alignment.
Definition YcJz:=match Yh guestFn__insert_into_leaf with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End QaLc.
Module QaLd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QyY Qaa.
Import Parameters.
Import QoR Qmh QgM.
Import QaX QAT QbX QAr Qmh QaL9.
Lemma YcK0 limit kinds live n:limit<=dimword 64 ->YjO limit live kinds ->live n ->kinds n=branch_block ->YiR(cells(Ylx kinds live))(fun a=>a=(n+n2w 160)%w \/a=(n+n2w 168)%w).
Proof.
intros Lim(Fit&Sep)In K a(b&Is&Edge)W.
pose proof(Fit n In)as Ncap;rewrite K in Ncap;cbn[Yc6]in Ncap.
destruct(decide(b=n))as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|(i&Lt& ->)];destruct W as[Eq|Eq];apply(f_equal w2n)in Eq;unfold QyY.slot_address in Eq;rewrite !Yq in Eq by lia;lia.
- pose proof(YcIu(kinds b)b a ltac:(specialize(Fit b Is);lia)Edge)as Range.
destruct(Sep b n Is In Ne)as[Before|After];try rewrite K in After;cbn[Yc6]in*;destruct W as[->| ->];rewrite Yq in Range by lia;lia.
Qed.
Lemma YcK1 {F}(s u t:state 64 F)limit kinds live node key vk lk ptr len:limit<=dimword 64 ->YjO limit live kinds ->live node ->kinds node=branch_block ->holds(Ylx kinds live)(memory s) ->Ya s key node ->Ya s vk ptr ->Ya s lk len ->evaluate(panLang.Store(increment key(n2w 160))(Var Local vk),s)=(None,u) ->evaluate(panLang.Store(increment key(n2w 168))(Var Local lk),u)=(None,t) ->holds(Ylx kinds live)(memory t) /\globals t=globals s/\locals t=locals s/\ forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a.
Proof.
intros Limit Blocks In K Graph N V L A B.
destruct(header_store s u key node 160(Var Local vk)ptr N V A)as(Lu&Gu&M1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact N).
assert(Len:Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node 168(Var Local lk)len Nu Len B)as(Lt&Gt&M2).
assert(Frame:forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
{ intros a X Y;rewrite M2,M1;repeat destruct(decide _);congruence. }
split;[|exact(conj(eq_trans Gt Gu)(conj(eq_trans Lt Lu)Frame))].
eapply(Y7K(Ylx kinds live)_(memory s)(memory t));[|exact(YcK0 limit kinds live node Limit Blocks In K)|exact Graph].
intros a Ne;apply Frame;tauto.
Qed.
End QaLd.
Module QaLe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import Qf6 QaO.
Import asm.
Local Opaque evaluate.
Import QaFk QyY QAr.
Lemma YcK2 {F} branch delta(s t:state 64 F)node slot:Ya s(strlit "node")node ->eval s(child_address branch)=Some(ValWord slot) ->evaluate(Ybul(child_address branch)delta,s)=(None,t) ->Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")(theWord(memory s slot)).
Proof.
intros Node Addr E;destruct(Ypv _ _ _ _ E)as(u&Save&Body).
destruct(Ypv _ _ _ _ Body)as(v&Fetch&Tail).
destruct(Ypv _ _ _ _ Tail)as(z&Slot&Advance).
destruct(Ypv _ _ _ _ Advance)as(y&Level&Go).
destruct(assigned_value _ _ _ _ Go)as(gv&_& ->);destruct(assigned_value _ _ _ _ Level)as(lv&_& ->).
destruct(assigned_value _ _ _ _ Slot)as(sv&Address& ->).
destruct(assigned_value _ _ _ _ Fetch)as(cv&Read& ->).
destruct(Ybum _ _ _ Read)as(p&w&At&M& ->).
rewrite Ybun,At in Address;injection Address as<-.
rewrite(YMR _ _ _ _ _ Node Save)in*.
assert(P:p=slot).
{ assert(H:eval(set_var(strlit "r")(ValWord node)s)(child_address branch)=eval s(child_address branch)).
{ destruct branch;cbn[child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite H,Addr in At;injection At as<-;reflexivity. }
subst p;change(memory s slot=panSem.Word w)in M;rewrite M.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma YcK3 {F}(s:state 64 F)node i:Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w i) ->eval s(child_address true)=Some(ValWord(slot_address node i)).
Proof.
intros N J;cbn[child_address eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
End QaLe.
Module QaLf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC Qk6.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QaC QgM.
Import QaX QAT QbX QgM QdH QaLe QaFk Qa6I QIh QVU QAr.
Definition YcK4:=match Yb1T with If _ _ p=>p|_=>panLang.Skip end.
Lemma YcK5 {F}(s:state 64 F) (e:exp 64)addr:eval s e=Some(ValWord addr) ->eval s(LoadByte e)=eval s(LoadByte(panLang.Const addr)).
Proof. intro H;cbn[eval];rewrite H;reflexivity. Qed.
Theorem YcK6 {F}(s t:state 64 F)kinds live node key len level floor:holds(Ylx kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->YzV s key len floor ->w2n level<w2n len ->evaluate(YcK4,s)=(None,t) ->exists i,i<16/\let slot:=QyY.slot_address node i in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\ YfX live child/\memory t=memory s.
Proof.
intros Graph In Kind N K L(_&Bytes)Lt E.
destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Setup& ->).
pose proof(Bytes(w2n level)Lt)as Byte;rewrite n2w_w2n in Byte.
destruct(Ybp6 s(key+level)%w Byte)as(i&Small&Value).
assert(V:eval s(LoadByte(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")]))=Some(ValWord(n2w i))).
{ rewrite(YcK5 s _(key+level)%w);[exact Value|].
cbn[eval extra.OPT_MMAP];rewrite K,L.
change(Some(ValWord(key+(level+n2w 0))%w)=Some(ValWord(key+level)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite V in Read;injection Read as<-.
set(en:=set_var(strlit "idx")(ValWord(n2w i))s)in*.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Idx:Ya en(strlit "idx")(n2w i))by reflexivity.
change(evaluate(Yb1V,en)=(None,z))in Setup;rewrite(proj2 checked_child_setups)in Setup.
destruct(YcK2 true _ en z node _ Nd(YcK3 en node i Nd Idx)Setup)as(S&Child).
destruct(Ybup true _ en z node Nd Setup)as(Mem&R&_).
destruct(Graph node In)as(_&Edges);rewrite Kind in Edges.
exists i;split;[exact Small|];cbn zeta;split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact S]|split;[apply YcJ;[discriminate|exact Child]|exact(conj(Edges i Small)Mem)]]].
Qed.
End QaLf.
Module QaLg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Qa6I.
Definition YcK7:=match Yb1T with If _ p _=>p|_=>panLang.Skip end.
End QaLg.
Module QaLh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QaC QaLf Qk6 QbC.
Lemma YcK8 {F}(s t:state 64 F):evaluate(YcK4,s)=(None,t) ->Ya t(strlit "go")(n2w 1).
Proof.
intro E;destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&_&_&Run& ->).
apply YcJ;[discriminate|].
do 4(let u:=fresh "mid" in destruct(Ya5 _ _ _ _ Run)as(u&_&Tail);clear Run;rename Tail into Run).
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->);reflexivity.
Qed.
End QaLh.
Module QaLi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM QdH QIh.
Definition YcK9 {F}(s:state 64 F):=exists key len level floor ptr size,Ya s(strlit "key")key/\Ya s(strlit "level")level/\Ya s(strlit "klen")len/\ Ya s(strlit "vptr")ptr/\Ya s(strlit "vlen")size/\YzV s key len floor/\w2n level<=w2n len.
End QaLi.
Module QaLj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QyY Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaFn QaL9.
Lemma YcKA limit kinds live node a:limit<=dimword 64 ->YjO limit live kinds ->live node ->Y4A kinds live a ->~Ybv1 node a.
Proof.
intros Limit Blocks N(n&In&Edge)Cache.
pose proof(proj1 Blocks n In)as Fit;pose proof(proj1 Blocks node N)as NodeFit.
assert(Size:32<=Yc6(kinds node))by(destruct(kinds node);cbn;lia).
assert(A:w2n node+8<=w2n a/\w2n a<=w2n node+24).
{ destruct Cache as[->|[->| ->]];rewrite Yq by lia;lia. }
destruct(decide(n=node))as[->|Ne].
- destruct Edge as[->|E];[lia|]. destruct(kinds node);cbn[Yc6]in*;try contradiction.
+subst a;rewrite Yq in A by lia;lia.
+destruct E as(i&Lt& ->);unfold QyY.slot_address in A;rewrite Yq in A by lia;lia.
- pose proof(YcIu(kinds n)n a ltac:(lia)Edge)as Extent;destruct(proj2 Blocks n node In N Ne);lia.
Qed.
End QaLj.
Module QaLk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC Qk6 QQ.
Import lemmas.
Import Quu Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgM.
Import QaX QAT QbX QgM QgX QdH QaKi QAr Qs0 QaC Qa6I Quu QIh Qk6.
Import asm.
Import QaM QaC QJ QU QN QT Qa3C.
Import list.
Import QgX Qa6I QaP Quu Qk6 Qa6H.
Definition YcKB:=match Yb1S with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ _ q)))=>q|_=>panLang.Skip end.
Definition YcKC k:=k<>strlit "seg" /\k<>strlit "sl" /\k<>strlit "pl".
Lemma YcKD(vs:list(v 64))pc ls rt:lookup_code Yi(strlit "common_prefix_length")vs=Some(pc,(ls,rt)) ->rt=One.
Proof. unfold lookup_code;rewrite prefix_decl;destruct(_&&_)%bool;[intros[= <- <- <-];reflexivity|discriminate]. Qed.
Theorem YcKE {F}(start s t:state 64 F)node key level len:mapped start ->reached QG.entry_call start Yb1S s ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->w2n level<=w2n len ->evaluate(Yb1S,s)=(None,t) ->exists en fin seg sl pl,let arm:=if bool_decide(pl=sl)then Yb1U else YcKB in reached QG.entry_call start arm en/\evaluate(arm,en)=(None,fin) /\ (forall key len floor,YzV s key len floor ->YzV en key len floor) /\memory en=memory s/\globals en=globals s/\memory t=memory fin/\globals t=globals fin/\ (forall k w,YcKC k ->Ya s k w ->Ya en k w) /\ (forall k w,YcKC k ->Ya fin k w ->Ya t k w) /\ Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "pl")pl/\ memory s(node+n2w 32)%w=Word seg/\memory s(node+n2w 40)%w=Word sl/\ w2n pl<=w2n sl/\w2n pl<=w2n len-w2n level.
Proof.
intros M At Node Key Level Len Room E;pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(YwI _ _ _ _ _ _ _ _ At E)as(x&u&Read&At1&B& ->).
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;pose proof(YxK s node 32 seg x Node Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YwI _ _ _ _ _ _ _ _ At1 B)as(y&v&Read2&At2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Size;pose proof(YxK a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
pose proof(YHU _ _ _ _ _ b v Call)as Clock.
destruct(Yhn _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb1P pc ls rt)by(exists vs;auto).
assert(S:Ya b(strlit "seg")seg/\Ya b(strlit "sl")sl/\Ya b(strlit "key")key/\Ya b(strlit "level")level/\Ya b(strlit "klen")len).
{ unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct S as(S&L&K&Lv&Kl).
destruct(Yb1Q b z pc ls rt val seg sl key level len Code S L K Lv Kl Site Run)as(pl& -> &P&Q).
rewrite word_sub_w2n in Q by(apply WORD_LS;exact Room).
assert(Cb:code b=Yi)by exact Code.
change(lookup_code(code b)(strlit "common_prefix_length")vs=Some(pc,(ls,rt)))in Look.
assert(Rt:rt=One)by(apply(YcKD vs pc ls rt);rewrite<-Cb;exact Look).
subst rt;set(en:=set_var(strlit "pl")(ValWord pl)(set_locals(locals b)z))in*.
assert(Fields:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(Se&Sl&Pl).
pose proof(Yb1Y en _ _ pl sl Pl Sl)as Guard.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(AtIf:reached QG.entry_call start p en)by(eapply reached_child;[exact At2|eapply continuation_run;[exact Site|exact Run|reflexivity|reflexivity]])end.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ en _ Guard))as Ch.
pose proof Look as Guest;change(code b)with(code s)in Guest;rewrite Code in Guest.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls One Guest(set_locals ls(dec_clock b))z _ Code Run)as Obs.
exists en,fin,seg,sl,pl;cbn zeta.
assert(Selected:let arm:=if bool_decide(pl=sl)then Yb1U else YcKB in reached QG.entry_call start arm en/\evaluate(arm,en)=(None,fin)).
{ destruct(bool_decide(pl=sl));[rewrite(Yrw _ _ _ _ Guard)in Tail|rewrite(Ynk _ _ _ _ Guard)in Tail];split;assumption. }
destruct Selected as(T&U);split;[exact T|split;[exact U|]].
split.
{ intros ptr size floor H;change(YzV z ptr size floor);eapply(YcGd(set_locals ls(dec_clock b))z pc _ ptr size floor Run);[intro addr;left;rewrite(f_equal fst Obs:memory z=memory s);reflexivity|exact H]. }
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[reflexivity|split;[reflexivity|]]]].
split.
- intros k w(D1&D2&D3)Old;unfold en,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[intros k w(D1&D2&D3)H;repeat(apply YcJ;[congruence|]);exact H|].
repeat split;assumption.
Qed.
End QaLk.
Module QaLl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import QaLk.
Definition YcKF:=match YcKB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
End QaLl.
Module QaLm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM QdH QAr Qa6I QbC.
Lemma YcKG {F}(s t:state 64 F):evaluate(Yb1U,s)=(None,t) ->Ya t(strlit "go")(n2w 1).
Proof.
intro E;do 4(let u:=fresh "mid" in destruct(Ya5 _ _ _ _ E)as(u&_&Tail);clear E;rename Tail into E).
destruct(Yc5 _ _ _ _ E)as(w& [= <-] & ->);reflexivity.
Qed.
End QaLm.
Module QaLn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Definition YcKH:=Yh guestFn__split_extension.
End QaLn.
Module QaLo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QaLn QAT.
Definition YcKI:=match YcKH with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End QaLo.
Module QaLp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaLo.
Definition YcKJ(p:mlstring):exp 64:=LoadByte(Op asm.Add[Var Local p;Var Local(strlit "pl")]).
Definition Ybcc(idx:exp 64)k:prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]])(Var Local k).
Definition YcKK:=match YcKI with Dec _ _ _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YcKL:=match YcKI with Dec _ _ _(Seq _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Definition YcKM:=match YcKK with Dec _ _ _(Seq(If _ _(Dec _ _ _(Seq _ p)))_)=>p|_=>panLang.Skip end.
End QaLp.
Module QaLq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaX QZH.
Definition YcKN(k:mlstring)(p:prog 64):=match p with|panLang.Store(Op asm.Add[Var Local br;panLang.Const _;Panop Mul[_;panLang.Const _]])(Var Local rhs)=>bool_decide(br=strlit "br")&&bool_decide(rhs=k)|_=>false end.
Definition YcKO:=[declaration_tail;seq_second;binding_tail].
End QaLq.
Module QF0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT.
Lemma YCz {F} k sh f args q root(start s t:state 64 F):reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(None,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(None,last) /\t=YcX s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
End QF0.
Module QaLr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QZH.
Lemma YcKP {F}(start s t:state 64 F)g p q:reached QG.entry_call start(If g p q)s ->evaluate(If g p q,s)=(None,t) -> (reached QG.entry_call start p s/\evaluate(p,s)=(None,t)) \/(reached QG.entry_call start q s/\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p q s w G))as Side.
destruct(negb _)in Side,E;[left|right];auto.
Qed.
End QaLr.
Module QaLs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaX QZH QaLq.
Definition read_mark:=YLk YcKO(YcKN(strlit "lf")).
End QaLs.
Module QaLt.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qax QgM.
Import QIh.
Import asm.
Import QAT QaX QZH Q84 QaQ.
Lemma YcKQ {F}(s t:state 64 F)p ret base size key len:evaluate(p,s)=(Some(panSem.Return ret),t) ->Y5q s t base size ret ->YzV s key len(w2n base) ->YzV t key len(w2n base).
Proof.
intros Run(_&_&_&_&Outside)Slice.
apply(YcFv s t p(Some(panSem.Return ret))key len(w2n base) (fun a=>w2n base<=w2n a)Run Slice).
- intros a Miss;apply Outside;left;lia.
- intros a Read Above;pose proof(YcFw key len(w2n base)a(proj1 Slice)(w2n_lt base)Read);lia.
Qed.
End QaLt.
Module QaLu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QaKT.
Lemma YcKR {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAL guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(base+n2w 32)%w=panSem.Word nib/\memory t(base+n2w 40)%w=panSem.Word nlen.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcED ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL5(strlit "nd")YcED s t base ret Base V Run)as W.
unfold Ya in*.
split;match goal with|-memory t ?a=_=>specialize(W a);cbn[YcED YbL3 field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
End QaLu.
Module Q61.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaX QZH QaQ QAr.
Definition Yu4 k:=k=leaf_block \/k=extension_block.
End Q61.
Module QZs.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import QIh.
Import asm.
Import QAT QaX QZH Q84 QaQ QAr Q61.
Definition YxJ(live:word 64->Prop)kinds(a:word 64):=exists n,live n/\w2n n<=w2n a<w2n n+Yc6(kinds n).
Definition Yxa {F}(s:state 64 F)floor live kinds:=forall n,live n ->Yu4(kinds n) ->exists key len,memory s(n+n2w 32)%w=Word key/\memory s(n+n2w 40)%w=Word len/\ (len=n2w 0 \/YzV s key len floor) /\YiR(YNd key(w2n len))(YxJ live kinds).
Lemma YcKS {F}(s t:state 64 F)floor live kinds p res writes:evaluate(p,s)=(res,t) ->Ywz writes(memory s)(memory t) -> (forall a,writes a ->YxJ live kinds a) -> (forall n,live n ->Yu4(kinds n) -> ~writes(n+n2w 32)%w/\ ~writes(n+n2w 40)%w) ->Yxa s floor live kinds ->Yxa t floor live kinds.
Proof.
intros Run W Cells Header Sep n In Kind;destruct(Sep n In Kind)as(key&len&Ptr&Size&Old&Disj).
destruct(Header n In Kind)as(A&B);exists key,len;rewrite(W _ A),(W _ B).
split;[exact Ptr|split;[exact Size|split;[|exact Disj]]].
destruct Old as[Zero|Slice];[left;exact Zero|right].
apply(YcFv s t p res key len floor writes Run Slice W);intros a Byte Touch;exact(Disj a Byte(Cells a Touch)).
Qed.
Lemma YcKT live kinds limit src(off:N):limit<=dimword 64 ->YjO limit live kinds ->live src ->off+8<=Yc6(kinds src) -> (Yu4(kinds src) ->off<>32/\off<>40) ->YxJ live kinds(src+n2w off)%w/\ forall n,live n ->Yu4(kinds n) -> (n+n2w 32)%w<>(src+n2w off)%w/\ (n+n2w 40)%w<>(src+n2w off)%w.
Proof.
intros Lim(Fit&Sep)In Size Other;pose proof(Fit src In)as Bound.
assert(S:w2n(src+n2w off)%w=w2n src+off)by(apply Yq;lia).
split;[exists src;rewrite S;split;[exact In|lia]|].
intros n N Kind;pose proof(Fit n N)as H.
assert(Room:48<=Yc6(kinds n))by(destruct Kind as[E|E];rewrite E;cbn;lia).
destruct(decide(src=n))as[->|Ne].
- destruct(Other Kind)as(D1&D2);split;intro Eq;apply(f_equal w2n)in Eq;rewrite S,Yq in Eq by lia;lia.
- destruct(Sep src n In N Ne);split;intro Eq;apply(f_equal w2n)in Eq;rewrite S,Yq in Eq by lia;lia.
Qed.
End QZs.
Module QaLv.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qax QgM.
Import QIh.
Import asm.
Import QAT QaX QZH Q84 QaQ QaLt QAr Q61 QZs.
Lemma YcKU live kinds base kind key(len:word 64): (len=n2w 0 \/w2n key+w2n len<=w2n base) ->YiR(YNd key(w2n len))(YxJ live kinds) ->YiR(YNd key(w2n len))(YxJ(fun n=>live n \/n=base)(Ygy kinds base kind)).
Proof.
intros Size Old a Read(n&Member&Range);unfold Ygy in Range.
destruct(decide(n=base))as[->|Ne].
- destruct Size as[->|Fit];[destruct Read as(i&Impossible&_);change(i<0)in Impossible;lia|].
pose proof(YcFw _ _ _ _ Fit(w2n_lt base)Read);lia.
- apply(Old a Read);exists n;split;[destruct Member;tauto|exact Range].
Qed.
Definition YcKV {F}(s:state 64 F)node limit live kinds:=exists key len,memory s(node+n2w 32)%w=Word key/\memory s(node+n2w 40)%w=Word len/\(len=n2w 0 \/YzV s key len limit) /\ YiR(YNd key(w2n len))(YxJ live kinds).
Theorem YcKW {F}(s t:state 64 F)p ret base size kind kinds live:YjO(w2n base)live kinds ->Yxa s(w2n base)live kinds ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Y5q s t base size ret -> (Yu4 kind ->YcKV t base(w2n base)live kinds) ->Yxa t(w2n(Yac base(n2w size)))(fun n=>live n \/n=base)(Ygy kinds base kind).
Proof.
intros Blocks Old Run Fresh New n Member Kind.
assert(Grow:w2n base<=w2n(Yac base(n2w size)))by(pose proof(proj1(proj2 Fresh));lia).
unfold Ygy in Kind;assert(At:YcKV t n(w2n base)live kinds).
{ destruct(decide(n=base))as[->|Ne];[exact(New Kind)|].
destruct Member as[In|Eq];[|contradiction].
destruct(Old n In Kind)as(key&len&Ptr&Len&Slice&Disj).
pose proof Fresh as(_&_&_&_&Away);pose proof(proj1 Blocks n In)as H.
assert(Room:w2n n+48<=w2n base)by(destruct Kind as[E|E];rewrite E in H;cbn in H;lia).
assert(Fm:forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Lt;apply Away;left;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
exists key,len;rewrite !Fm by lia;split;[exact Ptr|split;[exact Len|split;[|exact Disj]]].
destruct Slice as[Zero|Data];[left;exact Zero|right;eapply YcKQ;eassumption]. }
destruct At as(key&len&Ptr&L&Slice&Disj).
exists key,len;split;[exact Ptr|split;[exact L|split]].
- destruct Slice as[Zero|(Fit&B)];[left;exact Zero|right;split;[lia|exact B]].
- apply(YcKU live kinds base kind key len);[destruct Slice as[Zero|(Fit&_)];auto|exact Disj].
Qed.
End QaLv.
Module QaLw.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaX QZH QaQ QAr QZs.
Definition node_post {F}(s:state 64 F)limit live kinds:=holds(Ylx kinds live)(memory s) /\Yxa s limit live kinds.
End QaLw.
Module QaLx.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import QIh.
Import asm.
Import QAT QaX QZH Q84 QaQ QAr Q61 QZs.
Definition YcKX {F}(s:state 64 F)limit live kinds key len:= (len=n2w 0 \/YzV s key len limit) /\YiR(YNd key(w2n len))(YxJ live kinds).
Lemma YcKY {F}(s:state 64 F)old limit live kinds key len:old<=w2n key ->aligned 3 key ->limit<dimword 64 ->YjO old live kinds ->YzV s key len limit ->YcKX s limit live kinds key len.
Proof.
intros Low Align Cap Blocks Slice;split;[right;exact Slice|].
intros a(j&I& ->)(n&In&Lo&Hi).
pose proof(proj1 Blocks n In)as Bound;destruct Slice as(Fit&_).
unfold byte_align in Hi;rewrite w2n_align in Hi;change(w2n(key+n2w j)%w/8*8<w2n n+Yc6(kinds n))in Hi.
rewrite Yq in Hi by lia.
assert(D:w2n key mod 8=0).
{ apply aligned_iff in Align;exact Align. }
pose proof(N.div_mod(w2n key)8 ltac:(lia));lia.
Qed.
Lemma YcKZ {F}(s:state 64 F)limit live kinds key len off:limit<dimword 64 ->YcKX s limit live kinds key len ->off<=w2n len ->YcKX s limit live kinds(key+n2w off)%w(n2w(w2n len-off):word64).
Proof.
intros Cap(Slice&Away)B.
assert(Sz:w2n len-off<dimword 64)by(pose proof(w2n_lt len);lia).
split.
- destruct Slice as[->|Data];[left;reflexivity|right;exact(YcES s key len limit off Cap Data B)].
- intros a(j&I& ->)Node;rewrite w2n_n2w,N.mod_small in I by exact Sz.
eapply Away;[|exact Node];exists(off+j);split;[lia|f_equal;rewrite<-word_add_n2w;word_ring].
Qed.
Lemma YcKa {F}(s:state 64 F)limit live kinds n key len:Yxa s limit live kinds ->live n ->Yu4(kinds n) ->memory s(n+n2w 32)%w=Word key ->memory s(n+n2w 40)%w=Word len ->YcKX s limit live kinds key len.
Proof. intros Paths In Kind Ptr L;destruct(Paths n In Kind)as(k&l&K&Len&Slice&Away);rewrite Ptr in K;rewrite L in Len;injection K as<-;injection Len as<-;exact(conj Slice Away). Qed.
End QaLx.
Module QaLy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QaLu.
Theorem YcKb {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 32)%w=Word nib/\memory t(hp+n2w 40)%w=Word nlen.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite Map,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(Yd8 _ _(n2w 64)_)in Alloc;[|exact Map|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&Pt&Vl).
destruct(YcKR entry u hp nib nlen ptr len ret Nd Ni Nl Pt Vl Tail)as(Path&Size).
exact(conj Path Size).
Qed.
End QaLy.
Module QWU.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qwp Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Qwp QGF QgM QaL0 Q61 Q3P.
Import asm.
Import QAT QaX QZH Q84 QaQ QAr QZs Q3P.
Definition Yx5 {F}(s:state 64 F)lo live kinds:=forall n,live n ->Yu4(kinds n) ->forall key len,memory s(n+n2w 32)%w=Word key ->memory s(n+n2w 40)%w=Word len ->forall a,YNd key(w2n len)a ->lo<=w2n a.
Definition Y98 {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcGF h root sec)(memory s) /\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root/\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Lemma YcKc {F}(s:state 64 F)h:YcIT s h ->Y98 s h.
Proof.
intros(hp&out&dst&Ptr&Hash&Key&Room&Low&IndexLow&Handle).
exists hp,out,dst,(n2w 0),(n2w 0),(fun _:word 64=>False),(fun _:word 64=>leaf_block);split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact IndexLow|]]]]]].
split;[intros n Bad;contradiction|split;[exact Handle|split;[split;intros;contradiction|split;[intros n Bad;contradiction|split;[left;reflexivity|split;intros n Empty;contradiction]]]]].
Qed.
Lemma YcKd {F}(s:state 64 F)h:Y98 s h ->YcIy s h.
Proof. intros(hp&out&dst&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&H&B&G&Child&_).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Theorem YcKe {F}(s t:state 64 F)lo limit kinds live p res:limit<=dimword 64 ->YjO limit live kinds ->(forall n,live n ->lo<=w2n n) ->Yxa s limit live kinds ->Yx5 s lo live kinds ->evaluate(p,s)=(res,t) ->(forall a,lo<=w2n a ->memory t a=memory s a) ->Yxa t limit live kinds/\Yx5 t lo live kinds.
Proof.
intros Lim Blocks Above Paths Keys Run Away.
assert(Header:forall n,live n ->Yu4(kinds n) ->forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off B;pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as L.
assert(48<=Yc6(kinds n))by(destruct Kind as[E|E];rewrite E;cbn;lia).
apply Away;rewrite Yq by lia;lia. }
split.
- intros n In Kind;destruct(Paths n In Kind)as(k&l&K&L&Data&Disj).
exists k,l;rewrite !Header by(assumption||lia);split;[exact K|split;[exact L|split;[|exact Disj]]].
destruct Data as[Zero|Slice];[left;exact Zero|right].
apply(YcFv s t p res k l limit(fun a=>w2n a<lo)Run Slice).
+intros a Outside;apply Away;lia.
+intros a A Low;pose proof(Keys n In Kind k l K L a A);lia.
- intros n In Kind k l K L;rewrite Header in K,L by(assumption||lia);exact(Keys n In Kind k l K L).
Qed.
End QWU.
Module QaLz.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM Q61.
Import QIh.
Import asm.
Import QAT QaX QZH Q84 QaQ QAr QZs QWU.
Lemma YcKf key(len hp:word 64)a:aligned 3 hp ->w2n key+w2n len<=w2n hp ->YNd key(w2n len)a ->w2n a+8<=w2n hp.
Proof.
intros Al Fit Cell;pose proof(YcFw key len(w2n hp)a Fit(w2n_lt hp)Cell)as Less.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
destruct Cell as(i&B& ->);unfold byte_align in*;rewrite w2n_align in*.
change(w2n(key+n2w i)%w/8*8<w2n hp)in Less;change(w2n(key+n2w i)%w/8*8+8<=w2n hp);lia.
Qed.
Theorem YcKg {F}(s t:state 64 F)lo(hp:word 64)next kinds live p res:aligned 3 hp ->w2n hp<=next ->YjO(w2n hp)live kinds ->(forall n,live n ->lo<=w2n n) ->Yxa s(w2n hp)live kinds ->Yx5 s lo live kinds ->evaluate(p,s)=(res,t) ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yxa t next live kinds/\Yx5 t lo live kinds.
Proof.
intros Al Grow Blocks Above Paths Keys Run Away.
assert(Header:forall n,live n ->Yu4(kinds n) ->forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off B;pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as L.
assert(48<=Yc6(kinds n))by(destruct Kind as[E|E];rewrite E;cbn;lia).
apply Away;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros n In Kind;destruct(Paths n In Kind)as(k&l&K&L&Data&Disj).
exists k,l;rewrite !Header by(assumption||lia);split;[exact K|split;[exact L|split;[|exact Disj]]].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(New:YzV t k l(w2n hp)).
{ apply(YcFv s t p res k l(w2n hp)(fun a=>w2n a<lo \/w2n hp<w2n a+8)Run Slice).
- intros a Miss;apply Away;lia.
- intros a A Bad;pose proof(Keys n In Kind k l K L a A);pose proof(YcKf k l hp a Al(proj1 Slice)A);lia. }
destruct New as(Fit&Bytes);split;[lia|exact Bytes].
- intros n In Kind k l K L;rewrite Header in K,L by(assumption||lia);exact(Keys n In Kind k l K L).
Qed.
End QaLz.
Module QaM0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QPA QOx Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QQY QQ2 Qan QaQ QgF Qwp Qr9 QKX.
Import Parameters.
Import Qwi Qr9 QoR QgM.
Import QaX QAT QbX QvA Qwp QGF Qa4 Qwi QaL7 QAr QaLA QWU QaLz QaLx.
Import alignment.
Import QZs QOx.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcGF h root sec)(memory s) /\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root/\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Definition YL7 {F}(s:state 64 F)h:=exists hp out dst root sec live kinds key len,indexed_path_witness s h hp out dst root sec live kinds/\FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ w2n h+16<=w2n key/\aligned 3 key/\YjO(w2n key)live kinds/\YcKX s(w2n hp)live kinds key len.
Lemma YcKh {F}(s:state 64 F)h:YL7 s h ->Y98 s h.
Proof. intros(hp&out&dst&root&sec&live&kinds&key&len&Graph&_).
exists hp,out,dst,root,sec,live,kinds;exact Graph. Qed.
Theorem YcKi {F}(start st before:state 64 F)handle:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->Y98 st handle ->child_run setter_body st YQ2 before ->Ya before(strlit "m")handle/\YL7 before handle.
Proof.
intros M B Site Hm(hp&out&dst&root&sec&live&kinds&Hp&Out&Index&Room&Low&Idx&Above&Handle&Blocks&Graph&Valid&Paths&Keys)Edge.
assert(Nodes:forall n,live n ->Yg2 out<=w2n n)by(intros n In;specialize(Above n In);lia).
destruct(YcFV start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcFq start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcFt entry z hp n val YcZ YcY YG out)as Transfer.
destruct(YcGO handle root sec hp out Room Low)as(Fh&Ph).
destruct(YcJ0 hp kinds live out Blocks Nodes)as(Ft&Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Graph Exec)as TreeZ.
destruct(YcEh entry z hp n val C Hp Lim En Fit Exec)as(hashed&More& (Ret&Next&NextCap&Slice) &_).
pose proof(YbU(strlit "mpt_key_scratch")_(YbM _ 16)_(proj1 key_preserves_workspaces)entry z _ C Exec)as KeyG.
pose proof(YbU(strlit "mpt_hash_scratch")_(YbM _ 16)_(proj2 key_preserves_workspaces)entry z _ C Exec)as HashG.
destruct(YcFU start st setter_body M B eq_refl Site)as(actual&HH&_&_&Al);rewrite Hp in HH;injection HH as<-.
assert(Window:forall a,w2n handle+16<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=Yjx a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x ->;exact Hi).
assert(Safe:YzR frame YcZ YcY out).
{ apply YcGN;intros x ->;lia. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
destruct(YcKg entry z(w2n handle+16)hp(w2n(Yac hp(n2w(2*key_words hashed n))))kinds live _ _ Al ltac:(lia)Blocks Above Paths Keys Exec Window)as(New&High).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists(Yac hp(n2w(2*key_words hashed n))),out,dst,root,sec,live,kinds,hp,(n2w(2*key_words hashed n)).
split;[change(indexed_path_witness z handle(Yac hp(n2w(2*key_words hashed n)))out dst root sec live kinds);unfold indexed_path_witness|].
2:{ split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite Ret;reflexivity|split;[exact Room|split;[exact Al|split;[exact Blocks|]]]].
apply(YcKY _(w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice]. }
split;[exact Next|split;[rewrite HashG;exact Out|split;[rewrite KeyG;exact Index|]]].
split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|split;[exact HandZ|split;[destruct Blocks as(Fits&Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|exact(conj TreeZ(conj Valid(conj New High)))]]]]]].
Qed.
End QaM0.
Module Q8T.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QGF.
Import QaM Q0k QaL9 QAr QWU QZs.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ memory s(h+n2w 8)%w=Word sec/\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root/\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->Y98 t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcIo s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcKe s t(w2n h+16)(w2n hp)kinds live YcIn(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Ylx kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcIu(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
End Q8T.
Module QaM1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QgM QJ QdH QoR QaP QaA.
Lemma YcKj {F} dst f args eid key fn cleanup(s t:state 64 F)r:evaluate(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCn eid key fn cleanup))))f args,s)=(r,t) ->normal_or_return r ->exists vs p ls rt val u,OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(p,(ls,rt)) /\ evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\r=None/\t=set_var dst val(set_locals(locals s)u).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A; [destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[z|]u]eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
- destruct(negb _);[intros[= <- <-];contradiction|];destruct(is_valid_value _ _ _ _);[intros[= <- <-]_;eauto 12|intros[= <- <-];contradiction].
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try(intros[= <- <-];contradiction).
destruct(_&&_)%bool;[intros H G;exfalso;eapply YaCo;eassumption|intros[= <- <-];contradiction].
Qed.
Lemma YcKk {F}(s t:state 64 F)args:code s=Yi ->evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")args,s)=(None,t) ->locals t=locals s/\memory t=memory s/\forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C E;destruct(YbP _ _ _ _ _ E I)as(vs&p&ls&rt&v&u&Args&L&Run&_& ->).
rewrite C in L;assert(L0:=L);unfold lookup_code in L;rewrite release_lookup in L;destruct(_&&_)%bool eqn:Sh in L;[|discriminate L].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;inversion Types;subst.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:snd _=shape_of ?x|- _=>destruct(YfI x(eq_sym H))as[sp ->]end.
destruct(YaCq _ _ _ s u _ _ L0 Run)as(Gl&Mem);split;[reflexivity|split;[exact Mem|]].
intros k Ne;change(FLOOKUP(globals u)k=FLOOKUP(globals s)k);rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaM1.
Module QaM2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QgX QgM QJ Qnm QdH Qd0 Qlv QoR QaP QR1 Qa1 Qgh.
Theorem YcKl {F}(s mid:state 64 F):Ya s(strlit "node")(n2w 0) ->evaluate(While Yd1 YiF,delete_start s)=(None,mid) ->memory mid=memory s/\globals mid=globals s/\Ya mid(strlit "res")(n2w 0) /\eval mid Yig=Some(ValWord(n2w 0)).
Proof.
intros Null Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbB(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")(n2w 0))by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Null).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval entry Yd1)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Side;[|injection Run as<-;repeat split;reflexivity];destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(YiF,dec_clock entry))as[[r|]u]eqn:Row.
- pose proof(YfU YiF eq_refl _ _ _ Row)as Ord;destruct r;try contradiction;discriminate Run.
- rewrite(YcHh _ _ Node Row)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval ?st Yd1]=>assert(Off:eval st Yd1=Some(ValWord(n2w 0)))by reflexivity;rewrite Off in Run end.
injection Run as<-;repeat split;reflexivity.
Qed.
Theorem YcKm {F}(s t:state 64 F)ret:Ya s(strlit "node")(n2w 0) ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t=memory s/\globals t=globals s.
Proof.
intros Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Next& ->);injection Read as<-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yd1 YiF)(Seq(While Yig YoJ)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yd1 YiF,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 YiF)eq_refl _ _ _ D)).
- destruct(YcKl s u Nd D)as(Mem&G&Res&Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(YmR u _(Var Local(strlit "res"))(n2w 0)ret Res E)as(-> & ->);auto.
Qed.
End QaM2.
Module QaM3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR QNL Qpt Qvb QaQ.
Import Parameters.
Import Qpt QgM QJ QdH QoR QaP Qa1 Qgh QaA Qak QaM1 QaM2 Qax QaB.
Theorem YcKn {F}(s t:state 64 F)ret:code s=Yi ->Ya s(strlit "node")(n2w 0) ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t=memory s/\forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Node E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")(n2w 0))by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcKm entry finish rv N Inner)as(-> &Mem&Gl).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaG a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcKk done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")(n2w 0))by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR u _(Var Local(strlit "res"))(n2w 0)ret Res Return)as(-> & ->).
split;[reflexivity|split;[change(memory u=memory s);rewrite Memory;exact Mem|]].
intros k Ne;change(FLOOKUP(globals u)k=FLOOKUP(globals s)k);rewrite(Globals k Ne);change(FLOOKUP(globals finish)k=FLOOKUP(globals s)k);rewrite Gl;reflexivity.
Qed.
End QaM3.
Module QaM4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR QvA Qpt QaQ.
Import Parameters.
Import Qpt QoR QgM.
Import QaX QAT QbX QvA QR5 QgM QdH QaM3 Q8T QWU.
Lemma YcKo {F}(s:state 64 F)h r:Ya s(strlit "m")h ->Ya s(strlit "root")r ->path_returned_root s h r ->path_replacement s h.
Proof. intros H R Own;exists r;auto. Qed.
Lemma YcKp {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Y98 s h ->evaluate(YzH,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcKn entry z v(YN _ _(proj1 M)_ _ Visit)N Run)as(-> &Mem&G).
destruct Own as(hp&out&dst&old&sec&live&kinds&Ptr&Hash&Key&Room&Low&Index&Above&Handle&Blocks&Graph&Valid&Paths&Keys).
destruct(YcKe entry z(w2n h+16)(w2n hp)kinds live _ _ ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys Run ltac:(intros a _;rewrite Mem;reflexivity))as(New&High).
eapply(YcKo _ h(n2w 0));[| |change(path_returned_root z h(n2w 0))];[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
exists hp,out,dst,sec,live,kinds;rewrite Mem,(G(strlit "heap_ptr")ltac:(discriminate)),(G(strlit "mpt_hash_scratch")ltac:(discriminate)),(G(strlit "mpt_key_scratch")ltac:(discriminate)).
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Index|split;[exact Above|split;[exact(proj2 Handle)|split;[exact Blocks|split;[exact Graph|split;[left;reflexivity|exact(conj New High)]]]]]]]]]]].
Qed.
End QaM4.
Module QaM5.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qax.
Import QaM QAr QWU QaLx QaM0 Q61 Q84.
Definition YcKq {F}(s:state 64 F)h key len:=exists hp out dst root sec live kinds,indexed_path_witness s h hp out dst root sec live kinds/\YcKX s(w2n hp)live kinds key len/\ forall a,YNd key(w2n len)a ->w2n h+16<=w2n a.
Lemma YcKr {F}(s:state 64 F)h:YL7 s h ->exists key len,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\YcKq s h key len.
Proof.
intros(hp&out&dst&root&sec&live&kinds&key&len&Layout&Pair&Low&Al&Blocks&Data).
exists key,len;split;[exact Pair|exists hp,out,dst,root,sec,live,kinds;split;[exact Layout|split;[exact Data|]]].
intros a(j&In& ->);destruct Data as([Zero|(Fit&_)] &_).
- subst len;change(j<0)in In;lia.
- unfold byte_align;rewrite w2n_align;change(w2n h+16<=w2n(key+n2w j)%w/8*8).
rewrite Yq by(pose proof(w2n_lt hp);lia). apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Lemma YcKs {F}(s:state 64 F)h key len off:YcKq s h key len ->off<=w2n len ->YcKq s h(key+n2w off)%w(n2w(w2n len-off):word64).
Proof.
intros(hp&out&dst&root&sec&live&kinds&Layout&Data&Low)B.
exists hp,out,dst,root,sec,live,kinds;split;[exact Layout|split;[exact(YcKZ s(w2n hp)live kinds key len off(w2n_lt hp)Data B)|]].
intros a(j&I& ->);apply Low;exists(off+j);split;[rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia);lia|f_equal;rewrite<-word_add_n2w;word_ring].
Qed.
Theorem YcKt {F}(s t:state 64 F) (h base:word 64)size kind live kinds ret:YjO(w2n base)live kinds ->Yx5 s(w2n h+16)live kinds ->Y5q s t base size ret -> (Yu4 kind ->forall k l,memory t(base+n2w 32)%w=Word k ->memory t(base+n2w 40)%w=Word l ->forall a,YNd k(w2n l)a ->w2n h+16<=w2n a) ->Yx5 t(w2n h+16)(fun n=>live n \/n=base)(Ygy kinds base kind).
Proof.
intros Blocks Above(_&_&_&_&Away)New n In Kind k l K L;unfold Ygy in Kind;destruct(decide(n=base))as[->|Ne];[exact(New Kind k l K L)|].
destruct In as[In|Bad];[|contradiction]. pose proof(proj1 Blocks n In)as Fit.
assert(Room:w2n n+48<=w2n base)by(destruct Kind as[E|E];rewrite E in Fit;cbn in Fit;lia).
assert(Lo:forall off,off<=40 ->Yym base size(n+n2w off)%w)by(intros off B;left;rewrite Yq by(pose proof(w2n_lt base);lia);lia).
rewrite Away in K,L by(apply Lo;lia);exact(Above n In Kind k l K L).
Qed.
End QaM5.
Module QaM6.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QgM.
Import asm.
Import Q0W QAT QaX QZH QaQ QaLt QAr QaLD QaLv QZs QaLx QaLy.
Lemma YcKu {F}(s t:state 64 F)p ret base size live kinds key len:evaluate(p,s)=(Some(panSem.Return ret),t) ->Y5q s t base size ret ->YcKX s(w2n base)live kinds key len ->memory t(base+n2w 32)%w=Word key ->memory t(base+n2w 40)%w=Word len ->YcKV t base(w2n base)live kinds.
Proof.
intros Run Fresh(Slice&Disj)P L;exists key,len;split;[exact P|split;[exact L|split;[|exact Disj]]].
destruct Slice as[Zero|Data];[left;exact Zero|right;eapply YcKQ;eassumption].
Qed.
Theorem YcKv {F}(start s t:state 64 F)base kinds live nib len ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->YjO(w2n base)live kinds ->holds(Ylx kinds live)(memory s) ->Yxa s(w2n base)live kinds ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->YcKX s(w2n base)live kinds nib len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->let hi:=w2n(Yac base(n2w 64))in let more:=fun x=>live x \/x=base in let ks:=Ygy kinds base leaf_block in YjO hi more ks/\holds(Ylx ks more)(memory t) /\Yxa t hi more ks.
Proof.
intros M B At Hp Blocks Graph Old Ni Len Pt Vl Slice Run;cbn zeta.
destruct(YcJ7 start s t base kinds live nib len ptr size ret M B At Hp Blocks Graph Ni Len Pt Vl Run)as(New&Edges).
split;[exact New|split;[exact Edges|]].
destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(base' &Hp' &_&Cap&_).
rewrite Hp in Hp';injection Hp' as<-;pose proof(YN _ _(proj1 M)_ _ At)as Code.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G s t base ret Code Hp Cap Sc Run)as Fresh.
eapply(YcKW s t _ ret base 64 leaf_block kinds live Blocks Old Run Fresh).
intros _;destruct(YcKb s t base nib len ptr size ret Code Hp Cap Ni Len Pt Vl Run)as(P&L).
exact(YcKu s t _ ret base 64 live kinds nib len Run Fresh Slice P L).
Qed.
End QaM6.
Module QaM7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QaM5 QWU Q8T QaM6 QaLy.
Theorem YcKw {F}(start s t:state 64 F)h nib nlen ptr len ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YcKq s h nib nlen ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Own Ni Nl V L E;destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&Ptr&_&Lim&_).
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G s t hp ret(YN _ _(proj1 M)_ _ At)Ptr Lim Sc E)as Fresh.
destruct Own as(hp0&out&dst&old&sec&live&kinds&Layout&Data&LowBytes).
destruct Layout as(Hp&Hash&Key&Room&Low&IndexLow&Above&Handle&Blocks&Graph&Valid&Paths&Keys).
rewrite Ptr in Hp;injection Hp as<-.
destruct(YcKv start s t hp kinds live nib nlen ptr len ret M B At Ptr Blocks Graph Paths Ni Nl V L Data E)as(More&New&Sep).
destruct(YcKb s t hp nib nlen ptr len ret(YN _ _(proj1 M)_ _ At)Ptr Lim Ni Nl V L E)as(NF&LF).
assert(High:Yx5 t(w2n h+16)(fun n=>live n \/n=hp)(Ygy kinds hp leaf_block)).
{ apply(YcKt s t h hp 64 leaf_block live kinds ret Blocks Keys Fresh).
intros _ k l K Len;rewrite NF in K;rewrite LF in Len;injection K as<-;injection Len as<-;exact LowBytes. }
destruct Fresh as(Ret&Size&Limit&G&Outside).
exists hp;split;[exact Ret|].
exists(Yac hp(n2w 64)),out,dst,sec,(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block);rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[exact Key|split;[lia|split;[exact Low|split;[exact IndexLow|]]]]]].
split;[intros n[In| ->];[exact(Above n In)|exact Room]|].
split;[rewrite Outside;[exact(proj2 Handle)|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact More|split;[exact New|split;[right;right;reflexivity|exact(conj Sep High)]]].
Qed.
End QaM7.
Module QaM8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QR5 QgM QaM5 Q8T QaM7.
Import asm.
Definition YcKx {F}(s:state 64 F)h:=exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<=w2n len/\YcKq s h key len.
Definition YcKy:list(exp 64):=[Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")];Var Local(strlit "vptr");Var Local(strlit "vlen")].
Theorem YcKz {F}(start s t:state 64 F)h dst:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy)s ->YcKx s h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy,s)=(None,t) ->exists r,Ya t dst r/\path_returned_root t h r.
Proof.
intros M B Site(key&len&level&K&L&Lv&Bound&Buffer)E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
unfold YcKy in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[ptr|],(FLOOKUP(locals s)(strlit "vlen"))as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(YfI val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr")ltac:(cbn;tauto))as(p&Pt);destruct(Sc(strlit "vlen")ltac:(cbn;tauto))as(l&Vl).
pose proof(YcKs s h key len(w2n level)Buffer Bound)as Suffix;rewrite n2w_w2n in Suffix.
rewrite<-(word_sub_w2n len level)in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(YcKw start entry z h(key+level)%w(len-level)%w p l v M B At Suffix(proj1 Ni) (proj2 Ni)Pt Vl Leaf)as(r& -> &Ready).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End QaM8.
Module QaM9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QaN QgM.
Import QaX QAT QaO QbX QgM QaFj Qa6F QgX Qns Qnm QdH QoM QbC Qaj Qdb QaM8 QWU Q8T.
Lemma YcL0 {F}(s:state 64 F)h name v:name<>strlit "key" ->name<>strlit "klen" ->name<>strlit "level" ->YcKx s h ->YcKx(set_var name v s)h.
Proof.
intros A B C(k&l&lv&K&L&V&Le&Key);exists k,l,lv;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;auto 6.
Qed.
Lemma YcL1 {F}(s t:state 64 F)h r p res:path_returned_root s h r ->evaluate(p,s)=(res,t) ->memory t=memory s ->globals t=globals s ->path_returned_root t h r.
Proof.
intros(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&H&Blocks&Graph&Ch&Paths&Keys)Run Mem G.
destruct(YcKe s t(w2n h+16)(w2n hp)kinds live p res ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys Run ltac:(intros;rewrite Mem;reflexivity))as(New&High).
exists hp,out,dst,sec,live,kinds;rewrite G,Mem;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj H(conj Blocks(conj Graph(conj Ch(conj New High)))))))))))).
Qed.
Definition YcL2 {F}(t:state 64 F)h:=exists r,Ya t(strlit "result")r/\path_returned_root t h r/\inactive(strlit "go")t.
Lemma YcL3 {F}(s t:state 64 F)h r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->path_returned_root s h r ->inactive(strlit "go")s ->evaluate(YUl,s)=(None,t) ->YcL2 t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya5 _ _ _ _ E)as(u&Write&Rotate).
unfold Y02 in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrw _ _ _ _ G)in Write;rewrite(YMR _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(YgH no_reads(@Yh3 F)Y6w eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybg(strlit "result")Y6w eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(YcL1 en t h r Y6w None Ready Rotate(f_equal fst Obs) (f_equal snd Obs))|].
unfold inactive,Ya;rewrite(Ybg(strlit "go")Y6w eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition YcL4 {F}(start:state 64 F)h p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YcKx s h ->evaluate(p,s)=(None,t) ->YcL2 t h.
Lemma YcL5 {F}(start:state 64 F)h k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->YcL4 start h p ->YcL4 start h(Dec k sh e p).
Proof.
intros N S G R K L V Next s t At Node Slot Own E;destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (YcL0 _ _ _ v K L V Own)Run)as(r&Res&Ready&Off).
exists r;split;[now apply YcJ|split;[exact Ready|apply YcJ;assumption]].
Qed.
Theorem YcL6 {F}(start:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->YcL4 start h Ydi.
Proof.
intros M B;unfold Ydi,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply YcL5;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own E;destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
assert(Ref:YcKx en h)by(eapply YcL0;[discriminate|discriminate|discriminate|exact Own]).
destruct(YcKz start en last h(strlit "r")M B Leaf Ref Choice)as(r&R&Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(YcL3 last t h r);[rewrite Code;exact(YN _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaM9.
Module QaMA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM Qns QdH QoM Qa6Q Qd0 Qa1 Qgh QaM8 QaM9 Q8T.
Lemma YcL7 {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YcKx s h ->evaluate(While Yd1 Ydi,s)=(None,t) ->YcL2 t h.
Proof.
intros M B At Nd Slot Go Own E;assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcL6 start h M B(dec_clock s)u Site Nd Slot Own Row)as(r&R&Ready&Off).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcL8 {F}(start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YcKx s h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Nd Own Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:YcKx entry h)by(unfold entry;apply YcL0;[discriminate|discriminate|discriminate|];apply YcL0;[discriminate|discriminate|discriminate|];apply YcL0;[discriminate|discriminate|discriminate|exact Own]).
destruct(YcL7 start entry u h M B Site N ltac:(reflexivity)ltac:(reflexivity)Buf Loop)as(r&R&Ready&Off).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaMA.
Module QaMB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QR5 QgM QdH QaL8 QaM4 Q8T QaM5 QaM0 QaM8 QaMA.
Lemma YcL9 {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YL7 s h ->evaluate(Ys5,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKr s h Own)as(key&len&Pair&Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:YcKx entry h).
{ exists key,len,(n2w 0);unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
destruct(YcL8 start entry z h v M B Visit N Key Run)as(r& -> &Ready).
eapply(YcKo _ h r);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaMB.
Module QaMC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA QgM QdH QZr QaL8.
Import Q8T QaM0 QaM4 QaMB.
Lemma YcLA {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YL7 s h ->evaluate(YxP,s)=(None,t) ->path_replacement t h.
Proof.
intros M B Site Handle Root Forest E.
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YzH Ys5)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YzH Ys5 s w G))as At.
destruct(negb _)eqn:Side.
- exact(YcKp start s t h M B At Handle Root(YcKh s h Forest)E).
- exact(YcL9 start s t h M B At Handle Root Forest E).
Qed.
End QaMC.
Module QaMD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QaO QbX QAr QSg QaC QbC.
Definition YcLB:=match YcHE with If _ p _=>p|_=>panLang.Skip end.
Lemma YcLC {F} g p(s t:state 64 F):evaluate(If g p panLang.Skip,s)=(None,t) ->evaluate(p,s)=(None,t) \/t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);intros[= <-];auto].
Qed.
Lemma YcLD {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YcLB,s)=(None,t) ->Ya t(strlit "res")node \/Ya t(strlit "res")(n2w 0).
Proof.
intros C N E;destruct(Ya5 _ _ _ _ E)as(mid&A&B).
rewrite(YMR _ _ _ _ _ N A)in B.
apply YcLC in B as[Cmp| ->];[|left;reflexivity].
destruct(Yhn _ _ _ _ _ _ _ Cmp)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Choice& ->).
apply YcLC in Choice as[Zero| ->].
- destruct(Yc5 _ _ _ _ Zero)as(w& [= <-] & ->);right;apply YcJ;[discriminate|reflexivity].
- left;apply YcJ;[discriminate|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaMD.
Module QaME.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QaK QgM.
Import QaX QAT QbX Qsr QAr QaK.
Theorem YcLE {F}(s t:state 64 F)limit kinds live parent cell child a rhs:YjO limit live kinds ->holds(Ylx kinds live)(memory s) ->live parent ->w2n parent<w2n cell ->w2n cell<w2n parent+Yc6(kinds parent) ->YfX live child ->eval s a=Some(ValWord cell) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->holds(Ylx kinds live)(memory t).
Proof.
intros(Fit&Apart)Graph Parent Lo Hi Child A R E.
destruct(YbT s t a rhs cell child A R E)as(_&New&Other).
assert(Keep:forall x,YfX live(theWord(memory s x)) ->YfX live(theWord(memory t x))).
{ intros x Old;destruct(decide(x=cell))as[->|Ne];[rewrite New;exact Child|rewrite Other by exact Ne;exact Old]. }
intros n In;destruct(Graph n In)as(Tag&Edges);split.
- rewrite Other;[exact Tag|];intro Eq;subst cell;destruct(decide(parent=n))as[->|Ne];[lia|].
destruct(Apart parent n Parent In Ne)as[Before|After];[lia|].
destruct(kinds n);cbn[Yc6]in After;lia.
- destruct(kinds n);cbn[YET]in*;try exact I;[apply Keep,Edges|intros i Lt;unfold Ylm;apply Keep;exact(Edges i Lt)].
Qed.
Theorem YcLF {F}(s t:state 64 F)limit kinds live parent i child a rhs:limit<=dimword 64 ->YjO limit live kinds ->holds(Ylx kinds live)(memory s) ->live parent ->kinds parent=branch_block ->i<16 ->YfX live child ->eval s a=Some(ValWord(QyY.slot_address parent i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->holds(Ylx kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K I16 C A R E;pose proof(proj1 Blocks parent P)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
eapply(YcLE s t limit kinds live parent(QyY.slot_address parent i)child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];unfold QyY.slot_address;rewrite Yq by lia;try rewrite K;cbn[Yc6];lia.
Qed.
Theorem YcLG {F}(s t:state 64 F)limit kinds live parent child a rhs:limit<=dimword 64 ->YjO limit live kinds ->holds(Ylx kinds live)(memory s) ->live parent ->kinds parent=extension_block ->YfX live child ->eval s a=Some(ValWord(parent+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->holds(Ylx kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K C A R E;pose proof(proj1 Blocks parent P)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
eapply(YcLE s t limit kinds live parent(parent+n2w 48)%w child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];rewrite Yq by lia;try rewrite K;cbn[Yc6];lia.
Qed.
End QaME.
Module QaMF.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaX QZH QaQ QAr Q61 QWU.
Lemma YcLH {F}(s t:state 64 F)low live kinds writes:Ywz writes(memory s)(memory t) -> (forall n,live n ->Yu4(kinds n) -> ~writes(n+n2w 32)%w/\ ~writes(n+n2w 40)%w) ->Yx5 s low live kinds ->Yx5 t low live kinds.
Proof. intros W Header Above n In Kind k l K L;destruct(Header n In Kind)as(A&B).
rewrite(W _ A)in K;rewrite(W _ B)in L;exact(Above n In Kind k l K L). Qed.
End QaMF.
Module QRE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QGF Qax QAr QaM5 QWU Q8T QZs Q84 QaLt Q61 QaLv QaLx.
Definition YdA {F}(s:state 64 F)(h hp:word 64)live kinds:=exists out dst sec,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\Yg2 out<=w2n h/\w2n dst+16<=w2n h/\ (forall n,live n ->w2n h+16<=w2n n) /\memory s(h+n2w 8)%w=Word sec/\YjO(w2n hp)live kinds/\ holds(Ylx kinds live)(memory s) /\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Definition YeC {F}(s:state 64 F)(h hp:word 64)live kinds key len:=YcKX s(w2n hp)live kinds key len/\forall a,YNd key(w2n len)a ->w2n h+16<=w2n a.
Lemma Y3Y {F}(s:state 64 F)h root:path_returned_root s h root<->exists hp live kinds,YdA s h hp live kinds/\YfX live root.
Proof.
split.
- intros(hp&out&dst&sec&live&kinds&P&O&D&R&L&I&A&S&B&G&Ch&K&H).
exists hp,live,kinds;split;[exists out,dst,sec;repeat first[assumption|split]|exact Ch].
- intros(hp&live&kinds& (out&dst&sec&P&O&D&R&L&I&A&S&B&G&K&H) &Ch).
exists hp,out,dst,sec,live,kinds;repeat first[assumption|split].
Qed.
Lemma YcLI {F}(s t:state 64 F)p ret h hp size live kinds kind key len:evaluate(p,s)=(Some(panSem.Return ret),t) ->Y5q s t hp size ret ->YeC s h hp live kinds key len ->YeC t h(Yac hp(n2w size))(fun x=>live x \/x=hp)(Ygy kinds hp kind)key len.
Proof.
intros Run Fresh((Data&Away) &Low);split;[split;[|apply YcKU;[destruct Data as[->|(Fit&_)];auto|exact Away]]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
destruct(YcKQ s t p ret hp size key len Run Fresh Slice)as(Fit&Bytes).
split;[pose proof(proj1(proj2 Fresh));lia|exact Bytes].
Qed.
Lemma fresh_split_pool {F}(s t:state 64 F)p ret h hp kind live kinds:let size:=Yc6 kind in let next:=Yac hp(n2w size)in let more:=fun x=>live x \/x=hp in let ks:=Ygy kinds hp kind in YdA s h hp live kinds ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Y5q s t hp size ret ->YjO(w2n next)more ks ->holds(Ylx ks more)(memory t) -> (Yu4 kind ->YcKV t hp(w2n hp)live kinds) -> (Yu4 kind ->forall k l,memory t(hp+n2w 32)%w=Word k ->memory t(hp+n2w 40)%w=Word l ->forall a,YNd k(w2n l)a ->w2n h+16<=w2n a) ->YdA t h next more ks.
Proof.
cbn zeta;intros(out&dst&sec&P&O&D&R&L&I&A&Sec&Blocks&Graph&Paths&Keys)Run Fresh New Edges NewData NewHeight.
pose proof(YcKW s t p ret hp _ kind kinds live Blocks Paths Run Fresh NewData)as All.
pose proof(YcKt s t h hp _ kind live kinds ret Blocks Keys Fresh NewHeight)as High.
destruct Fresh as(_&Size&_&G&Outside);exists out,dst,sec;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact O|split;[exact D|split;[lia|split;[exact L|split;[exact I|]]]]]].
split;[intros n[In| ->];[exact(A n In)|exact R]|].
split;[rewrite Outside;[exact Sec|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact(conj New(conj Edges(conj All High)))].
Qed.
End QRE.
Module QaMG.
Import alignment.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaX QZH QaQ QAr Q61 QZs QWU QaMF.
Definition YcLJ(n:word 64)(offsets:list N)(a:word 64):=exists off,List.In off offsets/\a=(n+n2w off)%w.
Theorem YcLK {F}(s t:state 64 F)limit low kinds live n offsets p res:limit<=dimword 64 ->YjO limit live kinds ->live n -> (forall off,List.In off offsets ->off+8<=Yc6(kinds n) /\(Yu4(kinds n) ->off<>32/\off<>40)) ->Yxa s limit live kinds ->Yx5 s low live kinds ->evaluate(p,s)=(res,t) ->Ywz(YcLJ n offsets)(memory s)(memory t) ->Yxa t limit live kinds/\Yx5 t low live kinds.
Proof.
intros Lim Blocks In Offset Paths High Run W.
assert(Cells:forall a,YcLJ n offsets a ->YxJ live kinds a).
{ intros a(off&Ch& ->);destruct(Offset off Ch)as(Size&Safe);exact(proj1(YcKT live kinds limit n off Lim Blocks In Size Safe)). }
assert(Header:forall x,live x ->Yu4(kinds x) -> ~YcLJ n offsets(x+n2w 32)%w/\ ~YcLJ n offsets(x+n2w 40)%w).
{ intros x L K;split;intros(off&I&Eq);destruct(Offset off I)as(Size&Safe);destruct(proj2(YcKT live kinds limit n off Lim Blocks In Size Safe)x L K);contradiction. }
exact(conj(YcKS s t limit live kinds p res _ Run W Cells Header Paths)(YcLH s t low live kinds _ W Header High)).
Qed.
End QaMG.
Module QaMH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QI2 QOv QgM.
Import QaX QAT QbX QAr QI2 QOv Q8T QaMG Q61 QaQ.
Theorem YcLL {F}(s t:state 64 F)h node:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->Ya s(strlit "node")node ->evaluate(Y0c,s)=(None,t) ->path_returned_root t h node/\memory t node=memory s node/\locals t=locals s.
Proof.
intros C(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph& [Z|In] &Paths&High)Nz N E;[contradiction|].
destruct(Ybiw s t node C N E)as(G&Store).
destruct(Ybiu s t node C N E)as(Loc&Away).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Limit.
assert(Size:32<=Yc6(kinds node))by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq)as V;rewrite Yq in V by lia;destruct(decide(n=node))as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(Ylx kinds live)(memory t)).
{ assert(Child:forall a,YfX live(theWord(memory s a)) ->YfX live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln)as(T&Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn[YET]in*;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off[8;16;24] ->off+8<=Yc6(kinds node) /\(Yu4(kinds node) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:Ywz(YcLJ node[8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(YcLK s t(w2n hp)(w2n h+16)kinds live node[8;16;24]Y0c None ltac:(lia)Blocks In Offs Paths High E W)as(New&After).
split;[|exact(conj(Tag node In)Loc)].
exists hp,out,dst,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Away;[exact Secure| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;specialize(Above node In);lia.
Qed.
End QaMH.
Module QaMI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6.
Import lemmas.
Import Qlv Quu Qs0 QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgX QaC QaN QgM.
Import QaX QAT QbX QgM QgX QdH QbC Qaj QSg Quu QaMD Qlv QaN QRE QaM9 QaMH Q8T.
Lemma stored_delete_arm {F}(s t:state 64 F)h node:code s=Yi ->Ya s(strlit "node")node ->path_returned_root s h node ->evaluate(YcLB,s)=(None,t) ->exists r,Ya t(strlit "res")r/\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(YgH YaEs(@YPG F)YcLB eq_refl s t None C E)as Obs.
pose proof(YcL1 s t h node YcLB None Own E(f_equal fst Obs)(f_equal snd Obs))as Ready.
destruct(YcLD s t node C N E)as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply Y3Y in Ready as(hp&live&ks&Pool&_);apply Y3Y;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Theorem YcLM {F}(s t:state 64 F)h node:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->Ya s(strlit "top")(n2w 0) ->evaluate(YiF,s)=(None,t) ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top E;destruct(Ya5 _ _ _ _ E)as(mid&Reset&Choice).
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ne:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node(n2w 0)Ne)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ynk _ _ _ _ G)in Choice.
destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)Choice)as(val&z&Read&_&Run& ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1))by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite<-Tag;destruct(memory s node);reflexivity).
pose proof(YxK entry node 0(n2w 1)val Ne Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcHD en x(n2w 1)C K Reject)as(_& ->).
destruct(Ya5 _ _ _ _ Rest)as(u&W&Arm).
assert(Nn:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(YcLL en u h node C Own Nz Nn W)as(Post&Mem&Loc).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nn).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrw _ _ _ _ Test)in Arm.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm)as(r&R&Ready).
exists r;split;[apply YcJ;[discriminate|exact R]|split;[exact Ready|split]].
- apply YcJ;[discriminate|]. unfold Ya;rewrite(Ybg(strlit "go")YcLB eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply YcJ;[discriminate|]. unfold Ya;rewrite(Ybg(strlit "top")YcLB eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QaMI.
Module QaMJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QaLD QAr QaM6 QaLy QRE QaLE QdS.
Theorem YcLN {F}(start s t:state 64 F)h hp live kinds ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->YdA s h hp live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=hp in let ks:=Ygy kinds hp branch_block in let next:=Yac hp(n2w 176)in ret=ValWord hp/\YdA t h next more ks/\ forall key len,YeC s h hp live kinds key len ->YeC t h next more ks key len.
Proof.
intros M B Site Pool Run;cbn zeta.
pose proof Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start s(Yh guestFn_node_new_branch)M B eq_refl Site)as(base&Ptr&_&Cap&Al);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YaGj s t hp ret(YN _ _(proj1 M)_ _ Site)Hp Cap Al Run)as Fresh.
destruct(YcJ8 start s t hp kinds live ret M B Site Hp Blocks Graph Run)as(New&Post).
split;[exact(proj1 Fresh)|split;[|intros;eapply YcLI;eassumption]].
apply(fresh_split_pool s t _ ret h hp branch_block live kinds Pool Run Fresh New Post);intros[Bad|Bad];discriminate.
Qed.
Theorem YcLO {F}(start s t:state 64 F)h hp live kinds key len ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YdA s h hp live kinds ->YeC s h hp live kinds key len ->Ya s(strlit "nib")key ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=hp in let ks:=Ygy kinds hp leaf_block in let next:=Yac hp(n2w 64)in ret=ValWord hp/\YdA t h next more ks/\ forall k l,YeC s h hp live kinds k l ->YeC t h next more ks k l.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Pt Sz Run;cbn zeta.
pose proof Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base&Ptr&_&Cap&Al);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G s t hp ret C Hp Cap Sc Run)as Fresh.
destruct(YcJ7 start s t hp kinds live key len ptr size ret M B Site Hp Blocks Graph Ni Ln Pt Sz Run)as(New&Post).
destruct(YcKb s t hp key len ptr size ret C Hp Cap Ni Ln Pt Sz Run)as(K&L).
split;[exact(proj1 Fresh)|split;[|intros;eapply YcLI;eassumption]].
apply(fresh_split_pool s t _ ret h hp leaf_block live kinds Pool Run Fresh New Post).
- intros _;exact(YcKu s t _ ret hp 64 live kinds key len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as<-;injection V as<-;exact Low.
Qed.
End QaMJ.
Module QaMK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QaK QgM.
Import QaX QAT QaO QbX QAr QZs Q84 Q61 QRE QaMG QaK QyY QaME.
Theorem YcLP {F}(s t:state 64 F)h hp live kinds node offsets p:YdA s h hp live kinds ->live node -> (forall off,List.In off offsets ->off+8<=Yc6(kinds node) /\(Yu4(kinds node) ->off<>32/\off<>40)) ->evaluate(p,s)=(None,t) ->globals t=globals s ->holds(Ylx kinds live)(memory t) ->Ywz(YcLJ node offsets)(memory s)(memory t) ->YdA t h hp live kinds/\forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&Graph&Paths&Keys)In Off Run G Post W.
pose proof(w2n_lt hp)as Lim.
assert(InNode:forall a,YcLJ node offsets a ->YxJ live kinds a).
{ intros a(i&I& ->);destruct(Off i I)as(Size&Safe);exact(proj1(YcKT live kinds(w2n hp)node i ltac:(lia)Blocks In Size Safe)). }
split.
- destruct(YcLK s t(w2n hp)(w2n h+16)kinds live node offsets p None ltac:(lia)Blocks In Off Paths Keys Run W)as(New&High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch)as(x&Ix&Le&_);specialize(Above x Ix);rewrite Yq in Le by lia;lia].
- intros k l((Slice&Disj) &Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(YcFv s t p None k l(w2n hp)(YcLJ node offsets)Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
Theorem YcLQ {F}(s t:state 64 F)h hp live kinds br i child a rhs:YdA s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->YfX live child ->eval s a=Some(ValWord(QyY.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->YdA t h hp live kinds/\forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l.
Proof.
intros Pool In K I C A R E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Ybr _ _ _ _ E)as(_&G);pose proof(w2n_lt hp)as Cap.
pose proof(YcLF s t(w2n hp)kinds live br i child a rhs ltac:(lia)Blocks Graph In K I C A R E)as Post.
apply(YcLP s t h hp live kinds br[32+i*8] (panLang.Store a rhs)Pool In);[|exact E|exact G|exact Post|].
- intros off[<-|[]];rewrite K;split;[change(32+i*8+8<=176);lia|intros[B|B];discriminate].
- destruct(YbT s t a rhs _ _ A R E)as(_&_&Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QaMK.
Module QaML.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QaLx QRE QaMK QaLd QaKX.
Definition YcLR {F}(s t:state 64 F)h hp live kinds br:=exists next more ks,YdA t h next more ks/\more br/\ks br=branch_block/\locals t=locals s/\ (forall n,live n ->more n/\ks n=kinds n) /\ forall k l,YeC s h hp live kinds k l ->YeC t h next more ks k l.
Theorem YcLS {F}(s t:state 64 F)h hp live kinds br v vl ptr size:YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->evaluate(YcEM(strlit "br")v vl,s)=(None,t) ->YcLR s t h hp live kinds br.
Proof.
intros Pool In Kind Br V L Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Ya5 _ _ _ _ Run)as(u&A&B).
destruct(YcK1 s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaQ.Ywz(QaMG.YcLJ br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off[160;168] ->off+8<=Yc6(kinds br) /\(Yu4(kinds br)->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(YcLP s t h hp live kinds br[160;168]_ Pool In Off Run G Post W)as(End&Keep).
exists hp,live,kinds;split;[exact End|split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]]].
Qed.
Lemma YcLT {F}(s:state 64 F)h hp live kinds key len:len<>n2w 0 ->YeC s h hp live kinds key len ->YeC s h hp live kinds(key+n2w 1)%w(len-n2w 1)%w.
Proof.
intros Nz(Data&Low).
assert(L:1<=w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|Ne];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
assert(E:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;exact L);reflexivity).
split;[pose proof(YcKZ s(w2n hp)live kinds key len 1(w2n_lt hp)Data L)as T;rewrite<-E,n2w_w2n in T;exact T|].
intros a(i&I& ->);apply Low;exists(1+i);split;[rewrite E in I;lia|f_equal;rewrite<-word_add_n2w;word_ring].
Qed.
End QaML.
Module QaMM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgM.
Import QaX QAT QaO QbX QAr QRE QaMJ QaMK QaKY QaKW QaKV QaML QF0 QVU QYh.
Theorem YcLU {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcEL lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->YeC s h hp live kinds key len ->evaluate(YcEL lf k l v vl,s)=(None,t) ->YcLR s t h hp live kinds br.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcEK extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
destruct(YcLO start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcLT s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(Ybp6 after key Bytes)as(i&I&Byte).
pose proof(YcEI after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Ygy kinds hp leaf_block n=kinds n).
{ intros n H;unfold Ygy;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
destruct(YcLQ after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block)br i hp _(Var Local lf)New(or_introl In) (eq_trans(Old br In)Kind)I(or_intror(or_intror eq_refl))Addr Leaf Write)as(Post&Frame).
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block).
split;[exact Post|split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]]].
- destruct(Ybr _ _ _ _ Write)as(Loc&_);unfold YcX;cbn[locals set_locals];rewrite Loc;unfold after;cbn[set_var set_locals locals];apply YbUw.
- split;[intros n H;split;[left|apply Old];exact H|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem YcLV {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YZx lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->YeC s h hp live kinds key len ->evaluate(YZx lf k l v vl,s)=(None,t) ->YcLR s t h hp live kinds br.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YZx in At,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrw _ _ _ _ G)in Run;exact(YcLS s t h hp live kinds br v vl ptr size Pool In Kind Br V VL Run).
- rewrite(Ynk _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Side.
eapply(YcLU start s t h hp live kinds br lf k l v vl key len ptr size);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
End QaMM.
Module QaMN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaMJ QaKY QaML QaMM QLW QaB QaKa.
Definition YcLW {F}(s:state 64 F)h hp live kinds k l v vl:=exists key len ptr size,Ya s k key/\Ya s l len/\Ya s v ptr/\Ya s vl size/\YeC s h hp live kinds key len.
Lemma YcLX {F}(start s t:state 64 F)h hp live kinds br lf k l v vl:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YZx lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcLW s h hp live kinds k l v vl ->evaluate(YZx lf k l v vl,s)=(None,t) ->YcLR s t h hp live kinds br.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf)Run.
exact(YcLV start s t h hp live kinds br lf k l v vl key len ptr size M B Site P In Kind Br K L V VL FB FK Buf Run).
Qed.
Lemma YcLY {F}(s t:state 64 F)h hp live kinds next more ks k l v vl:YcLW s h hp live kinds k l v vl -> (forall name w,List.In name[k;l;v;vl] ->Ya s name w ->Ya t name w) -> (forall key len,YeC s h hp live kinds key len ->YeC t h next more ks key len) ->YcLW t h next more ks k l v vl.
Proof.
intros(key&len&ptr&size&K&L&V&VL&Buf)Loc Keep;exists key,len,ptr,size.
split;[apply Loc;[cbn;auto|exact K]|split;[apply Loc;[cbn;auto|exact L]|split;[apply Loc;[cbn;auto|exact V]|split;[apply Loc;[cbn;auto|exact VL]|apply Keep,Buf]]]].
Qed.
Theorem YcLZ {F}(start s t:state 64 F)h hp live kinds ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->YdA s h hp live kinds ->YcLW s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcLW s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists next more ks,YdA t h next more ks/\more hp/\ks hp=branch_block/\ (forall n,live n ->more n/\ks n=kinds n) /\forall key len,YeC s h hp live kinds key len ->YeC t h next more ks key len.
Proof.
intros M B At Pool First Second Run.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YcLN start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YZx(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YZx(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaG one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaG two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Ygy kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Ygy;destruct(decide _);congruence).
assert(F1:YcLW entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcLY;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcLW entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcLY;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(YcLX start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 A)as(h1&live1&ks1&P1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcLW x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcLY;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
destruct(YcLX start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 B2)as(h2&live2&ks2&P2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact R2|split;[exact T2|split]]]].
- intros n H;destruct(Old1 n(or_introl H))as(I&K);destruct(Old2 n I)as(J&L);split;[exact J|rewrite L,K].
unfold ks0,Ygy;destruct(decide _)as[->|];[|reflexivity].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Fit&_) &_);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len(Keep1 key len(Keep key len Buf))).
Qed.
End QaMN.
Module QaMO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Q0W Qax QAr Q8T QaM6 QRE QaLE QaKY QaLb Qa78 QaLa Qa7R Qgh.
Theorem YcLa {F}(start s t:state 64 F)h hp live kinds nib len child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfX live child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Run.
pose proof Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAN s t hp ret C Hp Cap Sc Run)as Fresh.
destruct(YcJ9 start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run)as(New&Post).
destruct(Yb7t s t nib len child ret C Ni Ln Ch Run)as(n&Val&_&K&L&_);rewrite(proj1 Fresh)in Val;injection Val as<-.
split;[exact(proj1 Fresh)|apply Y3Y;exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Ygy kinds hp extension_block);split;[|right;right;reflexivity]].
apply(QRE.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(YcKu s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as<-;injection V as<-;exact Low.
Qed.
Theorem YcLb {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->YfX live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:forall h' r,path_returned_root u h' r ->path_returned_root t h' r).
{ intros h' r H;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E.
destruct(clock s=?0)eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _)in E;[discriminate|];injection E as<-;exact H. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
destruct(YcLa start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(V&Post).
exists hp;split;[exact V|apply End,Post].
Qed.
Theorem YcLc {F}(start s t:state 64 F)h hp live kinds nib pl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y0h s ->YdA s h hp live kinds ->YeC s h hp live kinds nib pl ->YfX live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->evaluate(Y0h,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in Y0h in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r).
{ intro R;destruct(YmR s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child;split;[reflexivity|apply Y3Y;exists hp,live,kinds;auto]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9O s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
eapply(YcLb start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf Valid X Y Z Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaMO.
Module QaMP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q8T Q84 QaLx QRE QLW QaKa QaMN QaMO QaLc QaLb Qdd.
Lemma YcLd {F}(s:state 64 F)h hp live kinds key len part:YeC s h hp live kinds key len ->w2n part<=w2n len ->YeC s h hp live kinds key part.
Proof.
intros((Slice&Away) &Low)Bound.
assert(Sub:forall a,YNd key(w2n part)a ->YNd key(w2n len)a)by(intros a(i&I& ->);exists i;split;[lia|reflexivity]).
split;[split;[|intros a H;apply Away,Sub,H]|intros a H;apply Low,Sub,H].
destruct Slice as[Z|(Fit&Bytes)].
- left;rewrite Z in Bound;change(w2n part<=0)in Bound;rewrite<-(n2w_w2n part);f_equal;lia.
- right;split;[lia|intros i I;apply Bytes;lia].
Qed.
Lemma YcLe {F}(s:state 64 F)h hp live kinds key len off:YeC s h hp live kinds key len ->w2n off<=w2n len ->YeC s h hp live kinds(key+off)%w(len-off)%w.
Proof.
intros(Data&Low)Bound.
assert(E:w2n(len-off)%w=w2n len-w2n off)by(apply word_sub_w2n,WORD_LS,Bound).
split;[pose proof(YcKZ s(w2n hp)live kinds key len(w2n off)(w2n_lt hp)Data Bound)as T;rewrite<-E,!n2w_w2n in T;exact T|].
intros a(i&I& ->);apply Low;exists(w2n off+i);split;[rewrite E in I;lia|f_equal;rewrite<-word_add_n2w,n2w_w2n;word_ring].
Qed.
Theorem YcLf {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJz s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJz,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in YcJz in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y0h,s)=(Some(panSem.Return ret),t))in E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(YgT _ _ _ P)as(oldp& ->);destruct(YgT _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcLW en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcLe s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcLW en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcLe s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(YcLZ start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&_&_&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
exact(YcLc start after u h next more ks ek pl hp ret M B Site Post(Keep ek pl(YcLd s h hp live kinds ek el pl Old B1)) (or_intror Live)X Y Z End).
Qed.
End QaMP.
Module QaMQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr.
Import alignment.
Definition Y3A:=match Yh guestFn__insert_into_leaf with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
End QaMQ.
Module QaMR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QWU Q8T QZs QaLx QRE QVU QLW QaMP QaMQ Qa6H Qa6G QlV.
Lemma YSo {F}(s t:state 64 F)h hp live kinds:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (YdA s h hp live kinds ->YdA t h hp live kinds) /\ forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l.
Proof.
intros Mem G Dom End;split.
- unfold YdA,Yxa,Yx5,YzV,YzC,Ybp4,Yio;rewrite Mem,G,Dom,End;auto.
- unfold YeC,YcKX,YzV,YzC,Ybp4,Yio;rewrite Mem,Dom,End;auto.
Qed.
Theorem YcLg {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3A s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Y3A,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6H.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1O en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YSo s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
apply(YcLf start after u h hp live kinds ek el rk rl pl ptr size ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QaMR.
Module QaMS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv Qd0 QoR Qpt Qjb.
Import Parameters.
Import QNL QvA Qvb QaQ QgX QgM QaP Qnm QdH Qa1 Qgh.
Import QR5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qak QaM1 Qax QaB QaMI Q8T QaM0 QaM4 QWU QaM5 QlV QVU QAT QZs.
Lemma YcLh {F}(s mid:state 64 F)h node:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(While Yd1 YiF,delete_start s)=(None,mid) ->exists r,Ya mid(strlit "res")r/\path_returned_root mid h r/\eval mid Yig=Some(ValWord(n2w 0)).
Proof.
intros C Own Nz Tag N Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbB(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Yd1=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(YiF,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfU YiF eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- destruct(YcLM(dec_clock entry)u h node C Own Nz Tag Node Top Row)as(r&R&Ready&Off&Stack).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;exists r;split;[exact R|split;[exact Ready|cbn[Yig Yvt eval];rewrite Stack;reflexivity]].
Qed.
Theorem YcLi {F}(s t:state 64 F)h node ret:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros C Own Nz Tag Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Next& ->);injection Read as<-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yd1 YiF)(Seq(While Yig YoJ)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yd1 YiF,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 YiF)eq_refl _ _ _ D)).
- destruct(YcLh s u h node C Own Nz Tag Nd D)as(r&Res&Ready&Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(YmR u _(Var Local(strlit "res"))r ret Res E)as(-> & ->);exists r;auto.
Qed.
Theorem YcLj {F}(s t:state 64 F)h node ret:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros C Own Nz Tag Node E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcLi entry finish h node rv C Own Nz Tag N Inner)as(r& -> &Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaG a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcKk done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|change(path_returned_root u h r)].
pose proof(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
unfold path_returned_root,Yxa,Yx5,YzV,YzC,Ybp4,Yio;rewrite Dom,Endian,Memory,(Globals(strlit "heap_ptr")ltac:(discriminate)),(Globals(strlit "mpt_hash_scratch")ltac:(discriminate)),(Globals(strlit "mpt_key_scratch")ltac:(discriminate));exact Ready.
Qed.
Theorem YcLk {F}(start s t:state 64 F)h node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->evaluate(YzH,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Forest Cell Nz Tag E;assert(Own:path_returned_root s h node).
{ destruct(YcKr s h Forest)as(k&len&_&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&Low&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_);rewrite Cell in R;injection R as<-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcLj entry z h node v(YN _ _(proj1 M)_ _ Visit)Own Nz Tag N Run)as(r& -> &Ready).
eapply(YcKo _ h r);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaMS.
Module QaMT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qk6.
Import lemmas.
Import Qlv Quu QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT Qlv QbX QgM Qa6E QgX QdH QbC QSg Quu Qk6.
Definition YcLl(yes rest:prog 64):=If(Cmp asm.Equal(Var Local(strlit "node"))(panLang.Const(n2w 0)))yes(Dec(strlit "k")One(panLang.Load One(increment(strlit "node")(n2w 0)))(Seq YcHC rest)).
Lemma YcLm {F}(s t:state 64 F)yes rest node:code s=Yi ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(YcLl yes rest,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;unfold YcLl in E.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ynk _ _ _ _ G)in E.
destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Run& ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory s(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;destruct(memory s node);reflexivity).
pose proof(YxK s node 0 tag v N Cell Read)as ->.
destruct(Ya5 _ _ _ _ Run)as(u&Reject&_);exact(proj1(YcHD(set_var(strlit "k")(ValWord tag)s)u tag C ltac:(reflexivity)Reject)).
Qed.
Lemma YcLn {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(Yqt,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof. intros C N Nz E;eapply(YcLm s t _ _ node C N Nz);exact E. Qed.
Lemma YcLo {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(YiF,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;destruct(Ya5 _ _ _ _ E)as(mid&Reset&Test);destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Test with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
eapply(YcLm en t _ _ node C Nd Nz);exact Test.
Qed.
End QaMT.
Module QaMU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qk6.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QgM QJ QaZ QdH Qd0 Qlv QoR QaP Qa1 Qns QaMT Qk6 QbC.
Lemma YcLp {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(Ydi,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 4(let v:=fresh "value" in let z:=fresh "end_" in destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&_&_&Inner& ->);clear E;rename Inner into E).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&_).
destruct(Yc5 _ _ _ _ Reset)as(v0& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(YcLn en z node C Nd Nz Choice).
Qed.
Lemma YcLq {F}(s t:state 64 F)g row:ordinary_with_bytes row=true ->eval s g=Some(ValWord(n2w 1)) ->evaluate(While g row,s)=(None,t) ->exists u,evaluate(row,dec_clock s)=(None,u).
Proof.
intros Ord G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Row;[|eauto].
pose proof(YfU row Ord _ _ _ Row)as Ok;destruct r;try contradiction;discriminate E.
Qed.
Theorem YcLr {F}(s t:state 64 F)node ret:code s=Yi ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 3(let fin:=fresh "final" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Inner& ->);injection Read as<-;clear E;rename Inner into E).
lazymatch type of E with evaluate(Seq ?w ?q,?st)=_=>set(entry:=st)in*;change w with(While Yd1 Ydi)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(While Yd1 Ydi,entry))as[[r|]z]eqn:Loop.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- destruct(YcLq entry z Yd1 Ydi eq_refl ltac:(reflexivity)Loop)as(u&Row).
assert(Nd:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(YcLp(dec_clock entry)u node C Nd Nz Row).
Qed.
Theorem YcLs {F}(s t:state 64 F)node ret:code s=Yi ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 3(let fin:=fresh "final" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Inner& ->);injection Read as<-;clear E;rename Inner into E).
lazymatch type of E with evaluate(Seq ?w ?q,?st)=_=>set(entry:=st)in*;change w with(While Yd1 YiF)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(While Yd1 YiF,entry))as[[r|]z]eqn:Loop.
- injection E as ->_;exact(False_rect _(YfU(While Yd1 YiF)eq_refl _ _ _ Loop)).
- destruct(YcLq entry z Yd1 YiF eq_refl ltac:(reflexivity)Loop)as(u&Row).
assert(Nd:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(YcLo(dec_clock entry)u node C Nd Nz Row).
Qed.
End QaMU.
Module QaMV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR QvA QNL Qpt Qvb QaQ.
Import Parameters.
Import Qpt QoR QgM.
Import QaX QAT QbX QvA QR5 QdH QaL8 Qak Qvb QaA QaMU QaM1 Qa1 Qax QgM.
Theorem YcLt {F}(s t:state 64 F)node ret:code s=Yi ->node<>n2w 0 ->Ya s(strlit "node")node ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C Nz Node E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(YcLs entry finish node rv C N Nz Inner).
Qed.
Lemma YcLu {F}(start s t:state 64 F)node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "root")node ->node<>n2w 0 ->evaluate(Ys5,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c;?d;?e]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d),(eval s e);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(YcLr entry z node v(YN _ _(proj1 M)_ _ Visit)N Nz Run).
Qed.
Lemma YcLv {F}(start s t:state 64 F)node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->Ya s(strlit "root")node ->node<>n2w 0 ->evaluate(YzH,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(YcLt entry z node v(YN _ _(proj1 M)_ _ Visit)Nz N Run).
Qed.
End QaMV.
Module QaMW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaLC Qwu Q8T QaMG.
Theorem YcLw {F}(s t:state 64 F)h n ptr len ret:code s=Yi ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\path_returned_root t h n.
Proof.
intros C(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph& [Z|In] &Paths&High)Nz Tag Nd P L E;[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
destruct(YcJ3 s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcJ4 s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=Yc6(kinds n) /\(Q61.Yu4(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaQ.Ywz(YcLJ n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(YcLK s t(w2n hp)(w2n h+16)kinds live n[48;56]YQI(Some(panSem.Return ret))ltac:(lia)Blocks In Offs Paths High E W)as(New&After).
split;[exact R|];exists hp,out,dst,sec,live,kinds;rewrite G.
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Frame;[exact Secure| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;specialize(Above n In);lia.
Qed.
End QaMW.
Module QaMX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr Qs0 QaC Qwu Qpy QYh.
Theorem YcLx {F}(s t:state 64 F):code s=Yi ->evaluate(YQI,s)=(None,t) ->memory t=memory s/\globals t=globals s/\locals t=locals s.
Proof.
intros C E;let p:=eval hnf in YQI in lazymatch p with If ?g ?b panLang.Skip=>change(evaluate(If g b panLang.Skip,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;auto].
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Compare&Q& ->).
rewrite C in L;pose proof(YPG(strlit "memeq")eq_refl vs pc ls rt L(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Q with evaluate(If ?g ?yes panLang.Skip,?en)=_=>set(entry:=en)in*;set(arm:=yes)in Q end.
rewrite evaluate_eqn in Q;cbn[evaluate_body]in Q;destruct(eval entry _)as[[[v]| |]|];try discriminate Q.
destruct(negb _);[exfalso;exact(YbIx arm eq_refl entry u Q)|].
rewrite(evaluate_eqn panLang.Skip)in Q;injection Q as<-.
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]].
unfold YcX,entry;cbn[set_var set_locals locals];apply YbUw.
Qed.
End QaMX.
Module QaMY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q8T Q61 QaLx QRE QaMQ QaMR QaMW QB3 QaMX Qwu.
Theorem YcLy {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yu4(kinds node))by(left;exact Kind).
assert(Old:YeC s h hp live kinds ek el)by(split;[eapply YcKa;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(YxK s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(YxK a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YQI Y3A,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YQI Y3A)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YQI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node;apply(YcLw en mid h node ptr size ret C);[apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))|exact Nz|exact Tag|exact Nd|exact P|exact Ln|exact Probe].
- destruct(YcLx en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YSo en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
apply(YcLg start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold Ya;rewrite Loc;assumption.
Qed.
End QaMY.
Module QaMZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgX QaC QI2 QOv QgM.
Import QaX QAT QbX QAr Q8T Q61 QRE QaMK QaMY QR5 QgM Qa6E QSg Quu QaMG.
Lemma YcLz {F}(s t:state 64 F)h hp live kinds node:code s=Yi ->YdA s h hp live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Y0c,s)=(None,t) ->YdA t h hp live kinds/\locals t=locals s/\ forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l.
Proof.
intros C Pool In N E;pose proof Pool as(out&dst&sec&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Paths&High).
destruct(Ybiw s t node C N E)as(G&Store).
destruct(Ybiu s t node C N E)as(Loc&Away).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Limit.
assert(Size:32<=Yc6(kinds node))by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq)as V;rewrite Yq in V by lia;destruct(decide(n=node))as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(Ylx kinds live)(memory t)).
{ assert(Child:forall a,YfX live(theWord(memory s a)) ->YfX live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln)as(T&Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn[YET]in*;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off[8;16;24] ->off+8<=Yc6(kinds node) /\(Yu4(kinds node) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:Ywz(YcLJ node[8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(YcLP s t h hp live kinds node[8;16;24]Y0c Pool In Offs E G Post W)as(Ready&Keep);auto.
Qed.
Lemma YcM0 {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r,Ya t dst r/\path_returned_root t h r.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YB6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(YcLy start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run)as(r& -> &Post).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Definition Yk0 {F}(s:state 64 F)key len level ptr size:=Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\Ya s(strlit "vptr")ptr/\Ya s(strlit "vlen")size.
Theorem YcM1 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->evaluate(Yqt,s)=(None,t) ->exists r,Ya t(strlit "r")r/\path_returned_root t h r/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcHD en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:Yk0 u key len level ptr size).
{ unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(YcM0 start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Choice)as(r&R&Ready).
exists r;split;[apply YcJ;[discriminate|exact R]|split;[exact Ready|]].
intros k w Kr Kk H;apply YcJ;[congruence|].
destruct(YqI _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaMZ.
Module QaMa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QRE QgM QaMZ QaM9 Qns Qnm QdH QoM QbC.
Theorem YcM2 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->evaluate(Ydi,s)=(None,t) ->YcL2 t h.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)E.
unfold Ydi,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(Yc5 _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\Yk0 en key len level ptr size).
{ unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
destruct(YcM1 start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice)as(r&R&Ready&Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
destruct(YcL3 last _ h r ltac:(rewrite Code;exact(YN _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Ready(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply YcJ;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply YcJ;try discriminate;exact Off]].
Qed.
End QaMa.
Module QaMb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q8T QRE QgM QaMZ QaM9 Qns QdH QoM Qa6Q Qd0 Qa1 Qgh QaMa.
Lemma YcM3 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->evaluate(While Yd1 Ydi,s)=(None,t) ->YcL2 t h.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys E;assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcM2 start(dec_clock s)u h hp live kinds node key len level ptr size M B Site Nd Slot Pool In Kind Nz Buf Keys Row)as(r&R&Ready&Off).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcM4 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\path_returned_root t h r.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Yk0 entry key len level ptr size)by(unfold entry,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(YcM3 start entry u h hp live kinds node key len level ptr size M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Loop)as(r&R&Ready&Off).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaMb.
Module QaMc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaMZ QR5 QgM QdH QaL8 QaM5 QaM0 QaMb QaM4 Q8T.
Theorem YcM5 {F}(start s t:state 64 F)h node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->evaluate(Ys5,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own Cell Nz Tag E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKr s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:YdA s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:YeC s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(YfI p ltac:(congruence))as(ptr& ->);destruct(YfI l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)ptr size)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:YeC entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(YcM4 start entry z h hp live kinds node key len(n2w 0)ptr size v M B Visit N Pool In Kind Nz Buf0 Keys Run)as(r& -> &Ready).
eapply(YcKo _ h r);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaMc.
Module Qxx.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QQ QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem QSF.
Import words.
Import Qa3 FrameIterationWork Qww QAw Qbn Qao QJ QaP Qf0.
Import Qiu Qa2 QgB QbT Qn0 Qlw QE2.
Lemma YcM6 {F} root(start s:state 64 F)price cap: (Ym1 s ->exists n,Yfx s n/\ n<=cap) ->Y0Q root start ->YbZ root start YR price ->reached root start Yce s ->mapped s ->QbT.Ybq s Yce(4+(4+price)*cap).
Proof.
intros Initial Pay Row Site M r t k E NT W.
assert(Entry:exists j,YayI root start s j/\ j<=cap).
{ destruct(classical_dec(Ym1 s))as[On|Off].
- destruct(Initial On)as(n&Bal&Bound);exists n;split;[split;[exact Site|split;[exact M|right;exact Bal]]|exact Bound].
- exists 0;split;[split;[exact Site|split;[exact M|left;auto]]|lia]. }
destruct Entry as(j&Inv&Bound);eapply N.le_trans with(m:=4+(4+price)*j);[|nia].
refine(Yos YA Yap YR(YayI root start)price _ j s r t Inv E NT k W).
intros a n v res u(Here&Map&Info)Guard NZ Fuel Run Good.
assert(On:Ym1 a)by(exists v;auto).
destruct Info as[(Off&_)|Bal];[contradiction|];pose proof(Yaxy a n Bal)as Positive.
split.
- intros h H;apply(Row(dec_clock a)res u h);try assumption.
eapply reached_child;[exact Here|eapply while_body_run;[exact Guard|exact NZ|lia]].
- destruct res as[res|];[destruct res|];try solve[lia|exfalso;exact(Yai2 _ _ _ Run)].
assert(Next:reached root start Yce u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(YI _ _ _ _ Run Map)as Mu.
destruct(classical_dec(Ym1 u))as[Active|Off].
+destruct(Pay _ _ _ Here Map On ltac:(lia)Bal Run Active)as(h&B&Less).
exists h;split;[exact Less|split;[exact Next|split;[exact Mu|right;exact B]]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Import QbT Qn0 Qlw.
Theorem YcM7 {F} root(start:state 64 F)price cap:Y0Q root start ->(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n,Yfx s n/\n<=cap) ->YbZ root start YR price ->YbZ root start(Yh guestFn_run_frames)(9+(4+price)*cap).
Proof.
intros Steps Initial Row s r t k Site M E NT W.
change(9+(4+price)*cap)with(9+(4+price)*cap).
replace(9+(4+price)*cap)with(2+(1+((4+(4+price)*cap)+2)))by lia.
apply(Ypt(strlit "go")One(panLang.Const(n2w 1)) (Seq Yce(panLang.Return(panLang.Const(n2w 0))))s t r k _);[|exact E|exact NT|exact W].
intros v[= <-]u o h Run Good Work;refine(Yr1 _ Yce _(4+(4+price)*cap)2 _ _ o u h Run Good Work).
- apply(YcM6 root start _ price cap);[intro;destruct(Initial _ Site M)as(n&Pot&Bound);exists n;split;[exact(YMr s(set_var(strlit "go")(ValWord(n2w 1))s)n eq_refl eq_refl Pot)|exact Bound]|exact Steps|exact Row| |exact M].
eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;reflexivity]|apply seq_left_run].
- intros mid _ res z n _ _ H;rewrite QbM.YaO in H;injection H as<-;reflexivity.
Qed.
End Qxx.
Module Q70.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem Qmd Qbx.
Import HostMemory.
Import FrameIterationWork.
Import QmS Qj0 Qxg Qsy QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import QDk Qb0 QmS Qmd.
Definition YcM8:=9+(4+Ybrk)*YYi.
Definition YcM9:=YaI(YbrW YcM8)(strlit "process_message_call").
Definition YcMA:=Eval vm_compute in match YcM9 with Some n=>n|None=>0 end.
Definition YcMB:=Ybsn YcMA YbrO.
Definition YcMC:=Eval vm_compute in match YcMB with Some n=>n|None=>0 end.
End Q70.
Module QGi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QG Qlc QiZ QCF Quj Qk8 QAR.
Local Opaque guestAst Yi evaluate.
Import QCu Qcs Qow Q8G.
Import alignment.
Import Parameters.
Import QSl Qcc Qai Qcy QaKA QaKL.
Lemma YcMD {F} tag(s:state 64 F): (forall scratch frame,eval s(Yb5u tag)=Some(ValWord scratch) ->eval s(Yb5v tag)=Some(ValWord frame) ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ Y0K scratch frame) ->YcDi tag s=true.
Proof.
intros Order;unfold YcDi,YcCp.
destruct(eval s(Yb5u tag))as[[[scratch]| | ]|]eqn:S;try reflexivity.
destruct(eval s(Yb5v tag))as[[[frame]| | ]|]eqn:Fm;try reflexivity.
destruct(Order scratch frame eq_refl eq_refl)as(End&Align&P).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,YcDe.
apply aligned_iff in Align;change(2^3)with 8 in Align;tauto.
Qed.
Lemma YcME {F} (start limit:state 64 F)scratch frame:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(clock limit+1) ->YB QG.entry_call start(clock limit+1) ->YbMR start limit scratch frame ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ Y0K scratch frame.
Proof.
intros M Base Prior Pairs Launch.
destruct(YbMS _ _ _ _(proj1 M)Launch)as(old& (tail&At) &Old&Sp&Fp).
destruct(Yme start old(DecCall sk One(strlit "scratch_mark")[]tail)(clock limit+1)M Base Prior Pairs eq_refl At ltac:(lia))as(hp&fp&sp& (_&FG&SG) &_&_&Low&Ord&End&_&Al&Align).
rewrite Sp in SG;injection SG as<-;rewrite Fp in FG;injection FG as<-.
exact(conj End(conj Align(conj Low(conj Ord Al)))).
Qed.
End QGi.
Module Q2R.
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
Import QAw.
Open Scope N_scope.
Import Qea QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qh6 QdX QQ QbQ QA9 Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiH Qch.
Lemma YcMF {F}(s t:state 64 F)ev rec err ret:mapped s ->empty_word s ->Yre s ev rec ->w2n rec+104<=w2n ev ->Yer ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return ret),t) ->Yre t ev rec.
Proof.
intros M[empty Empty] (Ev&Rec&Tag)Sep(Room&Access)Err Run.
pose proof(proj1 M)as C.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(Yl s ev 64)as[reg]eqn:R;destruct(Yl s ev 192)as[spill]eqn:S;destruct(Yl s ev 184)as[spent]eqn:P.
pose proof(Yfl s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(Yayg s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YNU s t ev rec ret C Ev Rec Run)as(Et&Ct&Off).
split;[exact Et|split;[exact Ct|unfold Yl;rewrite Safe;[exact Tag|split]]].
- intros j J Eq;apply(f_equal w2n)in Eq;destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !YxH in Eq by lia;lia.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.
Lemma YcMG {F}(s t:state 64 F)ev rec ret:Yre s ev rec ->evaluate(Y8V,s)=(Some(panSem.Return ret),t) ->Yre t ev rec.
Proof.
intros(E&R&Tag)Run;destruct(YLE s t rec ret R Run)as(G& [Eq|(_&Keep)]);unfold Yre;rewrite G;split;[exact E|split;[exact R|]|exact E|split;[exact R|]];unfold Yl.
- rewrite Eq;exact Tag.
- rewrite Keep;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Q2R.
Module QaMd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QC2 QA9 QdI QJ Qab Qaj QN QT QaM Qa1 QcL.
Open Scope N_scope.
Local Abbreviation YfO:= (Yh guestFn_frame_start).
Local Definition prologue_call:prog 64:=Call(Some(Some(Local,strlit "done"),Some(strlit "EvmErr",(strlit "err",Y4w)))) (strlit "frame_prologue") [].
Local Example start_body_shape:YfO=Dec(strlit "err")One(Const(n2w 0)) (Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call Y8V)).
Proof. reflexivity. Qed.
Local Example YcMH:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Definition YcMI {F}(s:state 64 F):state 64 F:=set_locals FEMPTY(dec_clock s).
Theorem YcMJ {F}(s:state 64 F):code s=Yi ->clock s<>0 ->reached YfO s prologue(YcMI s).
Proof.
intros Code Tick.
set(bound:=set_var(strlit "err")(ValWord(n2w 0))s).
set(at_call:=set_var(strlit "done")(ValWord(n2w 0))bound).
unfold YcMI.
change(set_locals FEMPTY(dec_clock s))with(set_locals FEMPTY(dec_clock at_call)).
assert(Enter:QJ.entry_call at_call(strlit "frame_prologue")[]prologue FEMPTY One).
{ exists[];split;[reflexivity|split;[|exact Tick]].
unfold lookup_code;change(code at_call)with(code s);rewrite Code,YcMH.
lazymatch goal with|-context[bool_decide ?P]=>assert(Shape:bool_decide P=true)by(apply bool_decide_spec;constructor)end;rewrite Shape;reflexivity. }
refine(reached_child _ _ prologue_call at_call _ _ _(called_run _ _ _ _ _ _ _ Enter)).
refine(reached_child _ _(Seq prologue_call Y8V)at_call _ _ _(seq_left_run _ _ _)).
refine(reached_child _ _(Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call Y8V))bound _ _ _ _);[|eapply dec_run;reflexivity].
rewrite start_body_shape.
refine(reached_child _ _ _ s _ _(reached_root _ _)_).
eapply dec_run;reflexivity.
Qed.
Theorem YcMK {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yj entry=Yj s/\code entry=Yi/\ reached(Yh guestFn_frame_start)s prologue entry/\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yx before=Yx z) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yj handler=Yj z/\code handler=Yi/\evaluate(Y4w,handler)=(None,before))) /\ evaluate(Y8V,before)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|].
apply N.eqb_neq in Tick.
change(clock s<>0)in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(At:reached(Yh guestFn_frame_start)s prologue entry).
{ exact(YcMJ s C Tick). }
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[left;exists v;auto|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y4w in B2 end.
destruct(evaluate(Y4w,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiM Y4w eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End QaMd.
Module Qc0.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbI.
Open Scope N_scope.
Import QN QJ QbI.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YcML {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue.
Fixpoint keeps_local(key:varname)(p:prog 64):bool:=match p with|Assign Local x _|Primitive x _ _|ShMemLoad _ Local x _=>negb(bool_decide(key=x)) |Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>keeps_local key b|Seq a b|If _ a b=>keeps_local key a&&keeps_local key b|Call(Some(d,h))_ _=>(match d with Some(Local,x)=>negb(bool_decide(key=x)) |_=>true end) && (match h with Some(_,(ev,b))=>negb(bool_decide(key=ev)) &&keeps_local key b|None=>true end) |_=>true end.
Fixpoint no_return(p:prog 64):bool:=match p with|panLang.Return _|Call None _ _=>false|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>no_return b|Seq a b|If _ a b=>no_return a&&no_return b|Call(Some(_,h))_ _=>match h with Some(_,(_,b))=>no_return b|None=>true end|_=>true end.
Lemma YcMM(m:fmap varname(v 64))x o k:FLOOKUP(res_var m(x,o))k=if decide(x=k)then o else FLOOKUP m k.
Proof. destruct o as[w|];cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(x=k));reflexivity. Qed.
Lemma YcMN {F}(st u:state 64 F)x key:(x<>key ->FLOOKUP(locals u)key=FLOOKUP(locals st)key) ->FLOOKUP(res_var(locals u)(x,FLOOKUP(locals st)x))key=FLOOKUP(locals st)key.
Proof. intros H;rewrite YcMM;destruct(decide(x=key))as[<-|D];[reflexivity|exact(H D)]. Qed.
Lemma Yhx {F}(s:state 64 F)x v key:x<>key ->FLOOKUP(locals(set_var x v s))key=FLOOKUP(locals s)key.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key));[contradiction|reflexivity]. Qed.
Lemma YcMO(key x:varname):negb(bool_decide(key=x))=true ->x<>key.
Proof. intros N E;subst;rewrite(proj2(bool_decide_spec(key=key))eq_refl)in N;discriminate N. Qed.
Theorem YeO {F} key(x:prog 64*state 64 F):keeps_local key(fst x)=true ->forall r t,evaluate x=(r,t) ->YcML r ->FLOOKUP(locals t)key=FLOOKUP(locals(snd x))key.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros K r t E N.
assert(Desc:forall q u,child_run p st q u ->keeps_local key q=true ->forall rr v,evaluate(q,u)=(rr,v) ->YcML rr ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros q u Step Kq rr v Ev Nv;exact(IH(q,u)(YPw _ _ _ _ Step)Kq rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;cbn[keeps_local]in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;cbn[set_locals locals].
apply YcMN;intros D;rewrite(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B N);exact(Yhx st x val key D).
-   destruct(eval st e);[|injection E as<- <-;reflexivity];destruct(is_valid_value _ _ _ _);injection E as<- <-;[|reflexivity].
destruct vk;[exact(Yhx st x _ key(YcMO _ _ K))|reflexivity].
-   destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;reflexivity];destruct(pan_primop _ _);[|injection E as<- <-;reflexivity].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[exact(Yhx st x _ key(YcMO _ _ K))|reflexivity].
-   apply Bool.andb_true_iff in K as(K1&K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as<- <-;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L N).
+rewrite(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E N);exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L(or_introl eq_refl)).
-   apply Bool.andb_true_iff in K as(K1&K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E N)|exact(Desc _ _ Step K2 _ _ E N)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+destruct res;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D];try solve[injection E as<- <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_introl eq_refl)))];try solve[rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E N);exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_intror eq_refl)))].
+rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E N).
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_introl eq_refl)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
+destruct(negb _)in E;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|reflexivity].
apply Bool.andb_true_iff in K as(K1&_);exact(Yhx _ name _ key(YcMO _ _ K1)).
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
apply Bool.andb_true_iff in K as(_&Kh);apply Bool.andb_true_iff in Kh as(Ke&Kb).
rewrite(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kb _ _ E N).
exact(Yhx _ binding _ key(YcMO _ _ Ke)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-;cbn[set_locals locals].
apply YcMN;intros D;rewrite(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail N).
exact(Yhx _ x val key D).
-   destruct vk.
+destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(lookup_kvar Local x st)as[[[old]| | ]|];try solve[injection E as<- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D|exact(Yhx _ x _ key(YcMO _ _ K))].
+repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
Theorem no_return_sound {F}(x:prog 64*state 64 F):no_return(fst x)=true ->forall r t,evaluate x=(r,t) ->forall v,r<>Some(panSem.Return v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->no_return q=true ->forall v,evaluate(q,u)<>(Some(panSem.Return w),v)).
{ intros q u Step Kq v Ev;exact(IH(q,u)(YPw _ _ _ _ Step)Kq _ _ Ev w eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;cbn[no_return]in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as ->_;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ B).
- apply Bool.andb_true_iff in K as(K1&K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as ->_;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ E).
- apply Bool.andb_true_iff in K as(K1&K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ E)|exact(Desc _ _ Step K2 _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+destruct res;try discriminate E;try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ E)];injection E as ->_;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ B).
+exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct o as[[dst h]|];[|discriminate K].
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|].
destruct dst as[[k name]|];[destruct(is_valid_value _ _ _ _)in E|];discriminate E.
+destruct h as[[label[binding body]]|];[|discriminate E].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|discriminate E].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_&&_)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V].
apply bool_decide_spec in T;exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try discriminate E.
destruct(_&&_)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as ->_.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ Tail).
Qed.
End Qc0.
Module QEM.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QcI Qaf Qwl QbI Qbs.
Open Scope N_scope.
  Definition YcMP {F} root(start:state 64 F)addr cut:= (forall e value s dst v,reached root start(Store e value)s ->cut<=clock s ->eval s e=Some(ValWord dst) ->eval s value=Some v ->misses_words addr dst(flatten v)) /\ (forall e value s dst,reached root start(StoreByte e value)s ->cut<=clock s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).
Section Clocked.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64) (cut:N).
Hypothesis Code:code start=Yi.
Hypothesis Layout:YcMP root start addr cut.
Lemma YcMQ cmd st:reached root start cmd st ->cut<=clock st ->(forall q u,~child_run cmd st q u) ->YfJ cmd st addr.
Proof.
intros Reach Cst Leaf;split.
- intros e value s dst v R;destruct(Ya3 _ _ _ _ R)as[(-> & ->)|(q&u&Step&_)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj1 Layout e value s dst v Reach Cst).
- intros e value s dst R;destruct(Ya3 _ _ _ _ R)as[(-> & ->)|(q&u&Step&_)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj2 Layout e value s dst Reach Cst).
Qed.
Ltac clk:=cbn[clock set_var set_locals dec_clock set_clock set_memory set_globals set_kvar set_global empty_locals]in*;lia.
Lemma YcMR(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->YqZ(fst x)=true ->forall r t,evaluate x=(r,t) ->cut<=clock t ->memory t addr=memory(snd x)addr.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Reach Q r t E Cut.
pose proof(YN _ _ Code _ _ Reach)as Cs.
pose proof(evaluate_clock _ _ _ _ E)as Ct.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->cut<=clock v ->memory v addr=memory u addr).
{ intros q u Step;exact(IH(q,u) (YPw _ _ _ _ Step) (reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
assert(Cst:cut<=clock st)by lia.
destruct p;try solve[exact(f_equal(fun m=>m addr) (YaeV _ _ _ _ _ _ E))|exact(f_equal(fun m=>m addr) (YaxM _ _ _ _ _ _ _ E))|lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1(YaxI cmd st addr(YcMQ cmd st Reach Cst ltac:(intros ? ? Step;inversion Step)))cmd eq_refl _ _ _(reached_root _ _)E)end|exact(proj2(YaxI _ st addr(YcMQ _ st Reach Cst ltac:(intros ? ? Step;inversion Step)))_ _ eq_refl _ _ _(reached_root _ _)E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;apply bool_decide_spec in Q;subst;exact(f_equal(fun m=>m addr) (YaeW _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];injection E as<- <-;destruct v;reflexivity].
- destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B ltac:(clk)).
- destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ L)as D.
destruct o;[injection E as<- <-;exact(D Cut)|].
pose proof(evaluate_clock _ _ _ _ E)as Cr.
rewrite(Desc _ _(seq_right_run _ _ _ _ L)_ _ E Cut);exact(D ltac:(lia)).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E Cut).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact(D Cut)].
all:pose proof(evaluate_clock _ _ _ _ E)as Cr.
all:refine(eq_trans(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)_ _ E Cut) (D ltac:(lia)));auto.
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;exact(D ltac:(clk))].
+destruct(negb _)in E;[injection E as<- <-;exact(D ltac:(clk))|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;exact(D ltac:(clk))].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;destruct k;exact(D ltac:(clk)).
+destruct o as[[dst[[label[key body]]|]]|];try solve[injection E as<- <-;exact(D ltac:(clk))].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(D ltac:(clk))].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact(D ltac:(clk))].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact(D ltac:(clk))].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(evaluate_clock _ _ _ _ E)as Cr.
exact(eq_trans(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ _ E Cut) (D ltac:(clk))).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact(D ltac:(clk))].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D ltac:(clk))];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(evaluate_clock _ _ _ _ Tail)as Cr.
exact(eq_trans(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail ltac:(clk)) (D ltac:(clk))).
Qed.
End Clocked.
  End QEM.
Module Qx4.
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
Import SourceSemantics Parameters.
Import QT QN QU QQ Qaa QZ Qap Qa4 Qg5 Qa1 QbQ QkO.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Inductive cont_chain {F}(s:state 64 F)(base:word 64)(floor:N):word 64->Prop:= |chain_base:cont_chain s base floor base|chain_link rec parent prev kind:floor<=w2n rec ->w2n rec+104<=scratchEnd ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->Yl s rec 16=panSem.Word kind ->kind<>n2w 0 ->YH parent ->floor<=w2n parent ->cont_chain s base floor prev ->cont_chain s base floor rec.
  Lemma YcMS(rec:word 64)floor off:floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->floor<=w2n(rec+n2w off)%w.
Proof.
intros Lo Hi Off;rewrite Yq;[lia|].
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YcMT {F}(s t:state 64 F)floor(rec:word 64)off: (forall a,floor<=w2n a ->memory t a=memory s a) ->floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->Yl t rec off=Yl s rec off.
Proof. intros Keep Lo Hi Off;unfold Yl;apply Keep;exact(YcMS rec floor off Lo Hi Off). Qed.
  Lemma chain_frame {F}(s t:state 64 F)base floor rec: (forall a,floor<=w2n a ->memory t a=memory s a) ->cont_chain s base floor rec ->cont_chain t base floor rec.
Proof.
intros Keep Chain;induction Chain as[|rec parent prev kind Lo Hi P V K Nz Fr Fl _ IH];[apply chain_base|].
apply(chain_link t base floor rec parent prev kind Lo Hi);try assumption;rewrite(YcMT s t floor rec);try assumption;lia.
Qed.
    Lemma YcMU {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_global k v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as<-;exists v;split;reflexivity.
Qed.
  Definition Y7B:prog 64:=Assign Global(strlit "ev")(Var Local(strlit "parent")).
Definition YZ2:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(increment(strlit "rec")(n2w 8))).
Definition YcMV(x y:prog 64):bool:=match x,y with|Assign Global k(Var Local p),Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c])))_=>bool_decide(k=strlit "ev") &&bool_decide(p=strlit "parent") &&bool_decide(k'=strlit "cur_cont") &&bool_decide(r=strlit "rec") &&bool_decide(c=n2w 8) |_,_=>false end.
Fixpoint pops_at(p:prog 64):bool:=match p with|Seq x y=>YcMV x y||pops_at x||pops_at y|If _ x y=>pops_at x||pops_at y|While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>pops_at x|_=>false end.
  Lemma YcMW {F}(s t:state 64 F)fp sp ret:code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\YH child/\w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&P&Body&_).
destruct(YTx _ _ _ _ _ _ _ _(or_intror(ex_intro _ ret eq_refl))Body)as(vs&p&ls&sh&value&u&z&Args&Look&New&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YaMX entry u fp sp value C Fp Sp Low Order Hi New)as(child& -> &Record&Gap).
exists child;split;[|exact(conj Record Gap)].
eapply(Y2k _ _ checked_open_return);[|exact Tail];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
  Lemma YcMX {F}(s t:state 64 F)parent prev kind msg fp sp len gas bank ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->empty_word s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists(child rec:word 64),ret=ValWord child/\YH child/\w2n child+280<=w2n sp/\w2n rec+104<=w2n child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yl t rec 0=panSem.Word parent/\Yl t rec 8=panSem.Word prev/\Yl t rec 16=panSem.Word kind/\ (forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(YVJ s t parent kind msg fp sp len gas bank ret M Ev(ex_intro _ prev Cc)K Msg Fp Sp Order Place Room Len Fit Gas Bank Run)as(child&Keep& -> &Evt&Gap&_&_&_& (rec&Rt&Below)).
destruct(YcMW s t fp sp _(proj1 M)Fp Sp Low Order Hi Run)as(child' &E' &Record&_);injection E' as<-.
destruct(Y5o s t parent prev kind msg _(proj1 M)Ev Cc K Msg Run)as(child' &rec' &_&_&Rt' &L0&L8&L16&_).
rewrite Rt in Rt';injection Rt' as<-.
exists child,rec;split;[reflexivity|split;[exact Record|split;[exact Gap|split;[exact Below|split;[exact Evt|split;[exact Rt|]]]]]].
split;[unfold Yl;rewrite(proj1 WORD_ADD_0 rec);exact L0|split;[exact L8|split;[exact L16|exact(Keep Empty)]]].
Qed.
    End Qx4.
Module QpM.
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
Import SourceSemantics Parameters.
Import QT QN QU QQ Qaa QZ QEV Qap QbQ Qx4.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Inductive framed_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:= |framed_base ev:w2n base+104<=w2n ev ->YH ev ->Yl s base 16=panSem.Word(n2w 0) ->framed_chain s base base ev|framed_link rec ev parent prev kind:w2n rec+104<=w2n ev ->YH ev ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->Yl s rec 16=panSem.Word kind ->kind<>n2w 0 ->w2n ev+280<=w2n prev ->framed_chain s base prev parent ->framed_chain s base rec ev.
Definition YcMY {F}(s:state 64 F)base oev ocont rec ev:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ framed_chain s base rec ev/\Yl s base 0=panSem.Word oev/\Yl s base 8=panSem.Word ocont.
  Definition YcMZ(rec ev a:word 64):=w2n rec<=w2n a<w2n rec+24 \/w2n ev+280<=w2n a.
Lemma YcMa {F}(s:state 64 F)base rec ev:framed_chain s base rec ev ->w2n rec+104<=w2n ev/\YH ev.
Proof. intros[ev' B R _|rec' ev' parent prev kind B R _ _ _ _ _ _];exact(conj B R). Qed.
Lemma Yuu ev:YH ev ->w2n ev+280<=scratchEnd/\scratchStart<=w2n ev.
Proof. intros(Lo&Hi&_);lia. Qed.
Lemma cell_offset(rec ev:word 64)k:YH ev ->w2n rec+104<=w2n ev ->k<=104 ->w2n(rec+n2w k)%w=w2n rec+k.
Proof.
intros R B K;destruct(Yuu ev R)as(Hi&_);apply Yq.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YcMb {F}(s:state 64 F)base rec ev:framed_chain s base rec ev ->rec=base \/w2n ev+280<=w2n base.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[left;reflexivity|right].
destruct IH as[<-|Far];[lia|destruct(YcMa s base prev parent Tail)as(Bp&_);lia].
Qed.
Lemma YcMc {F}(s:state 64 F)base rec ev:framed_chain s base rec ev ->w2n base+104<=scratchEnd.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[|exact IH].
destruct(Yuu ev R);lia.
Qed.
Lemma YcMd {F}(s:state 64 F)base rec ev k:framed_chain s base rec ev ->k<=104 ->w2n(base+n2w k)%w=w2n base+k.
Proof.
intros Chain Kk;pose proof(YcMc s base rec ev Chain)as Hi;apply Yq.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
    Theorem YcMe {F}(s t:state 64 F)oev ocont msg fp sp len gas bank ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) ->Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->empty_word s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists(child rec:word 64),ret=ValWord child/\w2n child+280<=w2n sp/\YcMY t rec oev ocont rec child.
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(YcMX s t oev ocont(n2w 0)msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run)as(child&rec& -> &Record&Gap&Below&Evt&Rt&L0&L8&L16&_).
exists child,rec;split;[reflexivity|split;[exact Gap|]].
exact(conj Evt(conj Rt(conj(framed_base t rec child Below Record L16)(conj L0 L8)))).
Qed.
    Definition exit_ev:prog 64:=Assign Global(strlit "ev")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 0)])).
Definition YcMf:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 8)])).
Definition YcMg(x y:prog 64):bool:=match x,y with|Assign Global k(panLang.Load One(Op asm.Add[Var Global c;panLang.Const z])),Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Global c';panLang.Const e])))_=>bool_decide(k=strlit "ev") &&bool_decide(c=strlit "cur_cont") &&bool_decide(z=n2w 0) &&bool_decide(k'=strlit "cur_cont") &&bool_decide(c'=strlit "cur_cont") &&bool_decide(e=n2w 8) |_,_=>false end.
Fixpoint exits_at(p:prog 64):bool:=match p with|Seq x y=>YcMg x y||exits_at x||exits_at y|If _ x y=>exits_at x||exits_at y|While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>exits_at x|_=>false end.
Lemma YcMh {F}(s:state 64 F)k w step:FLOOKUP(globals s)k=Some(ValWord w) ->eval s(Op asm.Add[Var Global k;panLang.Const step])=Some(ValWord(w+step)%w).
Proof.
intro H;cbn[eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(w+(step+n2w 0))%w)=Some(ValWord(w+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YcMi {F}(u u1 u2:state 64 F)base oev ocont rec ev:YcMY u base oev ocont rec ev ->Yl u rec 16=panSem.Word(n2w 0) ->evaluate(exit_ev,u)=(None,u1) ->evaluate(YcMf,u1)=(None,u2) ->rec=base/\FLOOKUP(globals u2)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u2)(strlit "cur_cont")=Some(ValWord ocont) /\ memory u2=memory u.
Proof.
intros(Ev&Cc&Chain&O0&O8)K E1 E2.
assert(Rb:rec=base).
{ destruct Chain as[|rec' ev' parent prev kind _ _ _ _ K' Nz _ _];[reflexivity|rewrite K' in K;injection K as ->;contradiction]. }
subst rec.
destruct(YcMU _ _ _ _ E1)as(v1&V1& ->).
destruct(Y0j _ _ _ _(YcMh _ _ _(n2w 0)Cc)V1)as(w1& -> &M1).
change(Yl u base 0=panSem.Word w1)in M1;rewrite O0 in M1;injection M1 as<-.
destruct(YcMU _ _ _ _ E2)as(v2&V2& ->).
assert(Cc1:FLOOKUP(globals(set_global(strlit "ev")(ValWord oev)u))(strlit "cur_cont")=Some(ValWord base))by(cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact Cc).
destruct(Y0j _ _ _ _(YcMh _ _ _(n2w 8)Cc1)V2)as(w2& -> &M2).
change(Yl u base 8=panSem.Word w2)in M2;rewrite O8 in M2;injection M2 as<-.
split;[reflexivity|];cbn[set_global set_globals globals memory];rewrite !FLOOKUP_UPDATE;cbn.
exact(conj eq_refl(conj eq_refl eq_refl)).
Qed.
  Lemma YcMj {F} a e(s t:state 64 F):evaluate(panLang.Store a e,s)=(None,t) ->exists dst v m,eval s a=Some(ValWord dst) /\eval s e=Some v/\mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m/\t=set_memory m s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s a)as[[[dst]| |]|];try discriminate;destruct(eval s e)as[v|];try discriminate.
destruct(mem_stores _ _ _ _)as[m|]eqn:S;[|discriminate];intro E;injection E as<-.
exists dst,v,m;repeat split;assumption.
Qed.
End QpM.
Module Qeh.
Import Base Classical.
Import words.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QcI Qag QEM Qaa Qap Qx4 QpM.
Open Scope N_scope.
  Definition YcMk:list funname:=map strlit["frame_open";"finish_child";"run_frames";"process_message";"process_create_message"].
Fixpoint callees(p:prog 64):list funname:=match p with|Seq a b|If _ a b=>callees a++callees b|While _ b|Dec _ _ _ b=>callees b|DecCall _ _ f _ b=>f::callees b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::callees b|panLang.Call _ f _=>[f] |_=>[]end.
Definition body_named(f:funname):prog 64:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with|Some(_,(_,(b,_)))=>b|None=>panLang.Skip end.
Fixpoint call_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::r=>if existsb(fun g=>bool_decide(g=f))seen then call_closure n seen r else call_closure n(f::seen)(callees(body_named f)++r)end end.
Definition YcMl(f:funname):bool:=existsb(fun g=>existsb(fun h=>bool_decide(g=h))YcMk)(call_closure 5000[] [f]).
Definition YcMm:list funname:=Eval vm_compute in List.filter(fun f=>negb(YcMl f))(map fst(functions guestAst)).
Definition neutral(f:funname):bool:=existsb(fun g=>bool_decide(g=f))YcMm.
Example neutral_frame_globals:List.forallb(Qag.entry_ok(strlit "ev")neutral)(functions guestAst)=true/\ List.forallb(Qag.entry_ok(strlit "cur_cont")neutral)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Neutral.
Context {F:Type}.
  Lemma YcMn(st:state 64 F)f args pc ls sh p u:code st=Yi ->neutral f=true ->QJ.entry_call st f args pc ls sh ->reached pc(set_locals ls(dec_clock st))p u ->FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals st)(strlit "ev") /\ FLOOKUP(globals u)(strlit "cur_cont")=FLOOKUP(globals st)(strlit "cur_cont").
Proof.
intros C N Entry Path;destruct neutral_frame_globals as(Gev&Gcc).
split;[exact(proj2(Yaf(strlit "ev")neutral Gev pc(set_locals ls(dec_clock st))p u C(YCw(strlit "ev")neutral Gev st f args pc ls sh C Entry N)Path))|exact(proj2(Yaf(strlit "cur_cont")neutral Gcc pc(set_locals ls(dec_clock st))p u C(YCw(strlit "cur_cont")neutral Gcc st f args pc ls sh C Entry N)Path))].
Qed.
  End Neutral.
  Lemma YcMo(ev a:word 64)k ws:YH ev ->k+8*N.of_nat(length ws)<=280 -> (w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a(ev+n2w k)%w ws.
Proof.
intros R;destruct(Yuu ev R)as(Hi&Lo);revert k;induction ws as[|w ws IH];intros k Fit Out;[exact I|].
cbn[misses_words length]in*;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Yq in Eq; [|unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia];lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;[lia|exact Out].
Qed.
End Qeh.
Module Qs9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QbI.
Open Scope N_scope.
  Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with|Dec v sh _ b=>(v,sh)::body_decls b|DecCall v sh _ _ b=>(v,sh)::body_decls b|Seq a b|If _ a b=>body_decls a++body_decls b|While _ b=>body_decls b|Call(Some(_,Some(_,(_,h))))_ _=>body_decls h|_=>[]end.
Definition all_decls:list(varname*shape):=List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Lemma guest_table_in f d:FLOOKUP Yi f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold Yi at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma valid_local {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w/\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64))x v:LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn[MAP ZIP]in I;destruct I as[E|I];[injection E as<- <-;left;cbn in*;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Section Good.
Variable good:varname->shape->bool.
Fixpoint decls_good(p:prog 64):bool:=match p with|Dec v sh _ b=>good v sh&&decls_good b|DecCall v sh _ _ b=>good v sh&&decls_good b|Seq a b|If _ a b=>decls_good a&&decls_good b|While _ b=>decls_good b|Call(Some(_,Some(_,(_,h))))_ _=>decls_good h|_=>true end.
Definition YcMp(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=decls_good(fst(snd(snd d))) &&forallb(fun ps=>good(fst ps)(snd ps))(fst(snd d)).
Hypothesis guest_good:forallb YcMp(functions guestAst)=true.
Lemma YcMq f d:FLOOKUP Yi f=Some d ->YcMp(f,d)=true.
Proof.
intros L;pose proof guest_good as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
Definition gl_map(m:fmap varname(v 64)):=forall x v,FLOOKUP m x=Some v ->good x(shape_of v)=true.
Definition Yth {F}(s:state 64 F):=gl_map(locals s).
Lemma YcMr:gl_map FEMPTY.
Proof. intros x v L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma YcMs m x v:gl_map m ->good x(shape_of v)=true ->gl_map(m|+ (x,v)).
Proof.
intros W S y w L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as<-;exact S|exact(W y w L)].
Qed.
Lemma YcMt m x v w:gl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->gl_map(m|+ (x,v)).
Proof. intros W L S;apply(YcMs m x v W);rewrite S;exact(W x w L). Qed.
Lemma YcMu m x o:gl_map m ->(forall v,o=Some v ->good x(shape_of v)=true) ->gl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn[res_var].
- exact(YcMs m x v W(O v eq_refl)).
- intros y w L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w L)].
Qed.
Lemma YcMv {F}(s:state 64 F)f vs b ls rt:code s=Yi ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->gl_map ls/\decls_good b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
pose proof(YcMq f _ T)as Ok;unfold YcMp in Ok;cbn[fst snd]in Ok.
apply Bool.andb_true_iff in Ok as(Body&Params);split;[|exact Body].
intros x v Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(Params _ In_).
Qed.
Local Opaque evaluate Yi.
Lemma YcMw {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->decls_good p=true ->decls_good q=true.
Proof.
intros Step C Q;destruct Step;cbn[decls_good]in Q;repeat match type of Q with(_&&_)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;try assumption;try(destruct(negb _);assumption);try match goal with H:entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);exact(proj2(YcMv _ _ vs _ _ _ C L))end.
Qed.
Ltac gl_close W:=first[exact W|exact YcMr].
Lemma YcMx {F}(x:prog 64*state 64 F):code(snd x)=Yi ->decls_good(fst x)=true ->Yth(snd x) ->forall r t,evaluate x=(r,t) ->Yth t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->Yth u ->forall rr v,evaluate(q,u)=(rr,v) ->Yth v).
{ intros q u Step Wu;exact(IH(q,u)(YPw _ _ _ _ Step) (YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(YcMw _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact W.
-   cbn[decls_good]in Q;apply Bool.andb_true_iff in Q as(D&_).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
assert(Wd:Yth(set_var x val st)).
{ apply(YcMs(locals st)x val W);rewrite<-S;exact D. }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(YcMu(locals u)x _ Du);intros w L;exact(W x w L).
-   destruct(eval st e)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(YcMt _ _ _ _ W L Sh).
-   destruct(OPT_MMAP _ _);[|injection E as<- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(YcMt _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
-   destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as<- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YcMr|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as<- <-;exact W.
- injection E as<- <-;exact W.
-   destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YcMr|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(YcMv st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;first[exact D|exact YcMr]].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[exact D|exact YcMr|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&Lw&Sh);exact(YcMt _ _ _ _ W Lw Sh).
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;exact YcMr].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact YcMr].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w&Lw&Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(YcMt _ _ _ _ W Lw Shw)_ _ E).
-   cbn[decls_good]in Q;apply Bool.andb_true_iff in Q as(Dk&_).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YcMr|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(YcMv st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;first[exact D|exact YcMr]].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
assert(Wk:Yth(set_var x val(set_locals(locals st)u))).
{ apply(YcMs(locals st)x val W);rewrite S;exact Dk. }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(YcMu(locals z)x _ Dz);intros w Lw;exact(W x w Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;gl_close W.
-   destruct vk.
+destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact W].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lk;try solve[injection E as<- <-;exact W].
unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;first[exact W|exact YcMr|(apply(YcMs(locals st)x _ W);exact(W x _ Lk))].
+repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;gl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;gl_close W.
- injection E as<- <-;exact W.
Qed.
  Theorem YcMy {F} root(start:state 64 F)p s:code start=Yi ->decls_good root=true ->Yth start ->reached root start p s ->Yth s/\decls_good p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws&Qp);pose proof(YN _ _ C _ _ Path)as Cs;split;[|exact(YcMw _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn[decls_good]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(YcMs(locals s)x val Ws);rewrite<-H0;exact D.
- exact Ws.
- cbn[decls_good]in Qp;apply Bool.andb_true_iff in Qp as(Q1&_);exact(YcMx(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs&_&L&_);exact(proj1(YcMv s _ vs body ls rt Cs L)).
- destruct H as(vs&_&L&_);exact(proj1(YcMv s _ vs body ls rt Cs L)).
- exact Ws.
- exact(YcMx(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w&Lw&Sh);exact(YcMt _ _ _ _ Ws Lw Sh).
- cbn[decls_good]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(YcMs(locals s)key val Ws);rewrite H1;exact D.
Qed.
End Good.
End Qs9.
Module Qf2.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QbI.
Open Scope N_scope.
Import QN QJ Qaf QbI.
Open Scope N_scope.
Import Qs9.
Open Scope N_scope.
  Definition evm_tag:mlstring:=strlit "EvmErr".
Fixpoint evm_free(allow:funname->bool)(p:prog 64):bool:=match p with|Raise e _=>negb(bool_decide(e=evm_tag)) |Dec _ _ _ b|While _ b=>evm_free allow b|DecCall _ _ f _ b=>allow f&&evm_free allow b|Seq a b|If _ a b=>evm_free allow a&&evm_free allow b|Call c f _=>allow f&&match c with Some(_,Some(_,(_,b)))=>evm_free allow b|_=>true end|_=>true end.
Fixpoint YcMz(p:prog 64):bool:=match p with|Raise e _=>bool_decide(e=evm_tag) |Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>YcMz b|Seq a b|If _ a b=>YcMz a||YcMz b|Call(Some(_,Some(_,(_,b))))_ _=>YcMz b|_=>false end.
Definition YcN0:list funname:=map strlit["check_gas"; "charge_gas"; "charge_state_gas"; "stack_pop"; "stack_push"; "stack_push_word"; "stack_push_bool";
"charge_with_memory"; "require_not_static"; "op_add"; "op_mul"; "op_sub"; "op_div"; "op_sdiv"; "op_mod";
"op_smod"; "op_addmod"; "op_mulmod"; "op_exp"; "op_signextend"; "op_lt"; "op_gt"; "op_slt"; "op_sgt"; "op_eq";
"op_iszero"; "op_and"; "op_or"; "op_xor"; "op_not"; "op_byte"; "op_shl"; "op_shr"; "op_sar"; "op_clz";
"op_keccak"; "op_jump"; "op_jumpi"; "op_pc"; "op_gas"; "op_jumpdest"; "op_mstore"; "op_mstore8"; "op_mload";
"op_msize"; "op_mcopy"; "op_pop"; "op_push"; "op_dup"; "op_swap"; "decode_single"; "op_dupn"; "op_swapn";
"op_exchange"; "op_log"; "op_sload"; "op_sstore"; "op_tload"; "op_tstore"; "op_address"; "op_balance";
"op_origin"; "op_caller"; "op_callvalue"; "op_calldataload"; "op_calldatasize"; "copy_from_buffer";
"op_calldatacopy"; "op_codesize"; "op_codecopy"; "op_gasprice"; "op_extcodesize"; "op_extcodecopy";
"op_returndatasize"; "op_returndatacopy"; "op_extcodehash"; "op_selfbalance"; "op_basefee"; "op_blobhash";
"op_blobbasefee"; "op_blockhash"; "op_coinbase"; "op_timestamp"; "op_number"; "op_gaslimit"; "op_chainid";
"op_prevrandao"; "op_slotnum"; "op_return"; "op_revert"; "op_selfdestruct"; "set_delegation";
"prepare_dispatch"; "op_dispatch"; "frame_prologue"; "frame_start"; "finish_child"; "run_frames";
"start_child"; "depth0_prepare"; "process_message"; "create_finish"; "process_create_message";
"generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall";
"op_staticcall"; "process_message_call"; "pre_p256verify"; "pre_alt_bn128_add"; "pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check"; "pre_bls_g1_add"; "pre_bls_g1_msm"; "pre_bls_g2_add"; "pre_bls_g2_msm";
"pre_bls_pairing"; "pre_bls_map_fp_to_g1"; "pre_bls_map_fp2_to_g2"; "pre_kzg_point_evaluation"; "pre_identity";
"pre_sha256"; "pre_ecrecover"; "pre_ripemd160"; "pre_blake2f"; "pre_modexp"; "run_precompile";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition YeU(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YcN0).
Example evm_quiet_table:forallb(fun d=>negb(YeU(fst d)) ||evm_free YeU(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YsZ {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->YeU f=true ->evm_free YeU b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof evm_quiet_table as All;rewrite forallb_forall in All.
pose proof(All _(Qs9.guest_table_in f _ T))as Ok;cbn[fst snd]in Ok;rewrite A in Ok;exact Ok.
Qed.
Theorem YjH {F}(x:prog 64*state 64 F):code(snd x)=Yi ->evm_free YeU(fst x)=true ->forall r t,evaluate x=(r,t) ->forall v,r<>Some(Exception evm_tag v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->evm_free YeU q=true ->forall x v,evaluate(q,u)<>(Some(Exception evm_tag x),v)).
{ intros q u Step Kq x v Ev;exact(IH(q,u)(YPw _ _ _ _ Step)(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))Kq _ _ Ev x eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;cbn[evm_free]in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as ->_;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1&K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as ->_;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1&K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+destruct res;try discriminate E;try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E)];injection E;intros;subst;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B).
+exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E).
- apply Bool.andb_true_iff in K as(Kf&Kh).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(YsZ st f l b ls sh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
destruct o as[[dst h]|].
+destruct h as[[label[binding body]]|].
*destruct(bool_decide(tag=label))eqn:Tag.
-- apply bool_decide_spec in Tag;subst label.
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_&&_)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kh _ _ E).
-- injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
*injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
+injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
- apply Bool.andb_true_iff in K as(Kf&Kq).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(YsZ st f l b ls rsh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val|tag exn|]|];try discriminate E.
+destruct(_&&_)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as ->_.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Kq _ _ Tail).
+injection E as Et _;subst tag;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)Kb _ _ B).
- destruct(FLOOKUP(eshapes st)eid),(eval st e);try discriminate E;destruct(_&&_)%bool;[|discriminate E].
injection E as Eq _;subst eid;rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in K;discriminate K.
Qed.
End Qf2.
Module QdF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QiH QvI Qb0 QAP QbK QaV QJ Qaf Qaq QN Qag Qcu QaQ QdI Qf2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcN1 {F} root(start:state 64 F)site f args ev rec:code start=Yi ->YnL f=true -> (forall s body ls rt r t,reached root start site s ->QJ.entry_call s f args body ls rt ->Yre s ev rec ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->holds(Yjx(rec+n2w 16)%w(panSem.Word(n2w 0)))(memory t)) ->YcR root start(fun s=>root_credit s ev rec YYi)site f args.
Proof.
intros Code Allowed Frame s body ls rt r t At Credit Enter Run Flow.
apply YbNQ in Credit.
pose proof(YN _ _ Code _ _ At)as SiteCode.
pose proof(Frame s body ls rt r t At Enter Credit Run Flow)as Tag.
assert(Keep:forall key,List.forallb(entry_ok key YnL)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Closure.
exact(Yao _ _ Closure(body,set_locals ls(dec_clock s))SiteCode(YCw _ _ Closure _ _ _ _ _ _ SiteCode Enter Allowed)r t Run). }
apply YbNQ;destruct Credit as(Ev&Cur&_).
unfold Yre;rewrite(Keep _(proj1 active_writer_table)),(Keep _(proj2 active_writer_table)).
exact(conj Ev(conj Cur Tag)).
Qed.
Definition YcN2 {F}(en:state 64 F)ev rec:Prop:=forall site f args,YIC f=true ->YJ site f args ->forall s body ls rt r t,reached prologue en site s ->QJ.entry_call s f args body ls rt ->Yre s ev rec ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->holds(Yjx(rec+n2w 16)%w(panSem.Word(n2w 0)))(memory t).
Theorem YcN3 {F}(en:state 64 F)ev rec:code en=Yi ->YcN2 en ev rec ->YbNO en ev rec YYi.
Proof.
intros Code Tags site f args Mut Here.
apply(YcN1 prologue en site f args ev rec Code); [|exact(Tags site f args Mut Here)].
unfold YIC,YbNL in Mut;apply existsb_exists in Mut as(name&Seen&Same).
apply bool_decide_spec in Same;subst f.
destruct Seen as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
Lemma YcD {F}(s t:state 64 F)f args body ls rt r:code s=Yi ->YeU f=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists ret,r=Some(panSem.Return ret).
Proof.
intros Code Quiet Enter Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
- exists ret;reflexivity.
- subst tag;exfalso.
pose proof(YsZ s f args body ls rt Code Enter Quiet)as Checked.
exact(YjH(body,set_locals ls(dec_clock s))Code Checked _ _ Run payload eq_refl).
Qed.
End QdF.
Module QbF.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ QdI QgH Qaj Qab QbP.
Local Opaque evaluate.
Import QvI QaH Qck QaA Qbb Qaf QG.
Import SourceSemantics Parameters.
Import Qah Qak Qb0 QvI QbP QiH QRr Qch Q2R QaMd.
Theorem YcN4 {F}(s t:state 64 F)ev rec ret:mapped s ->empty_word s ->w2n rec+104<=w2n ev ->Yer ev -> (forall entry z r,reached(Yh guestFn_frame_start)s prologue entry ->Yj entry=Yj s ->Yb6d r ->evaluate(prologue,entry)=(r,z) ->Yre z ev rec) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yre t ev rec.
Proof.
intros M Em Gap Cells Pro Run;destruct(YcMK _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
apply(YbQK last t _ _ End), (YcMG before last _ _ ret);[|exact Tail].
destruct Path as[(value&Body&Eq)|(exn&handler&Body&Err&Eq&Hcode&Catch)].
- exact(YbQK z before _ _ Eq(Pro en z(Some(panSem.Return value))At Entry Logic.I Body)).
- pose proof(Pro en z(Some(Exception(strlit "EvmErr")exn))At Entry eq_refl Body)as Credit.
destruct(Yiv handler before exn Hcode Err Catch)as(err&ls&u&rv&_&Local&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand;assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(split;[exact C|change(memaddrs(Yj en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Men).
assert(Mst:mapped st)by(split;[exact Hcode|change(memaddrs(Yj st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en)by(change(empty_word(Yj en));rewrite Entry;exact Em).
assert(Ez:empty_word z)by exact(Yuv _ _ _ _(strlit "evm_empty")Een Body).
assert(Est:empty_word st)by(change(empty_word(Yj st));rewrite Hst;exact Ez).
apply(YbQK u before _ _(f_equal(@Yx F)Res)).
exact(YcMF st u ev rec err rv Mst Est(YbQK z st _ _(f_equal(@Yx F)Hst)Credit)Gap Cells Local Hand).
Qed.
Import QY Qap.
Local Lemma YcN5 {F}(x y:state 64 F):evaluate(Qck.start_call,x)=(None,y) ->clock x<>0.
Proof.
intros Run Zero;rewrite evaluate_eqn in Run;cbn[Qck.start_call evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
rewrite Zero in Run;discriminate Run.
Qed.
Import QgV.
Lemma Ya7 {F} root(start:state 64 F)p s r t outcome last:reached root start p s ->evaluate(root,start)=(r,t) ->evaluate(p,s)=(outcome,last) ->clock t<=clock last.
Proof.
intros Path Root Run.
assert(Bound:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(p,s)))).
{ clear Root Run;induction Path;[reflexivity|].
exact(N.le_trans _ _ _ IHPath(YF5 _ _ _ _ H)). }
rewrite Root,Run in Bound;exact Bound.
Qed.
Theorem YcN6 input ctxt s0 k x y(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ycj x ->evaluate(Qck.start_call,x)=(None,y) ->Yx s=Yx y -> (exists ev rec,Yre x ev rec/\w2n rec+104<=w2n ev/\Yer ev/\ YH ev/\scratchStart<=w2n rec) -> (forall en fin outcome ev rec,reached QG.entry_call(set_clock k s0)prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->Yb6d outcome ->clock y<=clock fin ->Yre fin ev rec) ->Yoy s.
Proof.
intros D At Call End Prep Tags;set(start:=set_clock k s0)in*.
assert(Code:code start=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped x).
{ split;[exact(YN _ _ Code _ _ At)|rewrite(YbH _ _ _ _ At);exact(YQ _ _ _ D)]. }
pose proof(Ye8 input ctxt s0 k QG.entry_call Ycj x(strlit "evm_empty")D At(or_introl eq_refl))as Em.
destruct Prep as(ev&rec&Root&Gap&Cells&Record&Floor).
pose proof(YcN5 x y Call)as Tick.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_& ->).
assert(Declaration:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 M)Declaration L)as ->.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];exact(conj eq_refl(conj L Tick)). }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)(set_locals ls(dec_clock x))).
{ refine(reached_child _ _ Qck.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
exists ev,rec;apply(YbQK z s ev rec End).
apply(YcN4(set_locals ls(dec_clock x))z ev rec ret M Em Gap Cells); [|exact Body].
intros entry fin r Inside Frame Outcome Run.
assert(Fx:Yj entry=Yj x)by exact Frame.
pose proof(reached_trans _ _ _ _ _ _ Act Inside)as Real.
assert(Time:clock z<=clock fin).
{ exact(Ya7 _ _ _ _ _ _ _ _ Inside Body Run). }
exact(Tags entry fin r ev rec Real Fx Root Record Floor Gap Run Outcome Time).
Qed.
End QbF.
Module QkR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QdP QaI QcT QaH Qaq QJ Qdk Qck QN QG Qaj.
Open Scope N_scope.
Theorem YcN7 {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Yb6P en ->exists x y,clock en<clock x/\clock en+1<=clock y/\reached QG.entry_call start Ycj x/\evaluate(start_call,x)=(None,y) /\ Yx en=Yx y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygm _ _ _ D P QG.entry_call start en Yb6P Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
assert(Tick:clock u<>0)by(destruct Enter as(vs&A&L&T);exact T).
unfold Yb6R in N;apply bool_decide_spec in N;subst f.
assert(I:Yb6S p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygm _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6Z in T;subst q.
assert(S:u=v).
{ unfold Yqq in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygm _ _ _ D2 P2 QG.entry_call start v Yqq Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
pose proof(YBG _ _ _ _ Before)as Earlier.
apply Yb6a in T;subst q;unfold Ycj in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
End QkR.
Module QnX.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbF Qb0 Qck QG QJ QN QT Qap QiH Qch QdP Qab QdI QvI QkR.
Open Scope N_scope.
Theorem YcN8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall x,lower<=clock x ->reached QG.entry_call start Ycj x ->exists ev rec,Yre x ev rec/\w2n rec+104<=w2n ev/\Yer ev/\ YH ev/\scratchStart<=w2n rec) -> (forall x en fin outcome ev rec,lower<=clock x ->reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->Yb6d outcome ->lower<=clock fin ->Yre fin ev rec) ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb6P s ->Yoy s.
Proof.
intros D start Prepared Prologue s Cutoff At.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YcN7 start s Code At)as(x&y&Before&After&Origin&Call&Same).
assert(Low:lower<=clock x)by lia.
exact(YcN6 input ctxt s0 k x y s D Origin Call Same(Prepared x Low Origin) (fun en fin outcome ev rec P E R Fm S G Run End Time=>Prologue x en fin outcome ev rec Low Origin P E R Fm S G Run End ltac:(lia))).
Qed.
End QnX.
Module Q0H.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdP Qap Qai QdI Qab QJ Qck QvI Qb0 QG QiH.
Open Scope N_scope.
Definition YcN9 {F}(start:state 64 F):Prop:=forall lower,YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb6P s ->Yoy s.
Definition YcNA {F}(start:state 64 F):Prop:=forall lower,YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall launch en fin outcome ev rec,lower<=clock launch ->reached QG.entry_call start Ycj launch ->reached QG.entry_call start prologue en ->Yj en=Yj launch ->Yre launch ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->Yb6d outcome ->lower<=clock fin ->Yre fin ev rec.
End Q0H.
Module QwU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QG QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QG QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import QDk QCy QAR.
Import QAr Qcy Qai Qow QbG QeG.
Definition YcNB {F}(start:state 64 F):=forall tag s, (tag=system_pair \/tag=Yb5t) ->reached QG.entry_call start(Ybfp tag)s ->YC QG.entry_call start(clock s+1) ->YB QG.entry_call start(clock s+1) ->YcDi tag s=true.
End QwU.
Module QBt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap Qak QCu Qaj.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qaj Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Import QF7 Qhi QaY QAJ.
Definition YcNC {F}(s:state 64 F)ev:=Ybw s ev 16<=Ybw s ev 232/\Ybw s ev 232<=1024.
Lemma YcND {F}(s t:state 64 F)args ev err:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YcNC s ev ->evaluate(discard "stack_push" args,s)=(Some(Exception(strlit "EvmErr")err),t) ->Ybw s ev 16=1024/\err=ValWord(n2w 3) /\Yx t=Yx s.
Proof.
intros M Frame Ev Bound E;unfold YcNC,Ybw in Bound|-*.
destruct(Yl s ev 16)as[sp]eqn:Sp;destruct(Yl s ev 232)as[cap]eqn:Cap.
rewrite evaluate_eqn in E;cbn[discard evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_stack_push,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-.
exact(YSB(set_locals ls(dec_clock s))z ev sp cap err M Frame Ev Sp Cap(proj1 Bound)(proj2 Bound)B).
Qed.
End QBt.
Module QaMe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap Qam.
Import lemmas.
Import QF7 QAJ QBt Qfh Qdd Qa1 Qam.
Definition YcNE {F}(s:state 64 F)ev:=YcNC s ev/\Ybw s ev 16<1024.
Theorem YcNF {F}(s t:state 64 F)ev ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YcNC s ev ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->Ybw t ev 16+1=Ybw s ev 16/\YcNE t ev.
Proof.
intros Ev(Size&Cap)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Rest&End).
change(eval s(Ybc(strlit "ev")16)=Some v)in Read;destruct(YgT _ _ _ Read)as(sp& ->).
destruct(YPm _ _ _ _ _ _ _ Rest)as(Test&_).
assert(Pos:sp<>n2w 0).
{ intro Z;rewrite Z in Test;cbn[eval set_var set_locals locals]in Test;rewrite FLOOKUP_UPDATE in Test;discriminate Test. }
pose proof(YlY _ _ _ _(YdQ s _ ev 16 Ev)Read)as Cell.
destruct(YGT s t ev sp ret Ev Read Run)as(_&New&Other).
assert(Unchanged:Ybw t ev 232=Ybw s ev 232).
{ unfold Ybw,Yl;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qa7.YdI ev 232 16 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate Eq]. }
assert(S:Ybw s ev 16=w2n sp)by(unfold Ybw,Yl;rewrite Cell;reflexivity).
assert(Positive:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0)as[Z|NZ];[exfalso;apply Pos;rewrite<-(n2w_w2n sp),Z;reflexivity|lia]).
assert(H:Ybw t ev 16=w2n sp-1).
{ unfold Ybw;rewrite New;change(w2n(sp-n2w 1)%w=w2n sp-1);rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);reflexivity. }
unfold YcNE,YcNC;lia.
Qed.
End QaMe.
Module QQR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap Qak QCu.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qc9 Qea Qbr Qap.
Import lemmas.
Import Qjf QF7 QAJ QBt QaMe Qg0 Qon Qbe Qfh.
Definition Ytk(f:mlstring):option N:=if bool_decide(f=strlit "stack_pop")then Some 1 else if bool_decide(f=strlit "to_address_masked")then Some 0 else None.
Lemma YcNG {F}(s t:state 64 F)key f args ev cost:Ytk f=Some cost ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YcNC s ev ->Yzo s t key f args ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\YcNC t ev/\Ybw t ev 16+cost=Ybw s ev 16/\Ybw t ev 232=Ybw s ev 232.
Proof.
intros Check M Fm Ev Bounds(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Ytk in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as<-.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcNF en z ev rv Ev Bounds Run)as(H&Valid&_).
destruct(Yl en ev 16)as[sp]eqn:S.
assert(R:eval en(Yhb 16)=Some(ValWord sp))by(apply(Yfl en ev 16 sp Ev);[apply(Ycr en ev 16 M Fm);lia|exact S]).
destruct(YGT en z ev sp rv Ev R Run)as(G&_&Other).
assert(Cap:Ybw z ev 232=Ybw en ev 232).
{ unfold Ybw,Yl;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qa7.YdI ev 232 16 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate Eq]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|exact(conj Valid(conj H Cap))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as<-|discriminate Check].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem).
assert(Same:forall off,off=16 \/off=232 ->Ybw z ev off=Ybw s ev off).
{ intros off D;unfold Ybw,Yl;rewrite Mem;[reflexivity|left;destruct D as[->| ->];rewrite YxH by lia;lia]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
change(YcNC z ev/\Ybw z ev 16+0=Ybw s ev 16/\Ybw z ev 232=Ybw s ev 232).
unfold YcNC in*;rewrite !Same by auto;lia.
Qed.
End QQR.
Module QK4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qft Qa2 Qap.
Import lemmas.
Import QF7 QAJ QBt Qax Qer Qft QQR Qon.
Fixpoint scan_message_operands(fuel:nat)(p:prog 64):prog 64*N:=match fuel,p with|S k,DecCall _ _ f _ rest=>match Ytk f with|Some cost=>let '(tail,n):=scan_message_operands k rest in(tail,cost+n) |None=>(p,0)end|_,_=>(p,0)end.
Theorem YcNH {F} fuel p root(start s t:state 64 F)ev ret tail n:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YcNC s ev ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory t=memory last/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YcNC u ev/\Ybw u ev 16+n=Ybw s ev 16/\Ybw u ev 232=Ybw s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Site E.
Ltac unchanged_scan S st last:=injection S as<- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;lia]]]]].
- unchanged_scan Scan s t.
- destruct p;try solve[unchanged_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|unchanged_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(YcNG s mid _ f _ ev cost Price M Fm Ev Stack Bind)as(Em&Valid&H&Cap).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fm Em Valid At Body)as(u&finish&Path&R&Mem&Eu&Vu&Count&Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;lia]]]]].
Qed.
Definition YcNI op:=scan_message_operands 8(Yh(Yax op)).
End QK4.
Module QLp.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QdX Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Definition YcNJ(ev rec:word64)(a:word64):Prop:=a=(rec+n2w 48)%w \/a=(rec+n2w 56)%w \/a=(ev+n2w 208)%w \/a=(ev+n2w 224)%w.
Lemma YcNK ev rec a:w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->YcNJ ev rec a ->Yfq ev rec a.
Proof.
intros Sep Room Cells;split.
- intros j J Eq;assert(B:j<=192/\ j<>208/\ j<>224)by(destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct Cells as[->|[->|[->| ->]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- intro Eq;destruct Cells as[->|[->|[->| ->]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QLp.
