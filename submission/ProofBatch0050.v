From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0047 ProofBatch0002 ProofBatch0012 ProofBatch0049 ProofBatch0034 ProofBatch0006 ProofBatch0001 ProofBatch0043 ProofBatch0035 ProofBatch0044 ProofBatch0028 ProofBatch0033 ProofBatch0032 ProofBatch0025 ProofBatch0045 ProofBatch0030 ProofBatch0031 ProofBatch0039 ProofBatch0040 ProofBatch0011 ProofBatch0037 ProofBatch0023 ProofBatch0026 ProofBatch0007 ProofBatch0004 ProofBatch0018 ProofBatch0014 ProofBatch0009 ProofBatch0010 ProofBatch0008 ProofBatch0024 ProofBatch0042 ProofBatch0036 ProofBatch0017 ProofBatch0020 ProofBatch0046 ProofBatch0048 ProofBatch0038 ProofBatch0041.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Stdlib Require Logic.FunctionalExtensionality.
From Galette.cakeml.semantics.ffi Require ffi.
Module QaSq.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import QyZ QaP Qa8z Qa8x QFQ.
Theorem YceM {F}(s:state 64 F)node hp:mapped s ->w2n YG<=w2n node ->aligned 3 node ->w2n node+56<=w2n hp ->w2n hp<=w2n Yy ->memory s node=Word(n2w 2) ->memory s(node+n2w 48)%w=Word(n2w 0) ->YbK6 s node hp Yc2 Yc1.
Proof.
intros M Low Al Room Cap Tag Ptr;change(w2n YG)with 2701132496 in Low;change(w2n Yy)with 2952790016 in Cap.
assert(A:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(D:memaddrs s(node+n2w 48)%w).
{ rewrite(proj2 M);apply Y5l;[rewrite A by lia;change sourceBase with 2701131776;lia|rewrite A by lia;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia]. }
set(z:=n2w 0:word64);destruct(memory s z)as[tag]eqn:Z;destruct(memory s(z+n2w 16)%w)as[len]eqn:L.
exists z,tag,len;split;[exact Tag|split;[exact Room|split;[exact Ptr|split;[exact D|split;[exact Z|split;[exact L|]]]]]].
assert(X:forall a,YbK0 node z a ->(w2n a=w2n node+48 \/w2n a=0 \/w2n a=16)).
{ intros a[<-|[<-|[<-|[]]]];[left;apply A;lia|right;left;reflexivity|right;right;reflexivity]. }
split;[intros a In;destruct(X a In)as[H|[H|H]];lia|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;discriminate|split;[vm_compute;discriminate|]]]].
assert(Outside:forall a,cells(YbK1(memory s)node z)a -> (w2n a=0 \/w2n a=16 \/w2n a=w2n node+48 \/2952790016<=w2n a)).
{ intros a[In|Big];[destruct(X a In);tauto|change(2952790016<=w2n a)in Big;tauto]. }
split;[intros a In Over;pose proof(Outside a In);change(w2n a<2701132160+200/\2701132160<w2n a+8)in Over;lia|].
split;[intros a In Over;pose proof(Outside a In);change(w2n a<2701132360+136/\2701132360<w2n a+8)in Over;lia|].
split;[intros(Ne&_);exfalso;apply Ne;reflexivity|].
split;intros In;apply Outside in In;rewrite A in In by lia;lia.
Qed.
End QaSq.
Module QaSr.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters.
Import QaSo QaSp QaSq Qf8 QyZ QaP Qcm Qqd QPO Qrm.
Definition YceN {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with|hashed_block=>False|extension_block=>theWord(memory s(n+n2w 48)%w)<>n|branch_block=>forall i,i<16 ->YkV(memory s)n i<>n|leaf_block=>True end.
Definition indexed_node_data {F}(s:state 64 F)h live kinds:=holds(YR2 h kinds live)(memory s) /\holds(indexed_cache_nodes live)(memory s) /\YceN s live kinds.
Theorem indexed_node_begin {F}(s:state 64 F)h hp live kinds node:mapped s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->Yb5 s Yc2 Yc1 YG ->Y4S s node hp.
Proof.
intros M Pool(V&Cache&Edges)In Low Cap Layout;destruct Pool as(o&d&sec&Heap&_&_&Room&_&_&High&_&Blocks&Graph&_).
pose proof(Edges node In)as E;destruct(kinds node)eqn:K.
- contradiction.
- left;exact(YcdV s h hp live kinds node M Blocks ltac:(lia)Graph V In K).
- right;exists Yc2,Yc1;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcX]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(YceM s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(indexed_extension_input s h hp kinds live node c M Low Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc2,Yc1;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcX]in Size;lia.
+exact(indexed_branch_input s h hp kinds live node M Low Cap High Blocks Graph V Cache In K E Layout).
Qed.
End QaSr.
Module QaSs.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo Qf8 QyZ QaP QwY.
Lemma YceO kinds live a:Y2A kinds live a ->exists n off,live n/\a=(n+n2w off)%w/\off+8<=YcX(kinds n) /\ (kinds n=leaf_block ->off<48) /\(kinds n=branch_block ->off<160).
Proof.
intros(n&In& [->|Edge]).
- exists n,0;rewrite(proj1 WORD_ADD_0);split;[exact In|destruct(kinds n);cbn[YcX];repeat split;try congruence;lia].
- destruct(kinds n)eqn:K in Edge;try contradiction.
+exists n,48;rewrite K;repeat split;try assumption;try discriminate;cbn[YcX];lia.
+destruct Edge as(i&I& ->);exists n,(32+i*8);rewrite K;unfold slot_address;repeat split;try assumption;try discriminate;cbn[YcX];lia.
Qed.
Lemma YceP kinds live a:YcdU kinds live a ->exists n off,live n/\a=(n+n2w off)%w/\off+8<=YcX(kinds n) /\ ((kinds n=leaf_block/\48<=off) \/(kinds n=branch_block/\160<=off)).
Proof.
intros(n&k&In&V&Pos);destruct(kinds n)eqn:K in V;try discriminate V;injection V as<-;destruct Pos as[->| ->].
all:eexists n;eexists;split;[exact In|split;[reflexivity|rewrite K;cbn[YcX];intuition lia]].
Qed.
Theorem YceQ(hp:word64)live kinds h:Yjl(w2n hp)live kinds ->Yiy(cells(Yk8 kinds live))(cells(YR2 h kinds live)).
Proof.
intros(Fit&Sep)a X V;destruct(YceO _ _ _ X)as(n&i&Nn&A&Bi&L&B).
destruct(YceP _ _ _ V)as(m&j&Mm&A' &Bj&K).
pose proof(Fit _ Nn)as Fn;pose proof(Fit _ Mm)as Fm;pose proof(w2n_lt hp)as Hp.
assert(S:w2n a=w2n n+i)by(rewrite A,Yo;lia).
assert(T:w2n a=w2n m+j)by(rewrite A',Yo;lia).
destruct(decide(n=m))as[->|D];[destruct K as[(Kl&J)|(Kb&J)];[specialize(L Kl)|specialize(B Kb)];lia|destruct(Sep n m Nn Mm D);lia].
Qed.
End QaSs.
Module QaSt.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import alignment.
Import QPO QaSr QyZ QaSs Qf8 QaSo QaP QaL1 Q6N Q4t Qqd QAd Qae Qk2.
Theorem frame_indexed_pool {F}(s t:state 64 F)h hp next live kinds:Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n next ->Yn t next -> (forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydo t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros(out&dst&sec&Hp&Hash&Idx&Room&WS&DS&Above&Sec&Blocks&Graph&Paths&High) (Values&Cache&Edges)Al Grow Next Gl Dom Be Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
assert(H:forall n,live n ->Yua(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;apply Field;[exact I|destruct K as[->| ->];cbn[YcX];lia]. }
split.
- exists out,dst,sec;split;[exact Next|rewrite !Gl by auto].
split;[exact Hash|split;[exact Idx|split;[lia|split;[exact WS|split;[exact DS|split;[exact Above|]]]]]].
split;[rewrite Old;[exact Sec|rewrite Yo by lia;lia]|split].
+split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)].
+split;[exact(holds_local(Yk8 kinds live) (memory s) (memory t)G Graph)|split].
*intros n I K;destruct(Paths n I K)as(key&len&P&L&V&Away);exists key,len.
rewrite !H by(assumption||auto);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct V as[Z|(Fit&Bytes)];[left;exact Z|right;split;[lia|]].
assert(Nib:forall a,YLG key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(YcF6 key len(w2n hp)a Fit Limit Cell);apply Old.
assert(A:aligned 3 a)by(destruct Cell as(i&_& ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,A;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in A;lia. }
pose proof(holds_local(YcF4(memaddrs s)(be s)key(w2n len))_ _ Nib Bytes)as Fm.
intros i I0;destruct(Fm i I0)as(w&W&Small);exists w;split;[unfold YhU;rewrite Dom,Be;exact W|exact Small].
*intros n I K key len P L;rewrite H in P,L by(assumption||auto);exact(High n I K key len P L).
- split.
+apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact Values];intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
+split.
*apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkH(kinds n));lia].
*intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
-- rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
-- intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QaSt.
Module QaSu.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo.
Import Qag Qfz QJ.
Definition YceR(f:funname):bool:=List.existsb(fun k=>bool_decide(f=k)) (strlit "alloc"::strlit "scratch_alloc"::strlit "scratch_mark"::strlit "scratch_release"::strlit "trap_with"::Yb6V).
Lemma YceS key:key=strlit "mpt_hash_scratch" \/key=strlit "mpt_key_scratch" ->List.forallb(entry_ok key YceR)(functions guestAst)=true/\ keeps_key key YceR(Yh guestFn__node_rlp_fill)=true.
Proof. intros[->| ->];vm_compute;auto. Qed.
Theorem YceT {F}(s t:state 64 F)p key:code s=Yi ->reached(Yh guestFn__node_rlp_fill)s p t ->key=strlit "mpt_hash_scratch" \/key=strlit "mpt_key_scratch" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C At K;destruct(YceS key K)as(Closed&Root).
exact(proj2(Yaj key YceR Closed _ _ _ _ C Root At)).
Qed.
End QaSu.
Module QaSv.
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
Import QN QT QU Qbb Qaa QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import Parameters.
Import Qaz Qk7 QtK Qs1 Qa87 Qqw Qae QoH Qa6.
Lemma YceU {F}(s t:state 64 F)kf kn fr node hp:code s=Yi ->Ya s kf fr ->Ya s kn node ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(Call(Some(None,None))(strlit "_node_rlp_begin")[Var Local kf;Var Local kn],s)=(None,t) ->memory t(fr+n2w 16)%w=memory s(fr+n2w 16)%w.
Proof.
intros C Fr Node Hp Fit Low Room Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&u&Args&L&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Fr,Node in Args;injection Args as<-.
rewrite C in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbFZ L)as(-> & -> & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fe:Ya en(strlit "fr")fr)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(YbFc en u hp fr ret C Hp Fit Fe Exec);try(unfold YbFT;right;rewrite Yo by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
Theorem YceV {F}(s t:state 64 F)fr node hp:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(YbGf,s)=(None,t) ->memory t(fr+n2w 16)%w=Word(n2w 0).
Proof.
intros C Fr Node Hp Cap Low Room Run;destruct(Ya1 _ _ _ _ Run)as(x&S0&R);destruct(Ya1 _ _ _ _ R)as(y&S8&E);destruct(Ya1 _ _ _ _ E)as(u&S16&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0))(n2w 0)Fr eq_refl S0)as(Lx&Gx&_).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx S8)as(Ly&Gy&_).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0))(n2w 0)Fy eq_refl S16)as(Lu&Gu&W).
rewrite(YceU u t(strlit "fr")(strlit "node")fr node hp);try assumption.
- rewrite W;destruct(decide _);congruence.
- rewrite(evaluate_code_invariant _ _ _ _ S16),(evaluate_code_invariant _ _ _ _ S8),(evaluate_code_invariant _ _ _ _ S0);exact C.
- unfold Ya;rewrite Lu,Ly,Lx;exact Fr.
- unfold Ya;rewrite Lu,Ly,Lx;exact Node.
- unfold Yn;rewrite Gu,Gy,Gx;exact Hp.
Qed.
Theorem YceW {F}(s t:state 64 F)q parent node hp:code s=Yi ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n q ->w2n q+48<=dimword 64 ->evaluate(Yb6Y,s)=(None,t) ->memory t(q+n2w 16)%w=Word(n2w 0).
Proof.
intros C Cf Top Node Hp Cap Low Room Run;destruct(YbFX s t q parent node Cf Top Node Run)as(u&Tail&Lu&Gu&Cu&W).
destruct(Ya1 _ _ _ _ Tail)as(v&Call&Assign);destruct(YcZ _ _ _ _ Assign)as(w&_& ->).
change(memory v(q+n2w 16)%w=Word(n2w 0));rewrite(YceU u v(strlit "cf")(strlit "child")q node hp);try assumption.
- rewrite W;cbn[YbFW written_value];destruct(decide((q+n2w 16)%w=(q+n2w 16)%w));congruence.
- exact(eq_trans Cu C).
- unfold Ya;rewrite Lu;exact Cf.
- unfold Ya;rewrite Lu;exact Node.
- unfold Yn;rewrite Gu;exact Hp.
Qed.
End QaSv.
Module QaSw.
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
Import Qan Qad QaIo.
Import QaSb QaDL QPO QyZ QaP Qrm Qa8L Qcm Qaz.
Theorem YceX {F}(s t:state 64 F)h hp live kinds node q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->live node ->w2n hp<=w2n Yy ->Yb5 s Yc2 Yc1 YG ->YJI s q node ->evaluate(YzY,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Pool InN Fit Scratch Data E a Region.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:Ybhj en node(Yi6 a(memory s a))).
{ apply(Yce6 en h hp h live kinds node a(memory s a)Pool InN(N.le_refl _)Fit Scratch).
right;exact Region. }
exact(Ybhk en mid node q(Yi6 a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaSw.
Module QaSx.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo.
Import Parameters.
Import QaSo QyZ QaP Qrm QaDR QaSb QeT Qcm Qa8L Qae QV0.
Theorem YceY {F}(s t:state 64 F)hp live kinds fr node a:mapped s ->Yn s hp ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->live node ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwJ live kinds a ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->evaluate(YzY,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Blocks Graph In Low Room Outside(St&Pad&_&_&RS&RP)Top Nd Info Run.
assert(Apart:forall n j,live n ->j<32 ->a<>(n+n2w j)%w).
{ intros n j Nn J Eq;apply Outside;exists n;split;[exact Nn|rewrite Eq,Yo;pose proof(YkH(kinds n));pose proof(proj1 Blocks n Nn);pose proof(w2n_lt hp);lia]. }
apply(Ybi2 s t fr node hp a M Top Nd Info H Room);[|exact Run].
intros[E|[E|[(_&st&pad&S&P&Over)|(c&Slot&Need&E)]]].
- exact(Apart node 8 In ltac:(lia)E).
- exact(Apart node 16 In ltac:(lia)E).
- rewrite St in S;rewrite Pad in P;injection S as<-;injection P as<-;unfold Yn5 in Over;lia.
- exact(Apart c 24(Yce5 s live kinds node c Graph In(proj1 Need)Slot)ltac:(lia)E).
Qed.
End QaSx.
Module QaSy.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import Parameters.
Import alignment.
Import QaSw QaSx QaDN QaDM QPO Qrm Qa8L Qcm QyZ QV0 QaP.
Definition YceZ {F}(s:state 64 F)fr hp live kinds:=Ybhl s fr hp 0/\((n2w 0<+Ybht(memory s)fr)%w=true ->let a:=byte_align(Ybhs(memory s)fr)in w2n YG<=w2n a/\~YwJ live kinds a).
Lemma Ycea {F}(s t:state 64 F)fr hp next live kinds:YceZ s fr hp live kinds ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->holds(Ybhu(memory s)fr)(memory t) ->YceZ t fr next live kinds.
Proof.
intros(Saved&Safe)Grow Dom Be Snapshot;split;[exact(Ybhv s t fr hp next 0 Saved Grow Dom Be Snapshot)|].
assert(F24:memory t(fr+n2w 24)%w=memory s(fr+n2w 24)%w)by(apply Snapshot;left;cbn;auto).
assert(F32:memory t(fr+n2w 32)%w=memory s(fr+n2w 32)%w)by(apply Snapshot;left;cbn;auto).
unfold Ybht,Ybhs;rewrite F24,F32;exact Safe.
Qed.
Theorem Yceb {F}(s t:state 64 F)h hp next live kinds node q fr:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->live node ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->Yb5 s Yc2 Yc1 YG ->YJI s q node ->YceZ s fr hp live kinds ->evaluate(YzY,s)=(None,t) ->YceZ t fr next live kinds.
Proof.
intros M Top Nd Pool In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved&Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycea s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]].
- apply(YceX s t h hp live kinds node q M Top Nd Pool In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
- pose proof Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Safe Pos)as(Above&Disj);apply(YceY s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf&len&f&Buf&Len&_&_&Size&_).
unfold Ybht in Pos;unfold Ybhs;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
End QaSy.
Module QaSz.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters.
Import QaSy QaDN Qa8H Qa8F Qsv Qas QyZ QaP Qae.
Theorem Ycec {F}(s t:state 64 F)fr node hp fp sp live kinds ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbEr=Some(ValWord(n2w 2)) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Yjl(w2n hp)live kinds ->w2n YG<=w2n hp ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->exists next,Yn t next/\w2n hp+8<=w2n next<=w2n Yy/\YceZ t fr next live kinds.
Proof.
intros M P Ord Fr Node Tag Low High Blocks Floor Run.
destruct(YbHr s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_intror eq_refl)Run)as(next&Next&Adv&Cap).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(Aligned:w2n(byte_align hp)=w2n hp).
{ destruct Ord as(_&_&_&_&_&Al&_);apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;unfold byte_align;rewrite w2n_align;change(w2n hp/8*8=w2n hp);lia. }
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Apart:forall i,List.In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w).
{ intros i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;change(w2n Yy)with scratchStart in Cap;lia. }
destruct(YbHn s t fr node hp(n2w 2)0 ret M(proj1 P)Base Fr Node Tag(or_introl(conj eq_refl eq_refl))Apart Run)as(len&f&Buf&Len&Pay&Size&First&_).
exists next;split;[exact Next|split;[lia|split]].
- exists hp,len,f;split;[exact Buf|split;[exact Len|split;[exact Pay|split;[exact First|split;[intros;lia|exact Size]]]]].
- unfold Ybht,Ybhs;rewrite Buf,Len;cbn[theWord];intros _;split;[lia|].
intros(n&I&Range);pose proof(proj1 Blocks n I);lia.
Qed.
End QaSz.
Module QaT0.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo.
Import QaSy QaSr Qrm QaDM Qa8M QPO QyZ Qas Qcm QD9.
Definition YKH {F}(s:state 64 F)fr node hp live kinds:=match kinds node with|hashed_block=>False|leaf_block=>YbHz s fr node|extension_block=>YceZ s fr hp live kinds|branch_block=>memory s(fr+n2w 40)%w=Word(n2w 0)end.
Theorem resume_indexed_frame {F}(s:state 64 F)h hp fp sp fr node live kinds:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->YKH s fr node hp live kinds ->YJI s fr node.
Proof.
intros M Ap Ord Pool Typed In Layout Saved;pose proof Pool as(out&dst&sec&_&_&_&_&Work&_&_&_&_&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YKH in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply Ybhp;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End QaT0.
Module QaT1.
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
Import Qan Qad QaIo.
Import Parameters.
Import QaSz QaT0 Qrm Qa1 Qa8N Qsv QyZ Qae Qas QaDQ Qa8K.
Theorem Yced {F}(s t:state 64 F)fr node hp fp sp live kinds ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->memory s node=Word(YmH(kinds node)) ->Y4S s node hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Yjl(w2n hp)live kinds ->w2n YG<=w2n hp ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\YKH t fr node next live kinds.
Proof.
intros M Ap Ord Fr Node Kind Input Low High Blocks Floor Run.
assert(Tag:eval s YbEr=Some(ValWord(YmH(kinds node)))).
{ destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&_).
assert(V:v=ValWord(YmH(kinds node)))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Kind|exact Read]).
exact(eq_trans Read(f_equal Some V)). }
destruct(Ybi1(Yh guestFn__node_rlp_begin)s t hp(Some(panSem.Return ret))ltac:(vm_compute;reflexivity)M(proj1 Ap)(proj1(proj2 Ord))Run Logic.I)as(next&Next&Grow).
exists next;split;[exact Next|split;[exact Grow|]];unfold YKH;destruct(kinds node)eqn:K;cbn[YmH]in Kind,Tag.
- destruct Input as[(v&len&f&Leaf&_)|(st&pad&_&_& [(c&tag&len&Ext&_)|(_&Br)])];try solve[rewrite Leaf in Kind;discriminate|rewrite Ext in Kind;discriminate];pose proof(proj1 Br)as GB;rewrite GB in Kind;discriminate.
- destruct Input as[(value&vlen&vf&Leaf&Before&Ptr&Len&Pd&Ld&First&Sep&Bound)|(st&pad&_&_& [(c&tag&len&Ext&_)|(_&Br)]) ];try solve[rewrite Ext in Kind;discriminate].
+exact(YbI2 s t fr node hp fp sp value vlen vf ret M Ap Ord Fr Node Tag Leaf Before Low High Ptr Len Pd Ld First Sep Bound Run).
+pose proof(proj1 Br)as GB;rewrite GB in Kind;discriminate.
- destruct(Ycec s t fr node hp fp sp live kinds ret M Ap Ord Fr Node Tag Low High Blocks Floor Run)as(next' &H&_&Saved).
unfold Yn in H;rewrite Next in H;injection H as<-;exact Saved.
- exact(proj1(YbEs s t fr ret Fr Tag Run)).
Qed.
End QaT1.
Module QaT2.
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
Import Qan Qad QaIo.
Import Parameters.
Import QaT1 QaT0 QuF Qaz Qk7 Qa87 Qrm QyZ Qas Qae.
Theorem Ycee {F}(s t:state 64 F)kf kn fr node hp fp sp live kinds:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s kf fr ->Ya s kn node ->memory s node=Word(YmH(kinds node)) ->Y4S s node hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Yjl(w2n hp)live kinds ->w2n YG<=w2n hp ->evaluate(Call(Some(None,None))(strlit "_node_rlp_begin")[Var Local kf;Var Local kn],s)=(None,t) ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\YKH t fr node next live kinds.
Proof.
intros M Ap Ord Fr Node Kind Input Low High Blocks Floor Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&u&Args&L&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Fr,Node in Args;injection Args as<-.
rewrite(proj1 M)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbFZ L)as(-> & -> & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fe:Ya en(strlit "fr")fr)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:Ya en(strlit "node")node)by reflexivity.
assert(Ie:Y4S en node hp)by(apply(YbKQ s en node hp Input);intros;reflexivity).
destruct(Yced en u fr node hp fp sp live kinds ret M Ap Ord Fe Ne Kind Ie Low High Blocks Floor Exec)as(next&Next&Grow&Data).
exists next;split;[exact Next|split;[exact Grow|]];unfold YKH in*;destruct(kinds node);exact Data.
Qed.
End QaT2.
Module QaT3.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QoH Qk7 Qrm QuF.
Import QaT2 QaT0 QaSo QyZ Qae Qqw Qan.
Theorem Ycef {F} (s t:state 64 F)q parent node hp fp live kinds:mapped s ->YaH s hp fp q ->YbA hp fp q ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->w2n q+48<=scratchEnd ->Y4S s node hp ->Yjl(w2n hp)live kinds ->live node ->memory s node=Word(YmH(kinds node)) ->w2n YG<=w2n hp ->evaluate(Yb6Y,s)=(None,t) ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\YKH t q node next live kinds.
Proof.
intros M P O Cf Top Child Room Input Blocks In Tag Floor Run;destruct(YbFX s t q parent node Cf Top Child Run)as(u&Tail&L&G&C&Mem).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_);pose proof(evaluate_invariants _ _ _ _ Tail)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs s)by congruence.
assert(Mu:mapped u)by(split;[rewrite C;apply M|rewrite Dom;apply M]).
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
pose proof O as Bounds;destruct Bounds as(_&Fit&Low&Order&_).
assert(InputU:Y4S u node hp).
{ apply(YbKQ s u node hp Input Dom ltac:(congruence));[intros;rewrite G;reflexivity|].
intros a Below;rewrite Mem;apply Qk7.YbFY;[exact End|left;lia]. }
destruct(Ya1 _ _ _ _ Tail)as(v&Call&Assign).
assert(Kind:memory u node=Word(YmH(kinds node))).
{ rewrite Mem,Qk7.YbFY;[exact Tag|exact End|left;pose proof(proj1 Blocks node In);pose proof(YkH(kinds node));lia]. }
destruct(Ycee u v(strlit "cf")(strlit "child")q node hp fp q live kinds Mu ltac:(unfold YaH;rewrite G;exact P)O ltac:(unfold Ya;rewrite L;exact Cf)ltac:(unfold Ya;rewrite L;exact Child)Kind InputU ltac:(lia)Room Blocks Floor Call)as(next&Hp&Grow&Data).
destruct(YcZ _ _ _ _ Assign)as(value&_& ->);exists next;split;[exact Hp|split;[exact Grow|]].
unfold YKH in*;destruct(kinds node);exact Data.
Qed.
Theorem Yceg {F} (s t:state 64 F)fr node hp fp live kinds:mapped s ->YaH s hp fp fr ->YbA hp fp fr ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->w2n fr+48<=scratchEnd ->Y4S s node hp ->Yjl(w2n hp)live kinds ->live node ->memory s node=Word(YmH(kinds node)) ->w2n YG<=w2n hp ->evaluate(YbGf,s)=(None,t) ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\YKH t fr node next live kinds.
Proof.
intros M P O Fr Node Room Leaf Blocks In Tag Floor Run.
destruct P as(Hp&Fp&Sp);pose proof O as Ord;destruct Ord as(_&Fit&Low&Order&_).
destruct(Ya1 _ _ _ _ Run)as(x&A&R1).
destruct(Ya1 _ _ _ _ R1)as(y&B&R2).
destruct(Ya1 _ _ _ _ R2)as(u&D&Call).
destruct(Qk7.header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(Qk7.header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(Qk7.header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu0).
assert(Mu:mapped u)by(exact(YI _ _ _ _ D(YI _ _ _ _ B(YI _ _ _ _ A M)))).
assert(G:globals u=globals s)by congruence.
assert(L:locals u=locals s)by congruence.
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Away:forall a,w2n a+8<=w2n hp ->forall i,i<=16 ->a<>(fr+n2w i)%w).
{ intros a H i I E;apply(f_equal w2n)in E;rewrite Yo in E by lia;lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a H;rewrite Mu0,My,Mx;destruct(decide _)as[E|_];[exfalso;exact(Away a H 16 ltac:(lia)E)|];destruct(decide _)as[E|_];[exfalso;exact(Away a H 8 ltac:(lia)E)|];destruct(decide _)as[E|_];[exfalso;exact(Away a H 0 ltac:(lia)E)|reflexivity]. }
assert(Dom:memaddrs u=memaddrs s)by(rewrite(proj2 Mu),(proj2 M);reflexivity).
pose proof(evaluate_invariants _ _ _ _ A)as(_&_&Ba&_);pose proof(evaluate_invariants _ _ _ _ B)as(_&_&Bb&_);pose proof(evaluate_invariants _ _ _ _ D)as(_&_&Bd&_).
assert(Input:Y4S u node hp)by(exact(YbKQ s u node hp Leaf Dom ltac:(congruence)ltac:(intros;rewrite G;reflexivity)Same)).
assert(Kind:memory u node=Word(YmH(kinds node)))by(rewrite Same;[exact Tag|pose proof(proj1 Blocks node In);pose proof(YkH(kinds node));lia]).
apply(Ycee u t(strlit "fr")(strlit "node")fr node hp fp fr live kinds Mu);try assumption;try solve[unfold YaH;rewrite G;auto|unfold Ya;rewrite L;assumption|lia].
Qed.
End QaT3.
Module QaT4.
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
Import Qi2 Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qam Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnC.
Import Qqw.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qas Qoz QaS QQ QJ QaSU QBh QqX QzX QdM QaD QfB.
Definition fill_encoding_loop:=match YDL with Seq p _=>p|_=>panLang.Skip end.
Import Qrm QaSv QaT3 QaT0 QyZ Qan Qae.
Theorem Yceh {F}(s t:state 64 F)fr node hp fp live kinds ret:mapped s ->YaH s hp fp fr ->YbA hp fp fr ->Y4S s node hp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Yjl(w2n hp)live kinds ->live node ->memory s node=Word(YmH(kinds node)) ->w2n YG<=w2n hp ->evaluate(YbGo,s)=(Some(panSem.Return ret),t) ->exists entry post next,reached YbGo s fill_encoding_loop entry/\evaluate(fill_encoding_loop,entry)=(None,post) /\Yk4 entry fr[fr] /\ Yn entry next/\YKH entry fr node next live kinds/\memory entry(fr+n2w 16)%w=Word(n2w 0) /\memory entry(fr+n2w 8)%w=Word node/\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post/\(mapped s ->Y7 s ->Y7 entry/\YaK(w2n hp)(globals entry)).
Proof.
intros M ArenaPtr Ordered Input Fr Node Sp Hp Fit Low Room Blocks In Tag Floor Run;pose proof(proj1 M)as C.
destruct(YcY _ _ _ _ _ _ Run)as(x&A&R1).
destruct(YcY _ _ _ _ _ _ R1)as(y&B&R2).
destruct(YcY _ _ _ _ _ _ R2)as(u&D&R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_=>destruct(YdE p _ _ _ _(fun a b v R=>YuF p eq_refl a b(Some(panSem.Return v))R)R3)as(z&Call&Rest)end.
assert(Setup:evaluate(YbGf,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(YbGg _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack&Child&LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached YbGo s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v&last&Read&_&Hit&Body& ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as<-.
set(head:=set_var Ybv(ValWord fr)z)in*.
change(evaluate(Seq fill_encoding_loop(Seq(Y4h(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as ->_;pose proof(YfQ fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaE(Y4h(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin&Release&End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Yb5I _ _ _ post fin scratch_release_decl Cp Release)as(mark&_&_&Mem&_).
destruct(Ymd fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
destruct(Yceg s z fr node hp fp live kinds M ArenaPtr Ordered Fr Node Room Input Blocks In Tag Floor Setup)as(next&Next&Grow&Data).
assert(Cur:memory head(fr+n2w 16)%w=Word(n2w 0))by(exact(YceV s z fr node hp C Fr Node Hp Fit Low ltac:(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup)).
assert(HD:YKH head fr node next live kinds)by(unfold YKH in*;destruct(kinds node);exact Data).
exists head,post,next;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Next|split;[exact HD|split;[exact Cur|split;[exact Child|split;[|split;[exact Mem|]]]]]]]]].
- exact(Ycdt s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(YbGl s z None Map Arena Setup Logic.I)|].
exists next;exact(conj Next Grow).
Qed.
End QaT4.
Module QaT5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QjM QQ QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QqX QaS QQ QY QaSV Qas QMc Qrm QuF QaSm QaT4 QaT0 Qae QyZ Qan.
Theorem Ycei {F}(origin:prog 64)(start s t:state 64 F)node hp live kinds ret:Y4S s node hp ->mapped s ->Y7 s ->Yn s hp ->Ya s(strlit "node")node ->Yjl(w2n hp)live kinds ->live node ->memory s node=Word(YmH(kinds node)) ->w2n YG<=w2n hp ->reached origin start(Yh guestFn__node_rlp_fill)s ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->exists fr head post next,reached origin start fill_encoding_loop head/\evaluate(fill_encoding_loop,head)=(None,post) /\ Yk4 head fr[fr] /\Yn head next/\YKH head fr node next live kinds/\memory head(fr+n2w 16)%w=Word(n2w 0) /\memory head(fr+n2w 8)%w=Word node/\ (forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post/\Y7 head/\YaK(w2n hp)(globals head).
Proof.
intros Input M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_);intros H Node Blocks In Tag Floor At E.
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&p&ls&sh&rv&u&fin& [= <-] &L&_&Mark&_&Site&Tail& ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&pc&locals0&rt&v&z&fin' & [= <-] &Look&_&Alloc&_&Init&Run& ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YzO in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:Y7 z)by(exact(YaBk st z(n2w 48)v Arena C eq_refl Alloc))end.
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&Be&_).
apply(Yy4(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqK(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y4S entry node hp).
{ apply(YbKQ s entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Ae:Y7 entry)by(exact Az);destruct Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
unfold Yn in H0;rewrite H0 in Ap;injection Ap as<-;rewrite S in As;injection As as<-.
assert(TagE:memory entry node=Word(YmH(kinds node)))by(change(memory z node=Word(YmH(kinds node)));rewrite Mem;exact Tag).
destruct(Yceh entry fin' q node hp fp' live kinds ret Me(conj H0(conj Af S))Ordered Ie(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Blocks In TagE Floor Run)as(head&post&next&Hit&Walk&Packed&Next&Data&Cur&Child&Older&Exit&Layout).
exists q,head,post,next;split;[exact(reached_trans _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Next|split;[exact Data|split;[exact Cur|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaT5.
Module QaT6.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ QaIo.
Import Parameters.
Import QaSo QyZ QaP Qrm QaDR QaSb QeT Qcm Qa8L Qae.
Lemma Ycej hp live kinds n m i j:Yjl(w2n(hp:word64))live kinds ->live n ->live m ->i+8<=YcX(kinds n) ->j+8<=YcX(kinds m) ->(n<>m \/i<>j) ->(n+n2w i)%w<>(m+n2w j)%w.
Proof.
intros(Fit&Sep)Nn Mm I J D Eq;pose proof(Fit n Nn);pose proof(Fit m Mm);pose proof(w2n_lt hp);apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;destruct(decide(n=m))as[->|Ne];[intuition lia|destruct(Sep n m Nn Mm Ne);lia].
Qed.
Theorem Ycek {F}(s t:state 64 F)hp live kinds fr node n off:mapped s ->Yn s hp ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) -> (forall c,live c ->w2n YG<=w2n c) ->live node ->live n ->off+8<=YcX(kinds n) -> (node<>n \/(off<>8/\off<>16)) ->off<>24 ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->evaluate(YzY,s)=(None,t) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w.
Proof.
intros M H Blocks Graph High In Nn Fit Other NC(S&P&_&_&RS&RP)Top Nd Info Run.
pose proof(proj1 Blocks n Nn)as R;pose proof(w2n_lt hp)as Dim;pose proof(YkH(kinds node))as Min.
assert(Addr:w2n(n+n2w off)%w=w2n n+off)by(apply Yo;lia).
apply(Ybi2 s t fr node hp(n+n2w off)%w M Top Nd Info H ltac:(lia));[|exact Run].
intros[E|[E|[(_&st&pad&S' &P' &Over)|(ch&Link&Need&E)]]].
- exact(Ycej hp live kinds n node off 8 Blocks Nn In Fit ltac:(lia)ltac:(intuition congruence)E).
- exact(Ycej hp live kinds n node off 16 Blocks Nn In Fit ltac:(lia)ltac:(intuition congruence)E).
- rewrite S in S';rewrite P in P';injection S' as<-;injection P' as<-;pose proof(High n Nn);unfold Yn5 in Over;lia.
- pose proof(Yce5 s live kinds node ch Graph In(proj1 Need)Link)as Ic.
pose proof(YkH(kinds ch));exact(Ycej hp live kinds n ch off 24 Blocks Nn Ic Fit ltac:(lia) (or_intror NC)E).
Qed.
End QaT6.
Module QaT7.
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
Import Qan QaZ QaIo.
Import alignment.
Import Parameters.
Import QaT6 QaSx QyZ QaP Qrm Qcm Qa8L Qae QV0 QUa QFa Q6N Q4t.
Theorem Ycel {F}(s t:state 64 F)(h hp next:word64)live kinds fr node:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n(next:word64) ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->w2n YG<=w2n h ->(forall n,live n ->w2n h+16<=w2n n) ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->evaluate(YzY,s)=(None,t) ->Yv9 s(w2n hp)live kinds ->Yw4 s(w2n h+16)live kinds ->Yv9 t(w2n next)live kinds/\Yw4 t(w2n h+16)live kinds.
Proof.
intros M H Al Grow Blocks Graph Low High In Layout Top Nd Data Run Paths Above.
assert(L:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
assert(Header:forall n,live n ->Yua(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;assert(Size:48<=YcX(kinds n))by(destruct K as[->| ->];cbn[YcX];lia).
exact(Ycek s t hp live kinds fr node n off M H Blocks Graph L In I ltac:(lia)ltac:(right;lia)ltac:(lia)Layout Top Nd Data Run). }
split.
- intros n I K;destruct(Paths n I K)as(key&len&Ptr&Len&V&Disj).
exists key,len;rewrite !Header by(assumption||auto);split;[exact Ptr|split;[exact Len|split;[|exact Disj]]].
destruct V as[Z|Slice];[left;exact Z|right].
assert(Same:forall a,YLG key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(Above n I K key len Ptr Len a Cell)as Base.
pose proof(YcF6 key len(w2n hp)a(proj1 Slice)(w2n_lt hp)Cell)as Below.
assert(Aligned:aligned 3 a)by(destruct Cell as(j&_& ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,Aligned;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in Aligned.
exact(YceY s t hp live kinds fr node a M H Blocks Graph In ltac:(lia)ltac:(lia) (Disj a Cell)Layout Top Nd Data Run). }
assert(St:YyW t key len(w2n hp)).
{ apply(YcF5 s t YzY None key len(w2n hp)(fun a=>memory t a<>memory s a)Run Slice);[intros a NN;apply NNPP;exact NN|intros a C NE;exact(NE(Same a C))]. }
destruct St as(B&Bytes);split;[lia|exact Bytes].
- intros n I K key len Ptr Len;rewrite Header in Ptr,Len by(assumption||auto);exact(Above n I K key len Ptr Len).
Qed.
End QaT7.
Module QaT8.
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
Import Qan QaZ QaIo.
Import Parameters.
Import QaT6 QaSo QaSr QyZ QaP Qrm Qa8L Qae Qcm Qqd.
Theorem Ycem {F}(s t:state 64 F)hp live kinds fr node:mapped s ->Yn s hp ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) -> (forall c,live c ->w2n YG<=w2n c) ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->evaluate(YzY,s)=(None,t) ->holds(Yk8 kinds live)(memory t) /\(YceN s live kinds ->YceN t live kinds).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Run.
assert(Field:forall n off,live n ->off+8<=YcX(kinds n) ->off<>8 ->off<>16 ->off<>24 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O8 O16 O24;exact(Ycek s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit(or_intror(conj O8 O16))O24 Layout Top Nd Data Run). }
assert(Frame:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&Nn& [->|Edges]).
- pose proof(Field n 0 Nn ltac:(pose proof(YkH(kinds n));lia)ltac:(lia)ltac:(lia)ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in Edges;try contradiction.
+subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[YcX];lia)ltac:(lia)ltac:(lia)ltac:(lia)).
+destruct Edges as(i&I& ->);exact(Field n(32+i*8)Nn ltac:(rewrite K;cbn[YcX];lia)ltac:(lia)ltac:(lia)ltac:(lia)). }
split;[apply(holds_local _(memory s)(memory t));assumption|].
intros Proper n Nn;pose proof(Proper n Nn)as E;destruct(kinds n)eqn:K;try exact E.
- rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
- intros i I;unfold YkV;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
End QaT8.
Module QaT9.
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
Import Qan QaZ Qad QaIo.
Import Parameters.
Import QaT6 QaSo Qf8 QaSs QyZ QaP Qrm QaDG Qcm Qa8L Qae.
Theorem finish_indexed_value_cache {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Yn s hp ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) -> (forall c,live c ->w2n YG<=w2n c) ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->holds(YR2 h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->evaluate(YzY,s)=(None,t) ->holds(YR2 h kinds live)(memory t) /\holds(indexed_cache_nodes live)(memory t).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Values Cache Run.
split.
- apply(holds_local _(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply(Ycek s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit);try assumption;destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(Ybha s t fr node M Top Nd Data Run)as(buf&bytes&_&Room&_&Len&_).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n Yy)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YkH(kinds n))as Size.
rewrite(Ycek s t hp live kinds fr node n 16 M H Blocks Graph High In Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia)Layout Top Nd Data Run);exact Old.
Qed.
End QaT9.
Module QaTA.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import QaT7 QaT8 QaT9 QaSx QPO QaSr Qrm Qa8L Qcm QyZ QD9 QaDQ Qa2 ProtectedGlobal QaN.
Theorem finish_indexed_pool {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->evaluate(YzY,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros M(out&dst&sec&Hp&Out&Dst&Room&WS&DS&High&Sec&Blocks&Graph&Paths&Above) (Val&Cache&Edges)Al Cap In Layout Top Nd Data Run.
assert(Low:w2n YG<=w2n h)by(unfold YgG in WS;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(Ybi1 YzY s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Growth).
destruct(Ycel s t h hp next live kinds fr node M Hp Al(proj1 Growth)Blocks Graph Low High In Layout Top Nd Data Run Paths Above)as(P&A).
destruct(Ycem s t hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Run)as(G&E).
destruct(finish_indexed_value_cache s t h hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Val Cache Run)as(V&C).
assert(Addr:w2n(h+n2w 8)%w=w2n h+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(S:memory t(h+n2w 8)%w=Word sec).
{ rewrite<-Sec;apply(YceY s t hp live kinds fr node _ M Hp Blocks Graph In);try assumption;try lia.
intros(n&I&B);pose proof(High n I);lia. }
exists next;split;[exact Growth|split;[|exact(conj V(conj C(E Edges)))]].
exists out,dst,sec;split;[exact Next|split].
- rewrite(YbP(strlit "mpt_hash_scratch")_(YbL _ 12)YzY ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Out.
- split.
+rewrite(YbP(strlit "mpt_key_scratch")_(YbL _ 12)YzY ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Dst.
+assert(B:Yjl(w2n next)live kinds)by(split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]).
repeat first[assumption|split|lia].
Qed.
End QaTA.
Module QaTB.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import QaSy QaT0 QaSw Qrm QPO QyZ Qcm Qa8L.
Definition Y2H {F}(s:state 64 F)fr hp live kinds:=w2n Yy<=w2n fr/\w2n fr+48<=dimword 64/\exists n i,live n/\i<=16/\ memory s(fr+n2w 8)%w=Word n/\memory s(fr+n2w 16)%w=Word(n2w i) /\ (kinds n=extension_block \/kinds n=branch_block) /\YKH s fr n hp live kinds.
Lemma Ycen {F}(s t:state 64 F)fr hp next live kinds:Y2H s fr hp live kinds -> (forall off,off=8 \/off=16 \/off=40 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w) -> (YceZ s fr hp live kinds ->YceZ t fr next live kinds) ->Y2H t fr next live kinds.
Proof.
intros(Low&Room&n&i&In&Bound&Nd&Idx&K&Data)W Compact.
split;[exact Low|split;[exact Room|exists n,i]].
rewrite W by auto;rewrite(W 16)by auto;repeat first[assumption|split].
unfold YKH in*;destruct K as[Ext|Br];[rewrite Ext in*;auto|rewrite Br in*;rewrite W by auto;assumption].
Qed.
Theorem Yceo {F}(s t:state 64 F)(frames:list word64)h hp next live kinds n q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")n ->Ydo s h hp live kinds ->live n ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->Yb5 s Yc2 Yc1 YG ->YJI s q n ->evaluate(YzY,s)=(None,t) ->(forall fr,List.In fr frames ->Y2H s fr hp live kinds) ->forall fr,List.In fr frames ->Y2H t fr next live kinds.
Proof.
intros M Top Nd Pool In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low&Room&_);apply(Ycen s t fr hp next live kinds Old).
- intros off O;apply(YceX s t h hp live kinds n q M Top Nd Pool In Cap Lay Data Run).
rewrite Yo by lia;lia.
- intros Susp;exact(Yceb s t h hp next live kinds n q fr M Top Nd Pool In Cap Grow Low Room Lay Data Susp Run).
Qed.
End QaTB.
Module QaTC.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIo.
Import QaT0 QaTB QyZ.
Definition Ycep {F}(s:state 64 F)fr hp live kinds:=w2n Yy<=w2n fr/\w2n fr+48<=dimword 64/\exists n i,live n/\i<=16/\ memory s(fr+n2w 8)%w=Word n/\memory s(fr+n2w 16)%w=Word(n2w i) /\YKH s fr n hp live kinds.
Definition Y5p {F}(s:state 64 F)frames hp live kinds:=match frames with nil=>True|fr::rest=>Ycep s fr hp live kinds/\ forall p,List.In p rest ->Y2H s p hp live kinds end.
Lemma Yceq {F}(s:state 64 F)fr hp live kinds:Y2H s fr hp live kinds ->Ycep s fr hp live kinds.
Proof.
intros(Low&Room&n&i&In&B&Nd&Cur&_&Data).
split;[exact Low|split;[exact Room|exists n,i;repeat first[assumption|split]]].
Qed.
Lemma Ycer {F}(s:state 64 F)rest hp live kinds: (forall p,List.In p rest ->Y2H s p hp live kinds) ->Y5p s rest hp live kinds.
Proof.
destruct rest as[|fr tail];[intros;exact Logic.I|intros All;split;[apply Yceq,All;left;reflexivity|intros;apply All;right;assumption]].
Qed.
End QaTC.
Module QaTD.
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
Import Qad QaIo.
Import QaSt QaSu QaSr QPO Qae Qcm Qas QnC QJ Qba QT2 QD9 QaSm Qan.
Import Parameters.
Import QaT5 QaTC QyZ.
Theorem Yces {F}(s t:state 64 F)h hp live kinds node ret:mapped s ->Y7 s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "node")node ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->exists fr head post next,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head/\ evaluate(fill_encoding_loop,head)=(None,post) /\Yk4 head fr[fr] /\Y5p head[fr]next live kinds/\ w2n hp<=w2n next<=w2n Yy/\Ydo head h next live kinds/\ indexed_node_data head h live kinds/\Y7 head/\ (forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post.
Proof.
intros M Arena Pool Typed In Lay Node Run.
pose proof Pool as(out&dst&sec&Hp&_&_&_&Work&_&_&_&Blocks&Graph&_).
pose proof Arena as(p&fp&sp& (P&_) &_&Cap&_&_&_&Al&_);rewrite Hp in P;injection P as<-.
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YmH(kinds node))in Tag;subst k.
destruct(Ycei _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof Pool as(_&_&_&_&_&_&Room&_);lia) (reached_root _ _)Run)as(fr&head&post&next&At&Loop&Stack&Next&Data&Cur&Child&Old&Exit&Ar&next' &Next' &Grow).
unfold Yn in Next;rewrite Next in Next';injection Next' as<-.
destruct(frame_indexed_pool s head h hp next live kinds Pool Typed Al(proj1 Grow)Next(fun k K=>YceT s head _ k(proj1 M)At K) (YbJ _ _ _ _ At)(QT2.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Y5p head[fr]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
exists fr,head,post,next;repeat first[assumption|split].
Qed.
End QaTD.
Module QaTE.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import alignment.
Import QaTB QaSy QaDN.
Theorem Ycet {F}(s t:state 64 F)fr hp next live kinds:Y2H s fr hp live kinds ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp \/w2n fr<=w2n a ->memory t a=memory s a) ->Y2H t fr next live kinds.
Proof.
intros Old Grow Dom Be W;pose proof Old as(Low&Room&_).
apply(Ycen s t fr hp next live kinds Old).
- intros off O;apply W;right;rewrite Yo by lia;lia.
- intros Susp;apply(Ycea s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]];apply W.
+right;destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
+left;destruct Susp as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybht in Pos;unfold Ybhs;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
End QaTE.
Module QaTF.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo.
Import Parameters.
Import Qa7s QaTB QaTE Qas QnC QaSc Qcm Qa2 ProtectedGlobal.
Theorem Yceu {F}(s u:state 64 F)hp fp sp fr rest live kinds:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp(fr::rest) ->Yb5 s Yc2 Yc1 YG -> (forall p,List.In p rest ->Y2H s p hp live kinds) ->evaluate(YsT,s)=(None,u) ->YaH u hp fp sp/\Yb5 u Yc2 Yc1 YG/\ (forall p,List.In p rest ->Y2H u p hp live kinds) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M(Hp&Fp&Sp) (_&Cap&_&_&_&_) (_&Low&Top&Base&_&_&Tail)Lay Wait Run.
assert(G:forall key,List.In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key I;assert(Check:call_global_check key(preserves_key key 4)YsT=true)by(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity).
exact(YbP key _(YbL key 4)YsT Check s u None(proj1 M)Run). }
pose proof(YbFe _ _ _ Tail)as End.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yo;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,w2n a+8<=w2n hp \/w2n fr+48<=w2n a ->memory u a=memory s a).
{ intros a B;apply(YbGc s u fr a(proj1 M)Top);[intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia|exact Run]. }
split;[unfold YaH;rewrite !G by(cbn;auto 8);auto|split].
- unfold Yb5 in*;rewrite !G by(cbn;auto 8);exact Lay.
- split;[|intros;apply W;auto].
intros p I;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycet s u p hp hp live kinds(Wait p I)(N.le_refl _)Dom Be).
intros a[Below|Above];apply W;[auto|right;pose proof(Yce7 _ _ _ Tail p I);lia].
Qed.
End QaTF.
Module QaTG.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QbB QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QoH Qk7 Qrm QuF.
Theorem Ycev {F} (s t:state 64 F)q parent node hp fp:mapped s ->YaH s hp fp q ->YbA hp fp q ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->w2n q+48<=scratchEnd ->Y4S s node hp ->evaluate(Yb6Y,s)=(None,t) ->YJI t q node.
Proof.
intros M P O Cf Top Child Room Input Run;destruct(YbFX s t q parent node Cf Top Child Run)as(u&Tail&L&G&C&Mem).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_);pose proof(evaluate_invariants _ _ _ _ Tail)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs s)by congruence.
assert(Mu:mapped u)by(split;[rewrite C;apply M|rewrite Dom;apply M]).
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
pose proof O as Bounds;destruct Bounds as(_&Fit&Low&Order&_).
assert(InputU:Y4S u node hp).
{ apply(YbKQ s u node hp Input Dom ltac:(congruence));[intros;rewrite G;reflexivity|].
intros a Below;rewrite Mem;apply Qk7.YbFY;[exact End|left;lia]. }
destruct(Ya1 _ _ _ _ Tail)as(v&Call&Assign).
pose proof(YbKI u v(Var Local(strlit "cf")) (Var Local(strlit "child"))q node hp fp q Mu ltac:(unfold YaH;rewrite G;exact P)O ltac:(cbn[eval];rewrite L;exact Cf)ltac:(cbn[eval];rewrite L;exact Child)ltac:(lia)Room InputU Call)as Data.
destruct(YcZ _ _ _ _ Assign)as(value&Read& ->);exact Data.
Qed.
End QaTG.
Module QaTH.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import Qa2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qgn QoH QnC QfY Qs0 Qrm QuF QaTG Qu9 QjM.
Theorem Ycew {F} (s t:state 64 F)hp fp sp frames node:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp frames ->Ya s(strlit "child")node ->Y4S s node hp ->evaluate(YNo,s)=(None,t) ->let q:=YqK(n2w 48)sp in Yk4 t q(q::frames) /\memory t(q+n2w 8)%w=panSem.Word node/\YJI t q node.
Proof.
intros M P O(Sp&Low&Top&Links)Child Input Run q;destruct P as(Hp&Fp&Sp0).
pose proof O as Bounds;destruct Bounds as(_&Fit&Lo&Order&Height&_).
destruct(YbFn s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Fit Lo Run)as(actual&_&_&_&Packed&Cell&_).
rewrite fill_push_code in Run;destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
rewrite(proj1 M)in L;pose proof(YI _ _ _ _ Alloc M)as Mz;pose proof(evaluate_invariants _ _ _ _ Alloc)as(D&_&BE&_).
destruct(YbKR s z hp fp sp pc ls sh v M(conj Hp(conj Fp Sp))O L Alloc)as(-> &Pz&Oz&Room&Mem&G).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in Fill end.
assert(K:Ya entry(strlit "cf")q/\Ya entry Ybv(YzJ frames) /\Ya entry(strlit "child")node).
{ unfold entry,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Cf&Parent&Ch).
assert(InputE:Y4S entry node hp).
{ apply(YbKQ s entry node hp Input D BE);[intros key[<-|[<-|[]]];change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|intros;exact(f_equal(fun m=>m a)Mem)]. }
change(w2n q+48<=w2n sp)in Room.
assert(Heap:YJI u q node)by(exact(Ycev entry u q(YzJ frames)node hp fp Mz Pz Oz Cf Parent Ch ltac:(lia)InputE Fill)).
assert(H:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q)).
{ rewrite(YbP _ _(YbL _ 16)Yb6Y push_tail_global entry u None(proj1 Mz)Fill);exact(proj2(proj2 Pz)). }
pose proof(proj1 Packed)as Pa;change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord actual))in Pa;rewrite H in Pa;injection Pa as<-.
exact(conj Packed(conj Cell Heap)).
Qed.
End QaTH.
Module QaTI.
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
Import Qan Qad QaIo.
Import Parameters.
Import QaT3 QaSv QaT0 Qrm QuF QoH Qgn QfY QjM Qu9 Qas QyZ QnC Qae QaB.
Theorem Ycex {F}(s t:state 64 F)hp fp sp frames node live kinds:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp frames ->Ya s(strlit "child")node ->Y4S s node hp ->Yjl(w2n hp)live kinds ->live node ->memory s node=Word(YmH(kinds node)) ->w2n YG<=w2n hp ->evaluate(YNo,s)=(None,t) ->let q:=YqK(n2w 48)sp in exists next,Yn t next/\YKH t q node next live kinds/\memory t(q+n2w 16)%w=Word(n2w 0).
Proof.
intros M P O(Sp&Low&Top&Links)Child Input Blocks In Tag Floor Run q.
rewrite fill_push_code in Run;destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
rewrite(proj1 M)in L;pose proof(YI _ _ _ _ Alloc M)as Mz;pose proof(evaluate_invariants _ _ _ _ Alloc)as(D&_&BE&_).
destruct(YbKR s z hp fp sp pc ls sh v M P O L Alloc)as(-> &Pz&Oz&Room&Mem&G).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in Fill end.
assert(K:Ya entry(strlit "cf")q/\Ya entry Ybv(YzJ frames) /\Ya entry(strlit "child")node).
{ unfold entry,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Cf&Par&Ch);change(w2n q+48<=w2n sp)in Room.
assert(Ie:Y4S entry node hp).
{ apply(YbKQ s entry node hp Input D BE);[intros key[<-|[<-|[]]];change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|intros;exact(f_equal(fun m=>m a)Mem)]. }
assert(Te:memory entry node=Word(YmH(kinds node)))by(change(memory z node=Word(YmH(kinds node)));rewrite Mem;exact Tag).
pose proof O as(_&Fit&_&_&High&_).
destruct(Ycef entry u q(YzJ frames)node hp fp live kinds Mz Pz Oz Cf Par Ch ltac:(lia)Ie Blocks In Te Floor Fill)as(next&Next&Grow&Data).
pose proof Oz as(_&_&FL&FQ&_);change(w2n fp<=w2n q)in FQ;assert(LowQ:w2n Yy<=w2n q)by(change(w2n Yy)with scratchStart;lia).
pose proof(YceW entry u q(YzJ frames)node hp(proj1 Mz)Cf Par Ch(proj1 Pz)Fit LowQ ltac:(unfold scratchEnd in High;change(w2n q+48<=18446744073709551616);lia)Fill)as Cur.
exists next;split;[exact Next|split;[|exact Cur]];unfold YKH in*;destruct(kinds node);exact Data.
Qed.
End QaTI.
Module QaTJ.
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
Import Qan Qad QaIo.
Import Parameters.
Import QaSt QaTH Qs0 QaSr QPO Qas Qcm Qrm QnC QoH QaDQ Qa2 ProtectedGlobal QaN QD9.
Theorem push_indexed_pool {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp frames ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "child")node ->evaluate(YNo,s)=(None,t) ->exists q next,Yk4 t q(q::frames) /\memory t(q+n2w 8)%w=Word node/\YJI t q node/\ w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena Ordered Stack Pool Typed In Lay Child Run.
pose proof Pool as(out&dst&sec&H&_&_&_&Work&_).
pose proof Ordered as(_&Cap&Lo&Order&Upper&Al&_);pose proof Arena as(Hp&Fp&Sp).
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
destruct(Ycew s t hp fp sp frames node M Arena Ordered Stack Child(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay)Run)as(Packed&Nd&Data).
pose proof Stack as(_&_&Top&Links).
destruct(YbFn s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(Ybi1 YNo s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 12)YNo=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbP k _(YbL k 12)YNo Check s t None(proj1 M)Run). }
destruct(frame_indexed_pool s t h hp next live kinds Pool Typed Al(proj1 Grow)Next Gl Dom Be(fun a B=>Old a(or_introl B)))as(P&D).
eexists;exists next;split;[exact Packed|split;[exact Nd|split;[exact Data|split;[exact Grow|auto]]]].
Qed.
End QaTJ.
Module QaTK.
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
Import Qan Qad QaIo.
Import Parameters.
Import QaTI QaTJ QaTE QaTC QaTB QaSr QPO Qas QnC Qae Qcm QyZ QD9 QaSc QoH QaTH QjM.
Theorem push_waiting_frames {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp frames ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y2H s fr hp live kinds) ->evaluate(YNo,s)=(None,t) ->exists q next,Yk4 t q(q::frames) /\w2n hp<=w2n next<=w2n Yy/\ Ydo t h next live kinds/\indexed_node_data t h live kinds/\Y5p t(q::frames)next live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Lay Ch Wait Run.
pose proof Pool as(o&d&sec&_&_&_&Room&Work&_&_&_&Blocks&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n o+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YmH(kinds node))in Tag;subst k.
destruct(Ycex s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(lia)Run)as(heap&H&Data&Cur).
destruct(push_indexed_pool s t h hp fp sp live kinds frames node M Ap Ord Stack Pool Typed In Lay Ch Run)as(q&next&P&Nd&_&Grow&Pnext&TypedNext&W).
pose proof Pnext as(_&_&_&Np&_);unfold Yn in H;rewrite H in Np;injection Np as<-.
pose proof(Ycew s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Pact&_);pose proof(proj1 P)as Ptr;rewrite(proj1 Pact)in Ptr;injection Ptr as<-.
exists(YqK(n2w 48)sp),heap;split;[exact P|split;[exact Grow|split;[exact Pnext|split;[exact TypedNext|split;[|exact W]]]]].
pose proof P as(_&Lower&_&_&_&_&Tail);pose proof(YbFe _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycet s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply W;[left;exact Older|right;pose proof(Yce7 _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
End QaTK.
Module QaTL.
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
Import QN QT QU QQ Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import alignment.
Import QaTA QaSc QaSr Qa8L QnC QPO Qrm Qcm QoH Qke QaSX.
Theorem pop_indexed_pool {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->YJI s fr node ->evaluate(YU8,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Yk4 t sp rest/\(forall a,Ycdw(w2n hdr)a ->memory t a=memory s a).
Proof.
intros M Packed Nd Pool Typed Al Cap In Below Layout Data Run.
assert(W:forall mid,evaluate(YzY,s)=(None,mid) ->forall a,List.In a(fr::rest) \/Ycdw(w2n hdr)a ->memory mid a=memory s a).
{ intros mid E;exact(Yce8 s mid h hp hdr live kinds node sp fr rest M Packed Nd Pool In Below Cap Layout Data E). }
destruct(YbHx s t sp fr rest(proj1 M)Packed(fun mid E a I=>W mid E a(or_introl I))Run)as(Stack&_).
destruct(Ya1 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(YzY,s)=(None,mid))in Fin.
destruct(finish_indexed_pool s mid h hp live kinds fr node M Pool Typed Al Cap In Layout(proj1(proj2(proj2 Packed)))Nd Data Fin)as(next&Grow&P&D).
destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
exists next;split;[exact Grow|split;[exact P|split;[exact D|split;[exact Stack|]]]].
intros a I;exact(W mid Fin a(or_intror I)).
Qed.
End QaTL.
Module QaTM.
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
Import QN QT QU QQ Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import alignment.
Import QaTL QaTB QaSr QaSX QnC QPO Qrm Qcm QoH.
Theorem pop_waiting_frames {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->YJI s fr node ->(forall p,List.In p rest ->Y2H s p hp live kinds) ->evaluate(YU8,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Yk4 t sp rest/\(forall a,Ycdw(w2n hdr)a ->memory t a=memory s a) /\ forall p,List.In p rest ->Y2H t p next live kinds.
Proof.
intros M Stack Nd Pool Typed Al Cap In Low Lay Data Rest Run.
destruct(pop_indexed_pool s t h hp hdr live kinds node sp fr rest M Stack Nd Pool Typed Al Cap In Low Lay Data Run)as(next&Grow&P&T&S&Keep).
exists next;split;[exact Grow|split;[exact P|split;[exact T|split;[exact S|split;[exact Keep|]]]]].
destruct(Ya1 _ _ _ _ Run)as(mid&Fin&Pop);destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
exact(Yceo s mid rest h hp next live kinds node fr M(proj1(proj2(proj2 Stack)))Nd Pool In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
End QaTM.
Module QaTN.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo.
Import Qbl Qbw QJ QyZ.
Definition Ycey:prog 64:=Call(Some(Some(Local,strlit "found"),None))(strlit "_node_needs_rlp")[Var Local(strlit "child")].
Lemma Ycez {F}(s t:state 64 F)ret:Ya s(strlit "child")(n2w 0) ->evaluate(Yh guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
intros Ch;cbn[Yh guestFn__node_needs_rlp body].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];unfold Ya in Ch;rewrite Ch.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];intros[= <- _];reflexivity.
Qed.
Theorem Ycf0 {F}(s t:state 64 F)(live:word64->Prop)child:code s=Yi ->Ya s(strlit "child")child ->(child=n2w 0 \/live child) ->evaluate(Ycey,s)=(None,t) ->Ya t(strlit "child")child/\(forall found,Ya t(strlit "found")found ->found<>n2w 0 ->live child).
Proof.
intros C Ch Maybe Run;destruct(Ydi s t(Some(strlit "found"))_ _ Run)as(pc&ls&sh&ret&u& (vs&A&L&_) &Body&_&Loc).
split;[unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Ch|].
intros found Fd NZ;destruct Maybe as[->|I];[|exact I].
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
rewrite C in L;assert(D:FLOOKUP Yi(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(Yh guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Arg& ->).
pose proof(Ycez(set_locals ls(dec_clock s))u ret Arg Body)as ->;unfold Ya in Fd;rewrite Loc in Fd;cbn[YEY]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as Eq;exfalso;apply NZ;symmetry;exact Eq.
Qed.
End QaTN.
Module QaTO.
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
Import QN QT QU Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTN Qa7s QaN QyZ QaP Qa8K Qk7.
Definition Ycf1:=match YsT with If _ ext _=>ext|_=>panLang.Skip end.
Theorem Ycf2 {F}(s t:state 64 F)n fr i live kinds:code s=Yi ->holds(Yk8 kinds live)(memory s) ->live n ->kinds n=extension_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->evaluate(Ycf1,s)=(None,t) -> (exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ (forall found,Ya t(strlit "found")found ->found<>n2w 0 ->exists c,Ya t(strlit "child")c/\live c).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(Yq3 _ _ _ _ Run)as[(w&Guard&NZ&Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(Ya1 _ _ _ _ Take)as(x&Store&Tail);destruct(Ya1 _ _ _ _ Tail)as(y&Assign&Call).
destruct(Qk7.header_store s x(strlit "top")fr 16(panLang.Const(n2w 1))(n2w 1)Top eq_refl Store)as(Lx&_&Mx).
assert(Nx:Ya x(strlit "nd")n)by(unfold Ya;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(YcZ _ _ _ _ Assign)as(v&Read& ->);pose proof(YyF x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold YDD in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:Ya en(strlit "child")c)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)).
destruct(Ycf0 en t live c Ce Ch Edge Call)as(CT&Live).
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;exact(conj CT(Live f Fd Non))].
rewrite(YbGa Ycey en t None eq_refl Ce Call);change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
Qed.
End QaTO.
Module QaTP.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo.
Import Qa7s Qrg QaTO Qlx QdP QyZ.
Theorem Ycf3 {F}(s t:state 64 F)k found:Ya s(strlit "k")(YmH k) ->Ya s(strlit "found")(n2w 0) ->evaluate(YsT,s)=(None,t) ->Ya t(strlit "found")found ->found<>n2w 0 ->k=extension_block \/k=branch_block.
Proof.
intros Tag Zero Run Fd NZ;destruct k;try solve[auto];cbn[YmH]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycf1 YbGe,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbGe,s)=(None,t))in Run;cbv[YbGe YsT Yiw first_loop Yh guestFn__node_rlp_fill body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;unfold Ya in Fd;rewrite Zero in Fd;injection Fd as E;exfalso;apply NZ;symmetry;exact E.
Qed.
End QaTP.
Module QaTQ.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIo.
Import alignment.
Import Parameters.
Import QaSt Qa7s Qa8O QaSr QPO Qae QnC Qa2 ProtectedGlobal QaN.
Theorem scan_indexed_pool {F}(s t:state 64 F)h hp sp live kinds fr rest:mapped s ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(YsT,s)=(None,t) ->Yk4 t sp(fr::rest) /\Ydo t h hp live kinds/\indexed_node_data t h live kinds/\ forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Typed Al Cap Run;pose proof Pool as(out&dst&sec&Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbFe _ _ _ Tail)as Room.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yo;unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbGc s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbP(strlit "heap_ptr")_(YbL _ 4)YsT(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 4)YsT=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbP k _(YbL k 4)YsT Check s t None(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(frame_indexed_pool s t h hp hp live kinds Pool Typed Al(N.le_refl _)Ht Gl Dom Be Old)as(P&D).
exact(conj(YbI3 s t sp fr rest(proj1 M)Stack Run)(conj P(conj D W))).
Qed.
End QaTQ.
Module QaTR.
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
Import QN QT QU Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo QaO.
Import QaTN Qlx QaN Qqd QwY QyZ QaP.
Definition Ycf4:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma Ycf5 {F}(s:state 64 F)n i v:Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->eval s Ycf4=Some v ->v=ValWord(YkV(memory s)n i).
Proof.
intros Nd Idx;set(addr:=Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(QwY.slot_address n i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nd,Idx.
change(Some(ValWord(n+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(QwY.slot_address n i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(YkV(memory s)n i));cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f].
destruct(classical_dec _);[|discriminate];unfold YkV;destruct(memory s _);intros[= <-];reflexivity.
Qed.
Theorem Ycf6 {F}(s t:state 64 F)live kinds n i:code s=Yi ->holds(Yk8 kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<16 ->evaluate(child_step,s)=(None,t) ->Ya t(strlit "i")(n2w(i+1)) /\Ya t(strlit "child")(YkV(memory s)n i) /\ (forall found,Ya t(strlit "found")found ->found<>n2w 0 ->live(YkV(memory s)n i)).
Proof.
intros C Graph In K Nd Idx Small Run.
destruct(Ya1 _ _ _ _ Run)as(x&Select&Rest);destruct(Ya1 _ _ _ _ Rest)as(y&Inc&Call).
destruct(YcZ _ _ _ _ Select)as(v&Read& ->);pose proof(Ycf5 s n i v Nd Idx Read)as ->.
destruct(YcZ _ _ _ _ Inc)as(v&ReadI& ->).
assert(V:v=ValWord(n2w(i+1))).
{ change(eval(set_var(strlit "child")(ValWord(YkV(memory s)n i))s)(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])=Some v)in ReadI;cbn[eval extra.OPT_MMAP set_var locals]in ReadI;rewrite Idx in ReadI.
change(Some(ValWord(n2w i+(n2w 1+n2w 0))%w)=Some v)in ReadI.
rewrite(proj1 WORD_ADD_0),word_add_n2w in ReadI;injection ReadI as<-;reflexivity. }
subst v;pose proof(proj2(Graph n In))as Edges;unfold YDD in Edges;rewrite K in Edges.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:Ya en(strlit "child")(YkV(memory s)n i))by(unfold en,Ya;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ycf0 en t live _ C Ch(Edges i Small)Call)as R;split;[|exact R].
unfold Ya;rewrite(Ybf(strlit "i")Ycey eq_refl _ _ _ Call Logic.I).
unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaTR.
Module QaTS.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QaO.
Import QaTR Qlx Qa7s QaN QcZ Qi2 QyZ QaP.
Definition Ycf7 {F}(s:state 64 F)(live:word64->Prop):=forall found,Ya s(strlit "found")found ->found<>n2w 0 ->exists c,Ya s(strlit "child")c/\live c.
Theorem Ycf8 {F}(s t:state 64 F)live kinds n i:code s=Yi ->holds(Yk8 kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<=16 ->Ycf7 s live ->evaluate(While YaDq child_step,s)=(None,t) -> (exists j,i<=j<=16/\Ya t(strlit "i")(n2w j)) /\Ycf7 t live.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDq)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as<-;split;[exists i;split;[lia|exact Idx]|exact Sel]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(YaDr s w G Nz)as(j&J&Small);unfold Ya in J,Idx;rewrite Idx in J;injection J as<-.
assert(Lt:i<16).
{ change(Ye6(n2w i)<Ye6(n2w 16))in Small;unfold Ye6 in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(YuF child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
destruct(Ycf6(dec_clock s)mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next&Ch&When).
pose proof(YbGa child_step(dec_clock s)mid None eq_refl C Step)as Mem.
assert(Gm:holds(Yk8 kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:Ya mid(strlit "nd")n)by(unfold Ya;rewrite(Ybf(strlit "nd")child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Sm:Ycf7 mid live)by(intros f Fd Non;eexists;split;[exact Ch|exact(When f Fd Non)]).
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH(clock mid)ltac:(lia)mid t(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Gm In K Nm Next ltac:(lia)Sm E)as((j&Bounds&Final) &Good);split;[exists j;split;[lia|exact Final]|exact Good].
Qed.
End QaTS.
Module QaTT.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo QaO.
Import QaTS Qlx Qa7s QaN QyZ QaP Qa8K Qk7 QaB QYC.
Definition Ycf9:=match YsT with If _ _(If _ b _)=>b|_=>panLang.Skip end.
Theorem YcfA {F}(s t:state 64 F)n fr i live kinds:code s=Yi ->holds(Yk8 kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(Ycf9,s)=(None,t) -> (exists j,i<=j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\Ycf7 t live.
Proof.
intros C Graph In K Nd Top Zero Cur B Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Read&Body& ->);pose proof(YyF s _ fr 16 _ v Top Cur Read)as ->.
destruct(Ya1 _ _ _ _ Body)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ne:Ya en(strlit "nd")n)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:Ya en(strlit "i")(n2w i))by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:Ycf7 en live).
{ intros f Fd Non;unfold en,Ya in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(Ycf8 en mid live kinds n i C Graph In K Ne Ie B Init Loop)as((j&Bounds&Idx) &Sel).
assert(Tm:Ya mid(strlit "top")fr).
{ unfold Ya;rewrite(Ybf(strlit "top")(While YaDq child_step)eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qk7.header_store mid u _ fr 16(Var Local(strlit "i"))(n2w j)Tm Idx Store)as(L&_&W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:Ya mid(strlit "found")f).
{ unfold Ya in Fd;rewrite Yb0b in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c&Ch&Good);exists c;split;[apply Ycw;[discriminate|unfold Ya;rewrite L;exact Ch]|exact Good].
Qed.
End QaTT.
Module QaTU.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIo.
Import Parameters.
Import Qlx QdP QaTS QaTT QaTO Qa7s Qrg QaP QyZ QPO QnC.
Theorem YcfB {F}(s t:state 64 F)h hp live kinds n fr sp rest i:mapped s ->Ydo s h hp live kinds ->Yk4 s sp(fr::rest) ->w2n hp<=w2n Yy ->live n ->Ya s(strlit "nd")n ->Ya s(strlit "k")(YmH(kinds n)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(YsT,s)=(None,t) -> (exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\Ycf7 t live.
Proof.
intros M(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_)Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_&Low&Top&Base&_&_&Tail).
assert(Idle:t=s ->(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\Ycf7 t live).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[YmH]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycf1 YbGe,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(Ycf1,s)=(None,t))in Run.
apply(Ycf2 s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcX]in Fit.
pose proof(YbFe _ _ _ Tail)as End;pose proof(w2n_lt hp);intro Eq;apply(f_equal w2n)in Eq.
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;unfold scratchEnd in End;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
all:change(evaluate(YbGe,s)=(None,t))in Run;cbv[YbGe YsT Yiw first_loop Yh guestFn__node_rlp_fill body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;apply Idle;reflexivity.
destruct(YcfA s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B Run)as((j&Bounds&Cell) &Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End QaTU.
Module QaTV.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import alignment.
Import Parameters.
Import QaTQ QaTU QaTS QaSy QaDN QaTO QaT0 Qa7s Qrg Qlx QdP QPO QyZ QaSr QnC.
Theorem scan_indexed_frame {F}(s t:state 64 F)h hp sp live kinds fr rest node i:mapped s ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmH(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKH s fr node hp live kinds ->evaluate(YsT,s)=(None,t) ->YKH t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ Ycf7 t live/\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur B Saved Run.
destruct(YcfB s t h hp live kinds node fr sp rest i M Pool Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(scan_indexed_pool s t h hp sp live kinds fr rest M Stack Pool Typed Al Cap Run)as(_&_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFe _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YKH in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YmH]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycf1 YbGe,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbGe,s)=(None,t))in Run.
cbv[YbGe YsT Yiw first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycea s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybhs;unfold Ybht in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
End QaTV.
Module QaTW.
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
Import Qan QaIo QaO.
Import Parameters.
Import QaTF QaTK QaTM QaTP QaTC QaTV QaTQ QaTB QaT0 QPO QaSr QnC Qas QoH Qa7s QyZ Qcm QaSX QtK QaN.
Theorem indexed_scan_and_decision {F}(s u t:state 64 F)h hp(hdr:word64)fp sp fr rest live kinds node i:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmH(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKH s fr node hp live kinds ->(forall p,List.In p rest ->Y2H s p hp live kinds) ->evaluate(YsT,s)=(None,u) ->evaluate(If Yb6X YNo YU8,u)=(None,t) ->exists frames ptr next,Yk4 t ptr frames/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Y5p t frames next live kinds/\forall a,Ycdw(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Below Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(Yceu s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&Old).
destruct(scan_indexed_pool s u h hp sp live kinds fr rest M Stack Pool Typed Al Cap Scan)as(Su&Pu&Tu&_).
destruct(scan_indexed_frame s u h hp sp live kinds fr rest node i M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof Pool as(_&_&_&_&_&_&Hroom&_).
pose proof(YI _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybf(strlit "nd")YsT eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbFa s u YsT _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YNo YU8,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(YU8,u)=(None,t))in Choice.
destruct(pop_waiting_frames u t h hp hdr live kinds node sp fr rest Mu Su Ndu Pu Tu Al Cap In Below Lu(resume_indexed_frame u h hp fp sp fr node live kinds Mu Au Ord Pu Tu In Lu Du)Wu Choice)as(next&Grow&P&T&S&W&Rest).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact T|split;[exact(Ycer t rest next live kinds Rest)|]]]].
intros a I;rewrite W by exact I;apply Old;destruct I;lia.
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YNo,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live).
pose proof(Ycf3 s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y2H u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFe _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(push_waiting_frames u t h hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Tu Live Lu Ch ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(q&next&S&Grow&P&T&Frames&W).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact T|split;[exact Frames|]]]].
intros a I;destruct I as(_&Small);rewrite W by(left;lia);apply Old;lia.
Qed.
End QaTW.
Module QaTX.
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
Import Qan QaZ QaIo.
Import QaTW QaTC QaSr Qlx QnC QPO QyZ Qcm Qas QaSX QaB Qa8K Qgn Qa8P.
Theorem indexed_encoding_row {F}(s t:state 64 F)h hp(hdr:word64)sp fr rest live kinds:mapped s ->Y7 s ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->Y5p s(fr::rest)hp live kinds ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->evaluate(Yiw,s)=(None,t) ->exists frames ptr next,Yk4 t ptr frames/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Y5p t frames next live kinds/\forall a,Ycdw(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool Typed((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Below Lay Run.
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_);rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YyF s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdV _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=YmH(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(YmH(kinds node)))by(apply(YyF u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdV _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(YdV _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya1 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en Ybv fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(YmH(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:Yk4 en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(indexed_scan_and_decision en mid last h hp hdr fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool Typed In Below Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Ty&Walk&Older).
exists frames,nextptr,next;split;[repeat(apply YbI6;[discriminate|]);exact Final|].
exact(conj P(conj Ty(conj Walk Older))).
Qed.
End QaTX.
Module QaTY.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo.
Import Qlx Qcm QaSu Qag QJ.
Lemma YcfC key:key=strlit "keccak_st" \/key=strlit "keccak_pad" ->List.forallb(entry_ok key YceR)(functions guestAst)=true/\ keeps_key key YceR(Yh guestFn__node_rlp_fill)=true/\keeps_key key YceR Yiw=true.
Proof. intros[->| ->];vm_compute;auto. Qed.
Theorem YcfD {F}(s t:state 64 F)p:code s=Yi ->reached(Yh guestFn__node_rlp_fill)s p t ->Yb5 s Yc2 Yc1 YG ->Yb5 t Yc2 Yc1 YG.
Proof.
intros C At(St&Pad&Static).
assert(G:forall key,key=strlit "keccak_st" \/key=strlit "keccak_pad" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key K;destruct(YcfC key K)as(Closed&Root&_).
exact(proj2(Yaj key YceR Closed _ _ _ _ C Root At)). }
split;[rewrite G by auto;exact St|split;[rewrite G by auto;exact Pad|exact Static]].
Qed.
Theorem YcfE {F}(s t:state 64 F):code s=Yi ->Yb5 s Yc2 Yc1 YG ->evaluate(Yiw,s)=(None,t) ->Yb5 t Yc2 Yc1 YG.
Proof.
intros C(St&Pad&Static)Run.
assert(G:forall key,key=strlit "keccak_st" \/key=strlit "keccak_pad" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key K;destruct(YcfC key K)as(Closed&_&Body).
exact(Yap key YceR Closed(Yiw,s)C Body None t Run). }
split;[rewrite G by auto;exact St|split;[rewrite G by auto;exact Pad|exact Static]].
Qed.
End QaTY.
Module QaTZ.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo QdM.
Import QaTX QaTY QaTC QaSr QPO Qcm Qas QnC Qlx Qoz QaSX Qgn QaSV.
Theorem YcfF {F}(s t:state 64 F)h hp(hdr:word64)sp frames live kinds:mapped s ->Y7 s ->Yk4 s sp frames ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->Y5p s frames hp live kinds ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,Ycdw(w2n hdr)a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Typed Frames Below Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local Ybv)(panLang.Const(n2w 0)))Yiw,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(Yiw,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfQ Yiw eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(indexed_encoding_row(dec_clock s)u h hp hdr sp q rest live kinds M Arena Pack Pool Typed Frames Below Layout Run)as(after&ptr&next&Pa&Po&Ty&Fs&Old).
assert(Mu:mapped u)by(exact(YI _(dec_clock s)_ _ Run M)).
assert(Au:Y7 u)by(exact(YbGk(dec_clock s)u None M Arena Run Logic.I)).
assert(Lu:Yb5 u Yc2 Yc1 YG)by(exact(YcfE(dec_clock s)u(proj1 M)Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Bound;rewrite(IH(clock u)Short u t next ptr after eq_refl Mu Au Pa Po Ty Fs Below Lu E a Bound);apply Old;exact Bound.
Qed.
End QaTZ.
Module QaTa.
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
Import QaIo.
Import Parameters.
Import QaTD QaTZ QaTY QaSr QaSa QaOX QPO Qa2 ProtectedGlobal Qac Qas QcG QJ.
Theorem YcfG {F}(s t:state 64 F)h hp hdr live kinds node ret:mapped s ->Y7 s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->YcVi s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YcVi t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Layout Run;pose proof Layout as(base&_&_&_&Lay&Tab).
destruct(Yces s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)as(fr&head&post&next&At&Loop&Stack&Frames&Grow&PH&DH&AH&Older&Exit).
pose proof(YcfF head post h next hdr fr[fr]live kinds(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(YcfD s head _(proj1 M)At Lay)Loop)as Keep.
apply(Yce4 s t hdr ret M Layout Run).
apply(Yqe s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbP _ _(YbL(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
- intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_&_&_&_&_&_&Room&_);lia.
Qed.
Definition typed_encoding_root {F}(s:state 64 F)h node:=exists hp live kinds,Ydo s h hp live kinds/\indexed_node_data s h live kinds/\live node.
End QaTa.
Module QaTb.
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
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP Qaa.
Import Parameters.
Import QmQ Qas Qf1.
Import QaX QAd QcG Qan QQ QbJ QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOP QPO QyZ Qae QaOS QMc QnV Q0y QaOT.
Import QaTa QaSr Qas QaOX.
Definition YcfH {F}(root:prog 64)(start:state 64 F):= (forall s hp,reached root start(Yh guestFn_node_rlp)s ->Yn s hp ->w2n hp<=w2n Yy/\Yb5 s Yc2 Yc1 YG) /\ (forall en,reached root start(Yh guestFn__node_rlp_fill)en ->Y7 en).
Theorem YcfI {F}root(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start(Yh guestFn_node_rlp)s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yn t next/\ w2n hdr<=w2n next/\w2n next<=w2n Yy/\Yb5 t Yc2 Yc1 YG/\Ycz t hdr.
Proof.
intros M Low(Runtime&Arena)At Pool Typed In Nd T E.
destruct(YcVa root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
pose proof Pool as(_&_&_&Hp&_&_&Floor&_);destruct(Runtime s hp At Hp)as(Cap&Lay).
assert(Initial:YcVi s hdr)by(exists hp;repeat first[assumption|split|lia]).
assert(Result:YcVi t hdr).
{ destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- exact(YcVj s t hdr Mem Gl Dom Initial).
- apply(YcVj z t hdr Mem Gl Dom);apply(YcfG en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
destruct Result as(next&Facts);exists ptr,len,next;auto.
Qed.
Theorem YcfJ {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start YcVU s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->evaluate(YcVU,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcfI root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yo;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(YcVZ after last hdr node next ptr len ret(YJ _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QaTb.
Module QaTc.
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
Import QmQ QaP QeT Qp9 QHd.
Import Parameters.
Import Qp9 QmQ Qgn Qf1.
Import QaX QAd QcG QQ QbJ QfB QaT.
Import SourceSemantics.
Import QeT QHd Qd8 QfB QaD Qk1.
Local Opaque guestAst Yi evaluate.
Import QaOF QPO QBh Qdk Qn3 Qaz QaOV Qak.
Import QMc QaTb QaOP QaSr Qp9.
Theorem YcfK {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start(Yh guestFn_node_hash)s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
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
change(Ycz last hdr);apply(YcfJ root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;exact T.
Qed.
Theorem YcfL {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->YcfH root start ->reached root start nonempty_root_hash s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Hlow Runtime At Pool Data In R Out Low Fit T E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycz z hdr).
{ exact(YcfK root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaE copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Ymd u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
pose proof(QeT.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(Yqe after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qk1.globals_check_sound _ YBQ call eq_refl after u None C Copy);reflexivity end.
Qed.
Definition typed_root_handle {F}(s:state 64 F)h:=exists hp root live kinds,Ydo s h hp live kinds/\indexed_node_data s h live kinds/\memory s h=Word root/\YfG live root.
Theorem YcfM {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->YcfH origin start ->reached origin start(Yh guestFn_mpt_root)s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Low Fit T E.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(YcVE s t h dst ret C H Cell O Fit E)as(G&Before).
apply(Yqe s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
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
exact(YcfL origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Low Fit T Run).
Qed.
Theorem YcfN {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->YcfH origin start ->reached origin start index_root_tail s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Low Fit T E.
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
pose proof(YcfM origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaE(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVM(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Ymd released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(Yqe(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End QaTc.
Module QaTd.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QUa QyZ QaSr Qp9 QaP.
Definition indexed_root_fields {F}(s:state 64 F)h:=exists root live kinds,memory s h=Word root/\YfG live root/\holds(Yk8 kinds live)(memory s) /\ indexed_node_data s h live kinds.
Lemma YcfO(left right:word64->Prop)c:YfG left c ->YfG right c ->YfG(fun n=>left n/\right n)c.
Proof. unfold YfG;tauto. Qed.
Theorem join_indexed_root_fields {F}(s:state 64 F)h:Y7E s h ->indexed_root_fields s h ->typed_root_handle s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High& (Root&Sec) &Blocks&Graph&Valid&Paths&Height) (r&nodes&tags&R&Vr&TypedGraph& (Value&Cache&Edges)).
rewrite Root in R;injection R as<-.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yk8 kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDD in*;destruct(kinds n);try exact Logic.I.
- apply YcfO;assumption.
- intros i LT;apply YcfO;auto. }
exists hp,root,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(conj Root(YcfO live nodes root Valid Vr))].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QaTd.
Module QaTe.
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
Import QmQ QaP Qui QaS.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QY Qui QaS QaKt QaKs QaKv QcG QQ QbJ Qaw QfB QaT Qah Qac.
Import SourceSemantics.
Import QfB.
Local Opaque guestAst Yi evaluate.
Import QBh QyZ QnV Q0y QaOV QaKv QMc Qak QaS0 QaOt QUa QaKt Qae Qui Qd6.
Import QaTd QaTc QaTb Qcj QaOW Qai Qgq.
Theorem YcfP {F}(start s t:state 64 F)ret lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start index_root_tail s ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcfH index_root_tail s.
Proof.
intros M Base Prior Saved At E Time;split.
- intros u hp Hit H;destruct(YcVh start u(Yh guestFn_node_rlp)M Base eq_refl(reached_trans _ _ _ _ _ _ At Hit))as((next&Hp&_&Cap) &Lay).
unfold Yn in H;rewrite H in Hp;injection Hp as<-;auto.
- intros u Hit;pose proof(Yw5 _ _ _ _ Hit)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Yma start u(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl(reached_trans _ _ _ _ _ _ At Hit)ltac:(lia)).
Qed.
Definition matched_builder_result {F}(s:state 64 F)hdr lower:=forall h head post,Yn s h ->w2n hdr<=w2n h ->YcHc head h ->YcWC head hdr h ->reached(Yh guestFn_build_mpt_indexed)s Ytb head ->Ya head(strlit "i")(n2w 0) -> (forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) -> (forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->evaluate(Ytb,head)=(None,post) ->lower<=clock post ->indexed_root_fields post h.
Theorem YcfQ input ctxt s0 k s t hdr dst lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->matched_builder_result s hdr lower ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycz t hdr.
Proof.
intros D start At Prior Saved Fill(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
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
apply(YcfN index_root_tail post post final mark hdr dst mark ret(path_mapped _ _ _ _ M Post)Low(YcfP start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybf(strlit "out")Ytb eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybf(strlit "mark")Ytb eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QaTe.
Module QaTf.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSF Qan Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import Qf8 QFQ QaSF.
Lemma YcfR h ptr len:w2n YG<=w2n ptr ->w2n ptr+8<=w2n h ->w2n h<=w2n Yy ->w2n len<=heapEnd ->YmE h ptr len.
Proof.
intros Low Fit Cap Size;split;[exact Size|intro _Pos].
assert(Lane:w2n(byte_align ptr)=w2n ptr/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
change(w2n YG)with 2701132496 in*;change(w2n Yy)with 2952790016 in Cap.
split;[apply Y5l;[change sourceBase with 2701131776;lia|change scratchStart with 2952790016;lia|unfold byte_align;apply aligned_align]|split;lia].
Qed.
Theorem YcfS {F}(s:state 64 F)base h n k:Yccj s base n n(w2n h) ->w2n YG<=w2n base ->w2n h<=w2n Yy ->k<n ->exists ptr len,memory s(Ycci base k)=Word ptr/\memory s(Ycci base k+n2w 8)%w=Word len/\YmE h ptr len.
Proof.
intros Prefix Low Cap In;destruct(Prefix k In)as(ptr&size&Lo&Fit&Range&P&L).
exists ptr,(n2w size);split;[exact P|split;[exact L|apply YcfR;try lia]].
rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QaTf.
Module QaTg.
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
Import QN QT QU Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo QaM QaB Ql4 Qgv QaJ1 Q3t QgJ Qbc QaO QhI QaH.
Definition YcfT(mem:word64->word_lab 64)(arr p len:word64)count:=forall k,k<count ->exists off,w2n off<=w2n len/\mem(arr+n2w(16*k))%w=Word(p+off)%w.
Lemma YcfU {F}(s t:state 64 F)arr p len prev curr j:Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->w2n prev<=w2n curr ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->YcfT(memory s)arr p len j ->evaluate(Ybxw,s)=(None,t) ->YcfT(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold Ybxw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc8p s k ltac:(lia)I)in E.
change(evaluate(Ybxv,s)=(None,t))in E.
destruct(Yc8o s t(strlit "i") "o" "prev" arr k curr prev A I O P Mono E)as(_&Frame).
intros i Lt;destruct(Old i Lt)as(off&B&R);exists off;split;[exact B|rewrite Frame;[exact R|]].
intro Eq;apply(f_equal w2n)in Eq;unfold Ypl in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
Theorem YcfV {F}(s t:state 64 F)arr p len first prev j:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->YcfT(memory s)arr p len j ->evaluate(split_row,s)=(None,t) ->YcfT(memory t)arr p len(j+1) /\exists curr,Ya t(strlit "prev")curr/\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite Yby0 in E.
destruct(YdV _ _ _ _ _ _ E)as(v&last&Read&Body& ->);destruct(Yx1 _ _ _ _ Read)as(curr& ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in*.
assert(O:Ya b(strlit "o")curr)by apply YaT.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yat;congruence).
destruct(Ya1 _ _ _ _ Body)as(u&Check&Next).
destruct(Yc8m b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L) (K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range&Same);subst u.
destruct(Ya1 _ _ _ _ Next)as(z&Maybe&Rest).
pose proof(YcfU b z arr p len prev curr j(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O(K(strlit "prev")_ ltac:(discriminate)Pr) (proj1 Range)Limit ltac:(lia)Old Maybe)as Prior.
assert(Kept:forall key w,QaO.framed key Ybxw=true ->Ya b key w ->Ya z key w)by(intros key w Test V;unfold Ya;rewrite(QaO.Ybf _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya1 _ _ _ _ Rest)as(y&Ptr&Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yvc z(strlit "arr")(strlit "i")arr(n2w j)16(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbS _ _ _ _ _ _ Addr(Y4M z "p" "o" p curr Pz Oz)Ptr)as(_&Written&Frame).
destruct(Ya1 _ _ _ _ Bumps)as(f&Prev&Inc);destruct(YcZ _ _ _ _ Prev)as(pv&V& ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as<-.
destruct(YcZ _ _ _ _ Inc)as(iv&_& ->);split.
- intros k B;change(exists off,w2n off<=w2n len/\memory y(arr+n2w(16*k))%w=Word(p+off)%w).
unfold YgW in Written,Frame;rewrite word_mul_n2w in Written,Frame;replace(j*16)with(16*j)in Written,Frame by lia.
destruct(N.eq_dec k j)as[->|Ne];[exists curr;split;[lia|exact Written]|].
destruct(Prior k ltac:(lia))as(off&Bound&Cell);exists off;split;[exact Bound|rewrite Frame;[exact Cell|]].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
- exists curr;split;[apply Ycw;[discriminate|apply Yat;[discriminate|apply YaT]]|lia].
Qed.
End QaTg.
Module QaTh.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QaO QdB QaTg QaJ3 Q3t QdM.
Theorem YcfW {F} arr p len first n:forall(s t:state 64 F)j prev,code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->YcfT(memory s)arr p len j ->evaluate(While YV4 split_row,s)=(None,t) ->YcfT(memory t)arr p len n/\exists last,Ya t(strlit "prev")last/\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc8s s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as<-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfQ split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(YcfV(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(Sizes&last&Prev&Last).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaO.framed key split_row=true ->Ya s key w ->Ya u key w)by(intros key w Good V;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhZ(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C) (K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit(fun _=>Last)Sizes E).
Qed.
End QaTh.
Module QaTi.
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
Import Qam QN QT QU Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo QaO QaGP QaTh QaTg QaJ4 QaJ1 Q3t Qaz Qa1 Qbc QdM QaM QgJ.
Theorem YcfX {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ybxu,s)=(Some(panSem.Return ret),t) ->ret=Yc8u arr n/\YcfT(memory t)arr p len n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite Yby7 in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(Qaz.YdE(While YV4 split_row)_ _ _ _(fun st fin r X=>YfQ(While YV4 split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
destruct(YcfW arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaT)ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)Loop)as(Sizes&last&Prev&Bound).
assert(Ku:forall key w,QaO.framed key(While YV4 split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcY _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybl _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Yby6 evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|];change(YcfT(memory y)arr p len n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
destruct(Yc8o u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W&Frame).
intros j J;destruct(Sizes j J)as(off&OffBound&Cell);exists off;split;[exact OffBound|rewrite Frame;[exact Cell|]].
intro D;apply(f_equal w2n)in D;unfold Ypl in D;rewrite !Yo in D by lia;lia.
Qed.
End QaTi.
Module QaTj.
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
Import QN QT QU QaD QQ Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import Q5y QaGQ Q3S QaJ6 QaTi QaTg QaJ4 Qae Qbc QaS ProtectedGlobal Qa1 Q3t.
Import ast.
Theorem YcfY {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->evaluate(Ybxl,s)=(Some(panSem.Return ret),t) ->ret=Yc8u hp n/\YcfT(memory t)hp p len n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yac hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yac hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(YcfX b fin hp p len first n ret C(YaT _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer&Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yac hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@YvL F(strlit "heap_ptr")4)Ybxu eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YcfZ {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YbyB,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=Yc8u hp n/\YcfT(memory t)hp p len n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaE(Yc8x YbyB)Ybxh _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YYy s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One Ybxi Ybxj _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaE(Yc8x Ybxj) (Dec(strlit "count")One Yc8y Ybxk)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YYy b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaT.
cbn[Yc8y loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaE(Yc8x Ybxk)Ybxl _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YYy c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(YcfY c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaT)Small Cap Alloc).
Qed.
Theorem Ycfa {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(Ybxg,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=Yc8u arr n/\n<1073741824/\YcfT(memory t)arr p len n/\(0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq YbyA YbyB,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn YbyA s)in E;change YbyA with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YbyB,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YbyB,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(YcfZ s t hp p len ret M H Hi P L Cap E)as(n&Small&Answer&Sizes&Heap).
exists hp,n;auto.
Qed.
End QaTj.
Module Qfh.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import Parameters.
Import Qf8 QaTf QaTj QaJ6 QaJ4 Qae QaS QgJ Q5y.
Definition Ycfb {F}(s:state 64 F)arr h n:=forall j,j<n ->exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr/\memory s(Ypl arr j)=Word len/\YmE h ptr len.
Theorem Ycfc {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n YG<=w2n p ->w2n p+w2n len+8<=w2n hp ->evaluate(Ybxg,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=Yc8u arr n/\n<1073741824/\Ycfb t arr hp n/\ (0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M Hp Cap P L Size Lo Top Run.
destruct(Yc90 s t hp p len ret M Hp Cap P L Size Run)as(arr&n&A&B&Sizes&Loc&Floor).
destruct(Ycfa s t hp p len ret M Hp Cap P L Size Run)as(arr' &n' &A' &B' &Ptrs&_).
rewrite A in A';unfold Yc8u in A';injection A' as X Y;subst arr'.
rewrite !N.mod_small in Y by(change(dimword 64)with 18446744073709551616;lia);subst n'.
exists arr,n;split;[exact A|split;[exact B|split;[|auto]]].
intros j J;destruct(Sizes j J)as(bytes&Bound&Len);destruct(Ptrs j J)as(off&Small&Ptr).
exists(p+off)%w,(n2w bytes);split;[exact Ptr|split;[exact Len|]].
assert(Addr:w2n(p+off)%w=w2n p+w2n off)by(rewrite<-(n2w_w2n off)at 1;apply Yo;pose proof(w2n_lt hp);lia).
apply YcfR;[lia|lia|exact Cap|rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;change(2^32)with 4294967296 in Bound;lia|change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia]].
Qed.
Definition Yod {F}(s:state 64 F)arr h n:=forall j,j<n ->exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr/\memory s(Ypl arr j)=Word len/\(YmE h ptr len/\ len<>n2w 0).
End Qfh.
Module QhJ.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import Qfh QaTf QaSF QgJ Qf8 Qae.
Definition Y5n {F}(s:state 64 F)(h arr:word64)n:=Yn s h/\Ya s(strlit "slice_arr")arr/\Ya s(strlit "n")(n2w n) /\n<=2^32/\ w2n arr+16*n<=w2n h/\Yod s arr h n.
Lemma Ycfd h next ptr len:w2n h<=w2n(next:word64) ->YmE h ptr len ->YmE next ptr len.
Proof. intros G(S&V);split;[exact S|intros Pos;destruct(V Pos)as(D&Low&High);split;[exact D|split;[exact Low|lia]]]. Qed.
Theorem Ycfe {F}(s t:state 64 F)arr h base next n:Yod s arr h n ->w2n arr+16*n<=w2n(base:word64) ->w2n h<=w2n next -> (forall a,w2n a+8<=w2n base ->memory t a=memory s a) ->Yod t arr next n.
Proof.
intros V Room Grow W j I;destruct(V j I)as(ptr&len&P&L&R&Nz);exists ptr,len;unfold Ypl in*.
rewrite !W by(rewrite Yo;pose proof(w2n_lt base);lia);split;[exact P|split;[exact L|exact(conj(Ycfd h next ptr len Grow R)Nz)]].
Qed.
Theorem Ycff {F}(s:state 64 F)base h n:Yccj s base n n(w2n h) ->w2n YG<=w2n base ->w2n h<=w2n Yy ->Yod s base h n.
Proof.
intros P Low Cap j I;destruct(YcfS s base h n j P Low Cap I)as(ptr&len&Ptr&Len&Range).
destruct(P j I)as(buf&bytes&_&_&Bound&_&Length);rewrite Len in Length;injection Length as Eq.
assert(Nz:len<>n2w 0)by(intro Z0;rewrite Z0 in Eq;apply(f_equal w2n)in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Ycci in Ptr,Len;rewrite(N.mul_comm j 16)in Ptr,Len;exists ptr,len;split;[exact Ptr|split;[|exact(conj Range Nz)]].
unfold Ypl;rewrite<-word_add_n2w,WORD_ADD_ASSOC;exact Len.
Qed.
Theorem Ycfg {F}(s head:state 64 F)h arr n:Y5n s h arr n -> (forall key,List.In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) -> (forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->Ya head(strlit "slice_arr")arr/\Ya head(strlit "n")(n2w n) /\Yod head arr h n.
Proof.
intros(Hp&Arr&Count&Bound&Room&V)Keys Old;split;[unfold Ya;rewrite Keys by(cbn;auto);exact Arr|split].
- unfold Ya;rewrite Keys by(cbn;auto);exact Count.
- exact(Ycfe s head arr h h h n V Room(N.le_refl _)Old).
Qed.
End QhJ.
Module QaTk.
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
Import Qae Qad QaO QaSF QaSf QaS4 QUo Qac QhB QaS QbJ QcG QJ QdM Qaz.
Theorem Ycfh {F}(s t:state 64 F)hdr wd n ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->eval s(Ykf(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->exists base top u last,reached Yxx s YM2 u/\ evaluate(YM2,u)=(Some(panSem.Return ret),last) /\ FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")(n2w n) /\Ya u(strlit "wr")wd/\ Yn u top/\w2n hdr<=w2n base/\w2n base+n*16+16<=w2n top/\w2n top<=w2n Yy/\ Yccj u base n n(w2n top) /\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\(Ycz s hdr ->Ycz u hdr).
Proof.
intros M Floor D Count Bound Run.
destruct(YccR s t hdr wd ret M Floor D Run)as(v&base&hp&head&last&Hit&Phase&Val&I&Nn&W&Array&Hp&Low&Room&Cap&Mem&Table).
rewrite Count in Val;injection Val as<-;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
change(evaluate(Seq YccQ YM2,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qaz.YdE YccQ _ head last ret(fun x y v X=>YfQ YccQ eq_refl x y _ X)Phase)as(u&Loop&Tail).
assert(Prefix:Yccj head base n 0(w2n hp))by(intros k K;lia).
destruct(YceD head u base hp 0 n(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)Array I Nn ltac:(lia)Bound Prefix Loop)as(top&Ht&TRange&Filled&Keys&Older).
exists base,top,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "nwd")YccQ eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybf(strlit "wr")YccQ eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[exact Low|split;[lia|split;[lia|split;[exact Filled|]]]]]]].
split;[intros a Fit;rewrite Older by lia;rewrite Mem;reflexivity|].
intro Tab;apply(Yqe head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
Theorem Ycfi {F}(s t:state 64 F)hdr wd n ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->eval s(Ykf(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->exists base top u last,reached Yxx s YM2 u/\ evaluate(YM2,u)=(Some(panSem.Return ret),last) /\ FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")(n2w n) /\Ya u(strlit "wr")wd/\ Yn u top/\w2n hdr<=w2n base/\w2n base+n*16+16<=w2n top/\w2n top<=w2n Yy/\ Yccj u base n n(w2n top) /\(Ycz s hdr ->Ycz u hdr).
Proof.
intros M Floor W N B Run;destruct(Ycfh s t hdr wd n ret M Floor W N B Run)as(base&top&u&last&Hit&Phase&Arr&Num&Out&Hp&Lo&Room&Cap&Prefix&_&Table).
exists base,top,u,last;repeat first[assumption|split].
Qed.
End QaTk.
Module QaTl.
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
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QY QaS QcG QQ QbJ QaT Qah Qac.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qdk Qaz Qai Qak QaS1 QhB Qgq Qh4 QhG QaTe QhJ QaTk.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y5n entry mark arr n ->(0<n ->YxY start hdr arr) ->matched_builder_result entry hdr lower.
Theorem Ycfj input ctxt s0 k s t hdr wd(n:N)ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yxx s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->eval s(Ykf(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_builder_results start hdr lower ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yxx s YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\Ycz u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved Build E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycfi s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)as(base&top&b&last&Hit&Phase&Arr&Nn&Wb&Hp&Before&Range&Limit&Prefix&Table).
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
eapply(YcfQ input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(Build entry top base n Enter Fields(fun _=>or_introl Before))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaTl.
Module Qiw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QZ QaT.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qaz QhY QhB Qgq Qc8 QZ Qec.
Lemma Ycfk {F}(pre last:state 64 F)pl arr n ret:Ya pre(strlit "pl")pl ->memory pre(pl+n2w 32)%w=Word arr ->memory pre(pl+n2w 40)%w=Word(n2w n) ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->eval pre(Ykf(strlit "pl")32)=Some(ValWord arr) /\eval pre(Ykf(strlit "pl")40)=Some(ValWord(n2w n)).
Proof.
intros Pl Arr Count E;rewrite index_transactions_call in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl E)as(b&Call&_)end.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&v&mid&Args&_).
change(extra.OPT_MMAP(eval pre)[Ykf(strlit "pl")32;Ykf(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Ykf(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Ykf(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yhi _ _ _ X)as(wx& ->);destruct(Yhi _ _ _ Y)as(wy& ->).
destruct(YMu _ _ _ _ X)as(px&Px&Ax);destruct(YMu _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yj in Ax,Ay;rewrite Arr in Ax;rewrite Count in Ay;injection Ax as<-;injection Ay as<-;auto.
Qed.
End Qiw.
Module QaTm.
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
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QQ QbJ QaY QaT Qah.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qdk Qaz Qai Qak Qae QaS1 QhY QhB Qgq QhG QaTl QaTe QhJ Qfh.
Theorem Ycfl input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaK(w2n hdr)(globals pre) ->Ycz pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->Yn pre mark ->eval pre(Ykf(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykf(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->YxY start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_builder_results start hdr lower ->lower<=clock last ->exists b,reached indexed_transactions pre Yxx b/\ evaluate(Yxx,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaK(w2n hdr)(globals b) /\Ycz b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved Build EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)Yxx pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre Yxx b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yh8 _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(YccD pre b YcUh(w2n hdr)C Floor Call)|]]]].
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
exact(YcfQ input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(Build entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QaTm.
Module QaTn.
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
Import QaZ QaO QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ QY QaKs Qw2 QaKv.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdM QaOt QaPK Qai.
Import QhG Qaw Qah Qae QaN QaTd QhJ QaTl Qfh QaS0 QaKs QyZ QcZ.
Definition descriptor_row_results {F}(start:state 64 F)hdr lower:=forall row t h arr n i,reached QG.entry_call start Yhf row ->YcWC row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yod row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhf,row)=(None,t) ->lower<=clock t ->indexed_root_fields t h/\Yod t arr h n.
Lemma empty_index_root_fields {F}(s:state 64 F)h:YcHc s h ->indexed_root_fields s h.
Proof.
intros(_&_&_&_&_&_&_&_&_&Root&_);exists(n2w 0),(fun _:word64=>False),(fun _:word64=>leaf_block).
split;[exact Root|split;[left;reflexivity|split;[intros n[]|split;[intros n off[]|split;intros n[]]]]].
Qed.
Theorem descriptor_rows_build input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_row_results start hdr lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved RowResult entry mark arr n Enter Call Order h head t Hp Low Owned Inv Loc I0 Keys Old Loop End.
pose proof Call as(H&_&_&Bound&Room&_);unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
destruct(Ycfg entry head mark arr n Call Keys Old)as(Arr&Count&V).
pose proof(reached_trans _ _ _ _ _ _ Enter Loc)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YccA start mark hdr lower M(Yab _ _ _ D)Low Prior Saved)as Writes.
assert(All:forall fuel s,clock s=fuel ->reached Ytb head Ytb s ->YcWC s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->evaluate(Ytb,s)=(None,t) ->indexed_root_fields t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhf,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhf,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yhf eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YceL input ctxt s0 k(dec_clock s)hdr arr D M(Yab _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct Tree as(Graph&Tab&Hm);pose proof(YcWs input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhf eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhf eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv(empty_index_root_fields head mark Owned)Arr Count V Loop).
Qed.
End QaTn.
Module QaTo.
Import Base.
Import words.
Import panSem.
Import Qf8 QgJ.
Open Scope N_scope.
Class DescriptorPairCheck:= { accept_pair:word 64 ->word 64 ->word 64 ->Prop }.
Definition Ycfm:DescriptorPairCheck:= {|accept_pair:=fun h ptr len=>YmE h ptr len/\ len<>n2w 0|}.
Definition Yg5 `{check:DescriptorPairCheck} {F}
(s:state 64 F) (arr h:word 64) (n:N) :=forall j,j<n ->exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr/\ memory s(Ypl arr j) =Word len/\ @accept_pair check h ptr len.
End QaTo.
Module QaTp.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo.
Import Qfh Qf8 QaKv QJ Qtu Qa6Q Qw2 QhI QgJ.
Definition Ycfn:exp 64:=Op asm.Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma Ycfo {F}(s:state 64 F)e a w v:eval s e=Some(ValWord a) ->memory s a=Word w ->eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A Cell;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;intros[= <-];reflexivity|discriminate].
Qed.
Theorem Ycfp {F}(s:state 64 F)arr h n j ls rt:code s=Yi ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")(n2w j) ->Yod s arr h n ->j<n ->QJ.entry_call s(strlit "mpt_set")YcHj setter_body ls rt ->exists ptr len,Ya(set_locals ls(dec_clock s))(strlit "vptr")ptr/\Ya(set_locals ls(dec_clock s))(strlit "vlen")len/\(YmE h ptr len/\len<>n2w 0).
Proof.
intros C Arr I V J(vs&Args&Look&_);destruct(V j J)as(ptr&len&P&L&Range).
assert(Pa:eval s Yamt=Some(ValWord(arr+n2w(16*j))%w)).
{ unfold Yamt;rewrite(Yvc s _ _ arr(n2w j)16 Arr I);unfold YgW;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s Ycfn=Some(ValWord(Ypl arr j))).
{ cbn[Ycfn eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Ypl arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Ypl;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");panLang.Load One Yamt;panLang.Load One Ycfn]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "m"))),(eval s(Var Global(strlit "mpt_key_scratch"))),(eval s(Var Local(strlit "klen")));try discriminate Args.
destruct(eval s(panLang.Load One Yamt))as[pointerValue|]eqn:Pr;[|discriminate];destruct(eval s(panLang.Load One Ycfn))as[lengthValue|]eqn:Le;[|discriminate].
pose proof(Ycfo s _ _ _ _ Pa P Pr)as ->;pose proof(Ycfo s _ _ _ _ La L Le)as ->;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb1a in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate].
exists ptr,len;split;[|split;[|exact Range]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaTp.
Module QaTq.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QaTd QaSo Qf8 QaSs QyZ QaL1 QaP Qqd.
Theorem frame_high_root_fields {F}(s t:state 64 F)h:typed_root_handle s h ->(forall a,w2n h<=w2n a ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&_&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)W.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Yk8 kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YceP _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkH(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QaTq.
Module QaTr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qw2 QD8 QaKv QcG QbJ QfB QZ QaT.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):Ycz s hp ->w2n hp<=w2n next ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycz t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as<-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yi evaluate.
Import QaTq QaTd Qfh QaTc Qf8 QgJ.
Theorem indexed_row_descriptor_frame {F}(row st:state 64 F)h arr dst i n:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord dst) ->w2n dst+16<=w2n arr ->w2n arr+16*n<=w2n h ->Yod row arr h n ->typed_root_handle row h ->follows_route[binding_tail;seq_first]Yhf row indexed_set_call st ->indexed_root_fields st h/\Yod st arr h n/\globals st=globals row.
Proof.
intros C Ix Key Low Room V Graph(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z dst i val C D0 W ltac:(pose proof(w2n_lt arr);lia)Run)as(width&Limit&_&G&Mem).
assert(Older:forall a,w2n arr<=w2n a ->memory z a=memory row a)by(intros;apply Mem;right;lia).
split;[apply(frame_high_root_fields row _ h Graph);intros;apply Older;lia|].
split;[|exact G].
intros j J;destruct(V j J)as(ptr&len&P&L&R);exists ptr,len.
change(memory z(arr+n2w(16*j))%w=Word ptr/\memory z(Ypl arr j)=Word len/\(YmE h ptr len/\len<>n2w 0)).
unfold Ypl in*;rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QaTr.
Module QaTs.
Import QaTo.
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
Import QmQ Qtu QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu Qw2 QaKv QaOf QaOe QcG Qah QG Qaw QaKm.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdk Qaz Qa6Q Qak QaOp QaOd QaKx QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaTn QaTp QaTr QaTd Qf8 QaTc QaOo QaOe.
Definition tracked_descriptor_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:=forall s t h hdr arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->YcW9 s ->Ycz s hdr ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->indexed_root_fields t h/\Yg5 t arr h n.
Definition descriptor_setter_effect {F} := @tracked_descriptor_setter_effect Ycfm F.
Theorem descriptor_rows_via_setter input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in descriptor_setter_effect start lower ->descriptor_row_results start hdr lower.
Proof.
intros D start Effect row t h arr n i Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values(key&Key&Safe)Run Time.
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
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycfp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVt st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h hdr arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Low Ord Order T Call Time).
Qed.
End QaTs.
Module QaTt.
Import QaTo.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTd QaSr QaSo Qf8 QaSs QyZ QaL1 QaP Qqd QPO Qp9 QWU QgJ.
Definition typed_returned_node {F}(s:state 64 F)h r:=exists hp live kinds,Ydo s h hp live kinds/\indexed_node_data s h live kinds/\YfG live r.
Theorem tracked_publish_typed_indexed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcHw,s)=(Some(panSem.Return ret),t) ->indexed_root_fields t h/\Yg5 t arr h n.
Proof.
intros Hm Root(hp&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &In)Desc Size Run.
destruct(YcHx s t h root ret Hm Root Run)as(_&_&Mem).
assert(New:memory t h=Word root)by(rewrite Mem;destruct(decide _);congruence).
assert(Other:forall a,a<>h ->memory t a=memory s a)by(intros;rewrite Mem;destruct(decide _);congruence).
split.
2:{ intros j J;destruct(Desc j J)as(ptr&len&P&L&Range);exists ptr,len;unfold Ypl in*.
rewrite !Other;try assumption;try tauto;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(W:forall a,w2n h+16<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Other;intro Eq;subst;lia).
clear Desc Size n.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[exact New|split;[exact In|split;[exact(holds_local(Yk8 kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YceP _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkH(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QaTt.
Module QaTu.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QaTd QaSo Qf8 QaSs QyZ QaL1 QaP Qqd Qae.
Theorem frame_window_root_fields {F}(s t:state 64 F)h base:typed_root_handle s h ->Yn s base ->(forall a,w2n h<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)Hb W;unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Yk8 kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YceP _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkH(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QaTu.
Module QaTv.
Import QaTo.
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
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QI5 QO0 QO5 Qan QaP Qf7 Qaa QHd.
Import Parameters.
Import Quf QmQ Qf1.
Import QaX QAd QbJ Qtu QD9 Quf QyZ.
Import alignment.
Local Opaque guestAst.
Import QaTu QaTc QaTd QgJ Qae.
Theorem Ycfq {F}(start st before:state 64 F)handle hp out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->Yn st hp ->FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->child_run setter_body st YPN before ->forall a,YgG out<=w2n a ->w2n a+8<=w2n hp ->memory before a=memory st a.
Proof.
intros M B Site Hm Hp Out Edge;unfold Yn in Hp.
destruct(YcEf start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcF0 start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcF3 entry z hp n val Yc2 Yc1 YG out)as Transfer.
assert(Window:forall a,YgG out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=Yi6 a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x ->;exact Hi).
assert(Safe:YyR frame Yc2 Yc1 out).
{ apply YcFX;intros x ->;lia. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
exact Window.
Qed.
Theorem tracked_setter_binding_fields `{pair_check:DescriptorPairCheck} {F}(start st before:state 64 F)h arr n out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")h ->typed_root_handle st h ->Yg5 st arr h n ->FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgG out<=w2n arr ->w2n arr+16*n<=w2n h ->child_run setter_body st YPN before ->indexed_root_fields before h/\Yg5 before arr h n.
Proof.
intros M Base At H Typed V Out Low Size Edge.
destruct Typed as(hp&root&live&kinds&Pool&Data&R&I).
pose proof Pool as(_&_&_&Hp&_&_&Room&_).
pose proof(Ycfq start st before h hp out M Base At H Hp Out Edge)as W.
split.
- apply(frame_window_root_fields st before h hp);[exists hp,root,live,kinds;auto|exact Hp|intros;apply W;lia].
- intros j J;destruct(V j J)as(ptr&len&P&L&Range);exists ptr,len;unfold Ypl in*.
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);auto.
Qed.
End QaTv.
Module QaTw.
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
Import QT QN Qae QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QlJ Qc4 QaS ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import Qj3 Qlq Qas QxO Qbo QG QdV QI5 Qan QO0 Qfm QDe Qdd Qbq.
Lemma Ycfr {F}(c d:state 64 F)low:mapped c ->YaK low(globals c) ->evaluate(mpt_ssz_start,c)=(None,d) ->YaK low(globals d).
Proof.
intros M A E;apply(Yql _(Ytj low)_(YDk _(Ytj low)YbVZ(strlit "ssz_init") (YbVa low))mpt_ssz_start ltac:(vm_compute;reflexivity)c d None M A E Logic.I).
Qed.
Theorem Ycfs {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached QG.entry_call start p u ->forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n YG<=w2n out.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcEz Ygu _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(YcEz Yne _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcEz YnI _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcEz mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcEz YDX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YzW ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvQ _ YJD ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcEv d e hp(proj1 Md)Ptr Hi Mpt)as(out&Order&Stable).
destruct(Stable setter_site(proj2 setter_scratch_checks)p u T5 Mark)as(Val&Span).
intros actual Eq;rewrite Val in Eq;injection Eq as<-.
destruct(Ycfr c d _ Mc(Ybwq entry a b c M0 Base Mem Sha Sponge)SSZ)as(cur&Cursor&Bound&_).
unfold Yn in Ptr;rewrite Ptr in Cursor;injection Cursor as<-;lia.
Qed.
End QaTw.
Module QaTx.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QyZ QaSr Qp9 QaP QaTd QaTt Q6A.
Definition returned_node_fields {F}(s:state 64 F)h root:=exists nodes tags,YfG nodes root/\holds(Yk8 tags nodes)(memory s) /\indexed_node_data s h nodes tags.
Lemma null_returned_node_fields {F}(s:state 64 F)h:returned_node_fields s h(n2w 0).
Proof.
exists(fun _:word64=>False),(fun _:word64=>leaf_block);split;[left;reflexivity|].
split;[intros n[]|split;[intros n off[]|split;intros n[]]].
Qed.
Theorem join_returned_node_fields {F}(s:state 64 F)h root:path_returned_root s h root ->returned_node_fields s h root ->typed_returned_node s h root.
Proof.
intros(hp&out&dst&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High&Sec&Blocks&Graph&Valid&Paths&Height) (nodes&tags&Vr&TypedGraph& (Value&Cache&Edges)).
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yk8 kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDD in*;destruct(kinds n);try exact Logic.I.
- apply YcfO;assumption.
- intros i LT;apply YcfO;auto. }
exists hp,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(YcfO live nodes root Valid Vr)].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QaTx.
Module QaTy.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import SourceSemantics Parameters.
Import QaSs Qf8 QyZ QaP.
Definition Ycft h kind(m:Yxe)(node:word64):=forall off,YTk kind=Some off ->ordinaryDomain(node+n2w off)%w/\ordinaryDomain(node+n2w(off+8))%w/\ YmE h(theWord(m(node+n2w off)%w))(theWord(m(node+n2w(off+8))%w)).
Lemma Ycfu h base live kinds kind before after:Yjl(w2n base)live kinds ->holds(YR2 h kinds live)before -> (forall a,w2n a+8<=w2n base ->after a=before a) ->Ycft h kind after base ->holds(YR2 h(Yf4 kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Blocks V Keep New.
assert(V':holds(YR2 h kinds live)after).
{ eapply(holds_local _ before after);[|exact V];intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&In& -> &Limit&_).
pose proof(proj1 Blocks n In);pose proof(w2n_lt base);apply Keep;rewrite Yo;lia. }
intros n off[In| ->]Kind.
- assert(D:n<>base)by(intro Eq;subst n;pose proof(proj1 Blocks base In);destruct(kinds base);cbn[YcX]in*;lia).
unfold Yf4 in Kind;destruct(decide _)in Kind;[contradiction|];exact(V' n off In Kind).
- unfold Yf4 in Kind;destruct(decide _)in Kind;[exact(New off Kind)|contradiction].
Qed.
Lemma Ycfv h:YmE h(n2w 0)(n2w 0).
Proof. split;[vm_compute;discriminate|discriminate]. Qed.
End QaTy.
Module QaTz.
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
Import QN QT QU QQ Qbb Qax Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import QaTy Qf8 QyZ QaKR QaP Qae QdA QFQ.
Theorem Ycfw {F}(s t:state 64 F)h hp live kinds ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjl(w2n hp)live kinds ->holds(YR2 h kinds live)(memory s) ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\holds(YR2 h(Yf4 kinds hp branch_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H(Lo&Cap)Al Blocks V Run.
destruct(YaGo s t hp ret(proj1 M)H Cap Al Run)as(R&Room&Fit&G&Keep).
destruct(YcDb s t hp ret(proj1 M)H Cap Al Run)as(_&Zero).
split;[exact R|apply(Ycfu h hp live kinds branch_block(memory s)(memory t)Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;injection Eq as<-;change(ordinaryDomain(hp+n2w 160)%w/\ordinaryDomain(hp+n2w 168)%w/\ YmE h(theWord(memory t(hp+n2w 160)%w))(theWord(memory t(hp+n2w 168)%w))).
assert(D:forall j,0<j<22 ->ordinaryDomain(hp+n2w(8*j))%w).
{ intros j J;change(w2n Yy)with 2952790016 in Fit;assert(P:w2n(hp+n2w(8*j))%w=w2n hp+8*j)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply Y5l;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;change((w2n hp+8*j)mod 8=0);lia]. }
split;[exact(D 20 ltac:(lia))|split;[exact(D 21 ltac:(lia))|]].
change(160)with(8*20);change(168)with(8*21);rewrite(Zero 20 ltac:(lia)),(Zero 21 ltac:(lia));apply Ycfv.
Qed.
Theorem Ycfx {F}(s t:state 64 F)h hp live kinds nib len child ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yjl(w2n hp)live kinds ->holds(YR2 h kinds live)(memory s) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\holds(YR2 h(Yf4 kinds hp extension_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H Cap Blocks V Ni Nl Ch Run.
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAR s t hp ret(proj1 M)H Cap Sc Run)as(R&Room&Fit&G&Keep).
split;[exact R|apply(Ycfu h hp live kinds extension_block(memory s)(memory t)Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;discriminate Eq.
Qed.
End QaTz.
Module QaU0.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import QaSr QaSo Qf8 QyZ QaP QwY Qqd Qae QFQ QdA QaTz QaKR.
Import Parameters SourceSemantics.
Import alignment.
Lemma fresh_cache_domain(hp:word 64):sourceBase<=w2n hp ->w2n hp+24<=w2n Yy ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w.
Proof.
intros Lo Cap Al;change(w2n Yy)with 2952790016 in Cap.
assert(P:w2n(hp+n2w 16)%w=w2n hp+16)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply Y5l;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;change((w2n hp+16)mod 8=0);lia].
Qed.
Theorem fresh_indexed_node_data {F}(s t:state 64 F)h hp live kinds k:Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->holds(YR2 h(Yf4 kinds hp k)(fun x=>live x \/x=hp))(memory t) ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w ->w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd -> (match k with hashed_block=>False|leaf_block=>True|extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->YkV(memory t)hp i<>hp end) ->indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp k).
Proof.
intros Blocks(_&Cache&Edges)W V Al D Len Fresh;split;[exact V|].
assert(Old:forall n,live n ->Yf4 kinds hp k n=kinds n).
{ intros n I;unfold Yf4;destruct(decide _)as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkH(kinds hp));lia|reflexivity]. }
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);apply W;rewrite Yo;pose proof(w2n_lt hp);lia. }
split.
- intros n[I| ->];[|auto]. destruct(Cache n I)as(A&Dom&Bound).
rewrite Fit;[auto|exact I|pose proof(YkH(kinds n));lia].
- intros n[I| ->];[|unfold Yf4;destruct(decide _);congruence].
rewrite Old by exact I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite Fit;[exact Edges|exact I|rewrite K;cbn;lia].
+intros i B;unfold YkV,QwY.slot_address;rewrite Fit;[exact(Edges i B)|exact I|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem fresh_indexed_branch_data {F}(s t:state 64 F)h hp live kinds ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp branch_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Run.
destruct(Ycfw s t h hp live kinds ret M H(conj Lo Cap)Al Blocks(proj1 Data)Run)as(R&V).
destruct(YaGo s t hp ret(proj1 M)H Cap Al Run)as(_&Room&Fit&_&Keep).
destruct(YcDb s t hp ret(proj1 M)H Cap Al Run)as(_&Zero).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds branch_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- change 16 with(8*2);rewrite(Zero 2 ltac:(lia));vm_compute;discriminate.
- intros i B;unfold YkV,QwY.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite(Zero(4+i)ltac:(lia)).
change(n2w 0<>hp);intro Eq;subst hp;change(w2n(n2w 0:word64))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
End QaU0.
Module QaU1.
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
Import QN QT QU QQ Qbb Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import QaTy Qf8 QyZ QaKK QaP Qae.
Lemma Ycfy {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 48)%w=Word ptr/\memory t(hp+n2w 56)%w=Word len.
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcDO entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
split;assumption.
Qed.
Theorem Ycfz {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n h<=w2n hp ->Yjl(w2n hp)live kinds ->holds(YR2 h kinds live)(memory s) ->YmE h ptr len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\holds(YR2 h(Yf4 kinds hp leaf_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H Cap Floor Blocks V Range Nib Nlen Ptr Len Run.
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Y3C s t hp ret(proj1 M)H Cap Sc Run)as(R&Fit&Bound&G&Keep).
destruct(Ycfy s t hp nib nlen ptr len ret(proj1 M)H Nib Nlen Ptr Len Run)as(P&L).
destruct(YcDP s t hp nib nlen ptr len ret M H Cap Nib Nlen Ptr Len(proj1 Range)ltac:(intro Pos;destruct(proj2 Range Pos)as(D&_&End);rewrite(proj2 M);split;[exact D|lia])Run)as(_&v&n&f&_&_&_&_&Pd&Ld&_).
split;[exact R|apply(Ycfu h hp live kinds leaf_block(memory s)(memory t)Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;injection Eq as<-;change(ordinaryDomain(hp+n2w 48)%w/\ordinaryDomain(hp+n2w 56)%w/\ YmE h(theWord(memory t(hp+n2w 48)%w))(theWord(memory t(hp+n2w 56)%w))).
rewrite P,L;rewrite(proj2(YI _ _ _ _ Run M))in Pd,Ld;auto.
Qed.
End QaU1.
Module QaU2.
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
Import Qao Qbb QaZ Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaN Qva QaKK Q2X Qad Qae.
Lemma leaf_tail_cache {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAP guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcDN ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKV(strlit "nd")YcDN s t base ret Base V Run)as W.
unfold Ya in*.
match goal with|-memory t ?a=_=>specialize(W a);cbn[YcDN YbKT field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem Ycg0 {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yi ->Yn s hp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C H Ni0 Nl0 P0 L0 Run;unfold Yn in H.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&Ptr&Len);exact(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl Ptr Len Tail).
Qed.
Lemma Ycg1 {F} (s t:state 64 F)base nib nlen child ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(YaAP guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t(base+n2w 16)%w=panSem.Word(n2w 0) /\memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)YcFD ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKV(strlit "nd")YcFD s t base ret Base V Run)as W.
unfold Ya in*.
split;match goal with|-memory t ?a=_=>specialize(W a);cbn[YcFD YbKT field_value]in W;rewrite Nib,Nlen,Ch in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem Ycg2 {F}(s t:state 64 F)hp nib nlen child ret:code s=Yi ->Yn s hp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C H Ni0 Nl0 Ch0 Run;unfold Yn in H.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 56)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&Child);exact(Ycg1 entry u hp nib nlen child ret Nd Ni Nl Child Tail).
Qed.
End QaU2.
Module QaU3.
Import QaTo.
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
Import QN QT QU QQ Qbb Qax Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIo.
Import QaSr Qf8 QyZ QaP Qae QaTz.
Import Parameters SourceSemantics.
Import alignment.
Import QaU0 QaU1 QaU2 Qf8 QgJ.
Lemma Ycg3 `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp arr n size ret:Y3l s t hp size ret ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->w2n h<=w2n hp ->Yg5 t arr h n.
Proof.
intros(_&_&_&_&Keep)V Fit Low j J;destruct(V j J)as(ptr&len&P&L&R);exists ptr,len;unfold Ypl in*.
rewrite !Keep by(left;rewrite Yo;pose proof(w2n_lt hp);lia);auto.
Qed.
Theorem fresh_indexed_leaf_data {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->w2n h<=w2n hp ->Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds ->YmE h ptr len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block).
Proof.
intros M H(Lo&Cap)Al Low Blocks Data Range Ni Nl P L Run.
destruct(Ycfz s t h hp live kinds nib nlen ptr len ret M H Cap Low Blocks(proj1 Data)Range Ni Nl P L Run)as(R&V).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Y3C s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
pose proof(Ycg0 s t hp nib nlen ptr len ret(proj1 M)H Ni Nl P L Run)as Z.
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds leaf_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- exact Logic.I.
Qed.
Theorem fresh_indexed_extension_data {F}(s t:state 64 F)h hp live kinds nib nlen child ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds ->child<>hp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp extension_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Old Ni Nl Ch Run.
destruct(Ycfx s t h hp live kinds nib nlen child ret M H Cap Blocks(proj1 Data)Ni Nl Ch Run)as(R&V).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAR s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
destruct(Ycg2 s t hp nib nlen child ret(proj1 M)H Ni Nl Ch Run)as(Z&Edge).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds extension_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- rewrite Edge;exact Old.
Qed.
End QaU3.
Module QaU4.
Import QaTo.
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
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt Qax QyZ QaLx QaLz QaTx QaU3 Qf8 QaSr QaTt Q2z Qac.
Local Opaque guestAst evaluate Yi.
Theorem tracked_typed_path_leaf_result `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h nib nlen ptr len ret arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YcK0 s h nib nlen ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B At Buf Ni Nl Ptr Len Range Descs Room Run.
destruct(YcK6 start s t h nib nlen ptr len ret M B At Buf Ni Nl Ptr Len Run)as(r&R&Struct).
destruct(YMy start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&H&Low&Cap&Al).
destruct Buf as(hp0&out&dst&old&sec&live&kinds& (P&_&_&Head&_) &_);rewrite H in P;injection P as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(empty:=fun _:word64=>False);set(tags:=fun _:word64=>leaf_block).
assert(Blocks:Yjl(w2n hp)empty tags)by(split;[intros n[]|intros a b[]]).
assert(Data:indexed_node_data s h empty tags)by(split;[intros n off[]|split;intros n[]]).
destruct(fresh_indexed_leaf_data s t h hp empty tags nib nlen ptr len ret Ms H(conj Low Cap)Al ltac:(lia)Blocks Data Range Ni Nl Ptr Len Run)as(R' &More).
rewrite R in R';injection R' as<-.
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C s t r ret(proj1 Ms)H Cap Sc Run)as Fresh.
exists r;split;[exact R|split;[apply(join_returned_node_fields t h r Struct)|exact(Ycg3 s t h r arr count 64 ret Fresh Descs Room ltac:(lia))]].
exists(fun x=>empty x \/x=r),(Yf4 tags r leaf_block);split;[right;right;reflexivity|split;[|exact More]].
intros x[[]| ->];unfold Yf4;destruct(decide(r=r))as[_|No];[|congruence].
split;[|exact Logic.I].
rewrite(YcHy s t r nib nlen ptr len ret(proj1 Ms)H Ni Nl Ptr Len Run);reflexivity.
Qed.
End QaU4.
Module QaU5.
Import QaTo.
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
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QRu Qf1 QaLx.
Import asm.
Import QaU4 QaM0 QaTt Qf8.
Theorem tracked_assigning_typed_path_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h dst vp vl arr n:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8)s ->YcK7 s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8,s)=(None,t) ->exists r,Ya t dst r/\typed_returned_node t h r/\Yg5 t arr h n.
Proof.
intros M B Site(key&len&level&K&L&Lv&Bound&Buffer)P0 L0 Range V Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
unfold YcK8 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite P0,L0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord vp;ValWord vl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Pt:Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vl)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
pose proof(YcK2 s h key len(w2n level)Buffer Bound)as Suffix;rewrite n2w_w2n in Suffix.
rewrite<-(word_sub_w2n len level)in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(tracked_typed_path_leaf_result start entry z h(key+level)%w(len-level)%w vp vl v arr n M B At Suffix(proj1 Ni) (proj2 Ni) (proj1 Pt) (proj2 Pt)Range V Room Leaf)as(r& -> &Ready).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End QaU5.
Module QaU6.
Import QaTo.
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
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB QaO Qf1.
Import QaX QAd QaM QbJ Qf1 QaFd Qa6G Qgn QmA Qmu QdP Qnt QbB Qaj QcY QaM0 QaM1 QaU5 QaTx QaTt QaSr Qf8.
Lemma returned_field_snapshot {F}(s:state 64 F)h r:typed_returned_node s h r ->returned_node_fields s h r.
Proof.
intros(hp&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&G&_) &Data&Ch).
exists live,kinds;auto.
Qed.
Lemma returned_fields_memory {F}(s t:state 64 F)h r:memory t=memory s ->returned_node_fields s h r ->returned_node_fields t h r.
Proof.
intros W(nodes&tags&Child&Graph&V&Cache&E);exists nodes,tags;split;[exact Child|split;[rewrite W;exact Graph|]].
split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold YceN in*;rewrite W;exact E]].
Qed.
Definition Ycg4 `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h arr count:=exists ptr len,Ya s(strlit "vptr")ptr/\Ya s(strlit "vlen")len/\YmE h ptr len/\Yg5 s arr h count/\w2n arr+16*count<=w2n h.
Lemma Ycg5 `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h arr count k v:k<>strlit "vptr" ->k<>strlit "vlen" ->Ycg4 s h arr count ->Ycg4(set_var k v s)h arr count.
Proof. intros P L(ptr&len&A&B&R);exists ptr,len;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;tauto. Qed.
Definition tracked_typed_null_row_result `{pair_check:DescriptorPairCheck} {F}(t:state 64 F)h arr count:=exists r,Ya t(strlit "result")r/\(returned_node_fields t h r/\Yg5 t arr h count) /\inactive(strlit "go")t.
Lemma tracked_typed_null_relink `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h arr count r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r -> (returned_node_fields s h r/\Yg5 s arr h count) ->inactive(strlit "go")s ->evaluate(YT2,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya1 _ _ _ _ E)as(u&Write&Rotate).
unfold Y4G in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrb _ _ _ _ G)in Write;rewrite(YMc _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(Ygj no_reads(@YhD F)Y6h eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybf(strlit "result")Y6h eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split.
{ destruct Ready as(Fields&V);split;[exact(returned_fields_memory en t h r(f_equal fst Obs)Fields)|].
unfold Yg5 in*;assert(W:memory t=memory en)by exact(f_equal fst Obs);rewrite W;exact V. }
unfold inactive,Ya;rewrite(Ybf(strlit "go")Y6h eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition tracked_typed_null_row_step `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YcK7 s h ->Ycg4 s h arr count ->evaluate(p,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Lemma tracked_typed_null_row_decl `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "vptr" ->k<>strlit "vlen" ->tracked_typed_null_row_step start h arr count p ->tracked_typed_null_row_step start h arr count(Dec k sh e p).
Proof.
intros N S G R K L V A B Next s t At Node Slot Own Source E;destruct(YvJ _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (YcKA _ _ _ v K L V Own) (Ycg5 _ _ _ _ _ v A B Source)Run)as(r&Res&Ready&Off).
exists r;split;[now apply Ycw|split;[exact Ready|apply Ycw;assumption]].
Qed.
Theorem tracked_typed_null_indexed_row `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->tracked_typed_null_row_step start h arr count Ydw.
Proof.
intros M B;unfold Ydw,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply tracked_typed_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own Source E;destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
assert(Ref:YcK7 en h)by(eapply YcKA;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ycg4 en h arr count)by(unfold en;apply Ycg5;[discriminate|discriminate|exact Source]).
destruct Src as(ptr&len&Ptr&Len&Good&V&Room).
destruct(tracked_assigning_typed_path_leaf start en last h(strlit "r")ptr len arr count M B Leaf Ref Ptr Len Good V Room Choice)as(r&R&Typed&Vlast).
pose proof(conj(returned_field_snapshot last h r Typed)Vlast)as Ready.
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(tracked_typed_null_relink last t h arr count r);[rewrite Code;exact(YJ _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaU6.
Module QaU7.
Import QaTo.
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
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP Qnt Qa6R QdM Qa1 QfB QaM0 QaM1 QaU6 QaTx.
Lemma tracked_one_typed_insertion_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YcK7 s h ->Ycg4 s h arr count ->evaluate(While Yev Ydw,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Own Source E;assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_null_indexed_row start h arr count M B(dec_clock s)u Site Nd Slot Own Source Row)as(r&R&Ready&Off).
assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_empty_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YcK7 s h ->Ycg4 s h arr count ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At Nd Own Source Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:YcK7 entry h)by(unfold entry;apply YcKA;[discriminate|discriminate|discriminate|];apply YcKA;[discriminate|discriminate|discriminate|];apply YcKA;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ycg4 entry h arr count)by(unfold entry;repeat(apply Ycg5;[discriminate|discriminate|]);exact Source).
destruct(tracked_one_typed_insertion_row start entry u h arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Buf Src Loop)as(r&R&Ready&Off).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaU7.
Module QaU8.
Import QaTo.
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
Import QQ.
Import lemmas.
Import QmQ Qm5.
Import Parameters.
Import QmQ Qtu Qm5 QaP.
Import Parameters.
Import Qm5 QmQ Qf1.
Import QaX QAd QbJ Qtu QRu Qf1 QdP QZe QaL0.
Import QaLs QaLx QaM0 QaLv QaM4 QaU7 QaU6 QaTx QaTt.
Lemma tracked_typed_empty_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YKC s h ->Ycg4 s h arr count ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own(vp&vl&P&L&Good&V&Room)E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcK1 s h Own)as(key&len&Pair&Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P,L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:YcK7 entry h).
{ exists key,len,(n2w 0);unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
assert(Src:Ycg4 entry h arr count).
{ exists vp,vl;split;[|split;[|exact(conj Good(conj V Room))]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(tracked_typed_empty_insertion start entry z h arr count v M B Visit N Key Src Run)as(r& -> &Fields&Keep).
exists r;split;[|split;[|exact(conj Fields Keep)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Lemma tracked_typed_empty_delete_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YyD s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Yg5 s arr h count ->evaluate(YyD,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
change(OPT_MMAP(eval s)Y22=Some vs)in Args;unfold Y22 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YN4 set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcJx entry z v(YJ _ _(proj1 M)_ _ Visit)N Run)as(-> &Mem&G).
exists(n2w 0);split;[|split];try solve[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity] ||assumption||reflexivity].
split;[apply null_returned_node_fields|change(Yg5 z arr h count);unfold Yg5;rewrite Mem;exact Own].
Qed.
Lemma tracked_typed_empty_path_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YKC s h ->Ycg4 s h arr count ->evaluate(YwN,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B Site Handle Root Forest Src E.
pose proof(YcKK start s t h M B Site Handle Root Forest E)as(q&Hw&Q&Tree).
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YyD Yso)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YyD Yso s w G))as At.
assert(Fields:exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yg5 t arr h count).
{ destruct(negb _)eqn:Side.
- destruct Src as(ptr&len&_&_&_&V&_);exact(tracked_typed_empty_delete_update start s t h arr count M B At Handle Root V E).
- exact(tracked_typed_empty_insert_update start s t h arr count M B At Handle Root Forest Src E). }
destruct Fields as(r&_&R&Data&V);unfold Ya in R,Q;rewrite Q in R;injection R as<-.
exists q;exact(conj Hw(conj Q(conj(join_returned_node_fields t h q Tree Data)V))).
Qed.
End QaU8.
Module QaU9.
Import QaTo.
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
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QXt Qax QyZ QPO Qgq.
Import QaLS QaQ8 QaU3 QaSo QaSr Qac.
Definition tracked_retained_typed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds r kind arr count:=exists next more ks,Ydo t h next more ks/\indexed_node_data t h more ks/\Yg5 t arr h count/\more r/\ks r=kind/\ (forall n,live n ->more n/\ks n=kinds n) /\(forall key len,Yeb s h hp live kinds key len ->Yeb t h next more ks key len).
Theorem tracked_tail_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds x y z nib len child arr count ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YfG live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros args call M B At Pool Buf Valid X Y Z Data Descs RoomD E.
destruct(YcJ7 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start entry(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia]. }
destruct(fresh_indexed_extension_data entry u h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])entry)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR entry u hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycg3 entry u h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcYK start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
rewrite End;split;[exact R|exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Yf4 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia|reflexivity]].
Qed.
End QaU9.
Module QaUA.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo Qf8 QaSs QyZ QaP QaKI QFT QaCj.
Lemma Ycg6 {F}(s t:state 64 F)(hp h killed:word64)live kinds:code s=Yi ->Yjl(w2n hp)live kinds ->live killed ->Ya s(strlit "node")killed ->holds(YR2 h kinds live)(memory s) ->evaluate(YYj,s)=(None,t) ->holds(YR2 h kinds live)(memory t).
Proof.
intros C Blocks In Node V E;apply(holds_local _(memory s)(memory t));[|exact V].
intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&Nn& -> &Room&Kind).
pose proof(proj1 Blocks n Nn)as Fn;pose proof(proj1 Blocks killed In)as Fk;pose proof(w2n_lt hp)as Dim.
assert(Sz:32<=YcX(kinds killed))by(destruct(kinds killed);cbn[YcX];lia).
apply(YcDK s t killed n(YcX(kinds n))off C Node E);try lia.
- destruct(decide(killed=n))as[Eq|D];[left;exact Eq|right;unfold YbeB;destruct(proj2 Blocks killed n In Nn D);lia].
Qed.
Lemma Ycg7 {F}(s t:state 64 F)(hp h addr:word64)live kinds:Yjl(w2n hp)live kinds ->Y2A kinds live addr -> (forall a,a<>addr ->memory t a=memory s a) ->holds(YR2 h kinds live)(memory s) ->holds(YR2 h kinds live)(memory t).
Proof.
intros Blocks Link Frame V;apply(holds_local _(memory s)(memory t));[|exact V].
intros a Cell;apply Frame;intro Eq;subst a;exact(YceQ hp live kinds h Blocks addr Link Cell).
Qed.
End QaUA.
Module QaUB.
Import QaTo.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaSr QaSo QyZ QaP QwY Qqd.
Import Parameters SourceSemantics.
Import alignment.
Import QaUA QgJ.
Theorem tracked_write_indexed_child `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds owner off child arr count:Yjl(w2n hp)live kinds ->live owner ->32<=off ->off+8<=YcX(kinds owner) ->Y2A kinds live(owner+n2w off)%w ->child<>owner -> (forall a,memory t a=if decide(a=(owner+n2w off)%w)then Word child else memory s a) ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n owner ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros Blocks I Lo B Link Ne W(V&Cache&E)Descs Size Low.
pose proof(w2n_lt hp)as Dim;pose proof(proj1 Blocks owner I)as Fo.
assert(Other:forall a,a<>(owner+n2w off)%w ->memory t a=memory s a)by(intros;rewrite W;destruct(decide _);congruence).
assert(Same:forall n k,live n ->k+8<=YcX(kinds n) ->(n+n2w k)%w=(owner+n2w off)%w ->n=owner/\k=off).
{ intros n k J Bound Eq;pose proof(proj1 Blocks n J);apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia.
destruct(decide(n=owner))as[->|Away];[split;[reflexivity|lia]|destruct(proj2 Blocks n owner J I Away);lia]. }
split.
- split;[exact(Ycg7 s t hp h(owner+n2w off)%w live kinds Blocks Link Other V)|split].
+intros n J;destruct(Cache n J)as(A&D&Bound);split;[exact A|split;[exact D|]];rewrite Other;[exact Bound|].
intro Eq;destruct(Same n 16 J ltac:(pose proof(YkH(kinds n));lia)Eq);lia.
+intros n J;specialize(E n J);destruct(kinds n)eqn:K;try exact E.
*rewrite W;destruct(decide _)as[Eq|_];[destruct(Same n 48 J ltac:(rewrite K;cbn;lia)Eq)as[->_];exact Ne|exact E].
*intros i Small;unfold YkV,QwY.slot_address;rewrite W;destruct(decide _)as[Eq|_];[|exact(E i Small)].
destruct(Same n(32+i*8)J ltac:(rewrite K;change(32+i*8+8<=176);lia)Eq)as[->_];exact Ne.
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Bound;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
intros j J;destruct(Descs j J)as(p&l&P&L&R);exists p,l;unfold Ypl in*.
rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QaUB.
Module QaUC.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo Qf8 QyZ QaP Qk7.
Lemma Ycg8 kind off:YTk kind=Some off ->off+16<=YcX kind.
Proof. destruct kind;intro K;try discriminate K;injection K as<-;cbn[YcX];lia. Qed.
Theorem Ycg9 {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len:Yjl(w2n hp)live kinds ->live node ->YTk(kinds node)=Some off ->holds(YR2 h kinds live)(memory s) ->YmE h ptr len ->Ya s key node ->Ya s vk ptr ->Ya s lk len ->evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->holds(YR2 h kinds live)(memory t).
Proof.
intros(Fit&Sep)In Kind V Range N P L A B.
destruct(header_store s u key node off(Var Local vk)ptr N P A)as(Lu&Gu&W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact N).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_&_&W2).
intros m k Im Km;destruct(V m k Im Km)as(Pd&Ld&Old);split;[exact Pd|split;[exact Ld|]].
pose proof(Fit node In)as Fn;pose proof(Fit m Im)as Fm;pose proof(Ycg8 _ _ Kind);pose proof(Ycg8 _ _ Km);pose proof(w2n_lt hp).
destruct(decide(m=node))as[->|Ne].
- rewrite Kind in Km;injection Km as<-.
assert(D:(node+n2w off)%w<>(node+n2w(off+8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia).
rewrite !W2;repeat destruct(decide _);try congruence;rewrite W1;destruct(decide _);[exact Range|contradiction].
- assert(Away:forall i j,i<=k+8 ->j<=off+8 ->(m+n2w i)%w<>(node+n2w j)%w).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;destruct(Sep m node Im In Ne);lia. }
assert(Keep:forall i,i<=k+8 ->memory t(m+n2w i)%w=memory s(m+n2w i)%w).
{ intros i Bound;rewrite W2;destruct(decide _)as[Eq|];[exfalso;exact(Away i(off+8)Bound ltac:(lia)Eq)|].
rewrite W1;destruct(decide _)as[Eq|];[exfalso;exact(Away i off Bound ltac:(lia)Eq)|reflexivity]. }
rewrite !Keep by lia;exact Old.
Qed.
End QaUC.
Module QaUD.
Import QaTo.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaSr QaSo Qf8 QaSs QyZ QaP Qqd.
Import Parameters SourceSemantics.
Import alignment.
Import QaUC Qk7 QgJ.
Lemma YcgA(hp:word64)live kinds:Yjl(w2n hp)live kinds ->forall n,live n ->~YcdU kinds live(n+n2w 16)%w.
Proof.
intros(Fit&Sep)n I Cell;destruct(YceP _ _ _ Cell)as(m&k&J&Eq&Room&Bound).
pose proof(Fit n I);pose proof(Fit m J);pose proof(YkH(kinds n));pose proof(w2n_lt hp).
apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia.
destruct(decide(n=m))as[->|Ne];[destruct Bound as[[_ B]|[_ B]];lia|destruct(Sep n m I J Ne);lia].
Qed.
Theorem tracked_replace_indexed_node_data `{pair_check:DescriptorPairCheck} {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len arr count:Yjl(w2n hp)live kinds ->live node ->YTk(kinds node)=Some off ->indexed_node_data s h live kinds ->YmE h ptr len ->Ya s key node ->Ya s vk ptr ->Ya s lk len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros Blocks I Kind(V&Cache&E)Range Node P L Descs Size Low A B.
pose proof(Ycg9 s u t h hp live kinds node off key vk lk ptr len Blocks I Kind V Range Node P L A B)as New.
destruct(header_store s u key node off(Var Local vk)ptr Node P A)as(Lu&_&W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_&_&W2).
assert(W:forall a,~YcdU kinds live a ->memory t a=memory s a).
{ intros a No;rewrite W2;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|].
rewrite W1;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|reflexivity]. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a)by(intros a Cell;apply W;exact(YceQ hp live kinds h Blocks a Cell)).
split.
- split;[exact New|split].
+intros n In;destruct(Cache n In)as(Al&D&Sz);rewrite W;[auto|exact(YcgA hp live kinds Blocks n In)].
+intros n In;specialize(E n In);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact In|right;rewrite K;reflexivity]].
*intros i Lim;unfold YkV;rewrite G;[exact(E i Lim)|exists n;split;[exact In|right;rewrite K;exists i;auto]].
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Hi;pose proof(proj1 Blocks node I);pose proof(Ycg8 _ _ Kind);pose proof(w2n_lt hp).
rewrite W2;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia|].
rewrite W1;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia|reflexivity]. }
intros j J;destruct(Descs j J)as(p&l&Pj&Lj&Good);exists p,l;unfold Ypl in*.
rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QaUD.
Module QaUE.
Import QaTo.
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
Import QaZ QaB QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QwY.
Import Parameters.
Import QmQ Qgn QaB QaH Qf1.
Import QaX QAd QaM QbJ QXt Qax QyZ Q4t QPO QaMB QaMC QaLV QaKO QaKP QaKN QaKM QaMD QEv QVo QVc QaU3 QaUB QaUD QaH Qf8 QaSr Qac.
Definition tracked_typed_attachment_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br arr count:=exists next more ks,Ydo t h next more ks/\indexed_node_data t h more ks/\Yg5 t arr h count/\more br/\ks br=branch_block/\locals t=locals s/\ (forall n,live n ->more n/\ks n=kinds n) /\ forall k l,Yeb s h hp live kinds k l ->Yeb t h next more ks k l.
Theorem tracked_typed_terminal_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br v vl ptr size arr count:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcDW(strlit "br")v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros Pool In Kind Br V L Data Range Descs Size Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(Ya1 _ _ _ _ Run)as(u&A&B).
destruct(YcJB s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaP.YvP(QaM8.YcKT br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off[160;168] ->off+8<=YcX(kinds br) /\(Yua(kinds br)->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(YcKZ s t h hp live kinds br[160;168]_ Pool In Off Run G Post W)as(End&Keep).
destruct(tracked_replace_indexed_node_data s u t h hp live kinds br 160(strlit "br")v vl ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range Br V L Descs Size ltac:(specialize(Above br In);lia)A B)as(New&KeepD).
exists hp,live,kinds;split;[exact End|split;[exact New|split;[exact KeepD|]]];split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]].
Qed.
Theorem tracked_typed_attached_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDV lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->Yeb s h hp live kinds key len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcDV lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Data Range Descs Size Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcDU extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(_&_&_&H&_&_&Room&_&_&Above&_&Blocks&_).
destruct(YMy start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&H0&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in H0;rewrite H in H0;injection H0 as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_leaf_data en z h hp live kinds _ _ ptr size ret Me H(conj Lo Cap)Al ltac:(lia)Blocks Data Range Ni Ln Pt Sz Alloc)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros name[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C en z hp ret(proj1 Me)H Cap Sc Alloc)as Fresh.
pose proof(Ycg3 en z h hp arr count 64 ret Fresh Descs Size ltac:(lia))as Dz.
destruct(YcKY start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcKd s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(YboF after key Bytes)as(i&I&Byte).
pose proof(YcDS after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Yf4 kinds hp leaf_block n=kinds n).
{ intros n Hn;unfold Yf4;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ Hn);destruct(kinds hp);cbn in FitOld;lia. }
destruct(YcKa after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block)br i hp _(Var Local lf)New(or_introl In) (eq_trans(Old br In)Kind)I(or_intror(or_intror eq_refl))Addr Leaf Write)as(Post&Frame).
pose proof New as(_&_&_&_&_&_&_&_&_&_&_&Blocks' &_).
pose proof(YbS after u _(Var Local lf)_ hp Addr Leaf Write)as(_&Stored&Else).
assert(Cells:forall a,memory u a=if decide(a=QwY.slot_address br i)then Word hp else memory after a)by(intros;destruct(decide _)as[->|Ne];[exact Stored|apply Else;exact Ne]).
pose proof(Old br In)as BrKind;rewrite Kind in BrKind.
destruct(tracked_write_indexed_child after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block)br(32+i*8)hp arr count Blocks' (or_introl In)ltac:(lia)ltac:(rewrite BrKind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[left;exact In|right;rewrite BrKind;exists i;auto])ltac:(intro Eq;subst br;specialize(FitOld hp In);rewrite Kind in FitOld;change(w2n hp+176<=w2n hp)in FitOld;lia)Cells More Dz Size ltac:(specialize(Above br In);lia))as(Final&Dend).
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Yf4 kinds hp leaf_block).
split;[exact Post|split;[exact Final|split;[exact Dend|]]];split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]].
- destruct(Ybl _ _ _ _ Write)as(Loc&_);unfold YcU;cbn[locals set_locals];rewrite Loc;unfold after;cbn[set_var set_locals locals];apply YbUL.
- split;[intros n Hn;split;[left|apply Old];exact Hn|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem tracked_typed_split_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXj lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->Yeb s h hp live kinds key len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXj lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Data Range Descs Size Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YXj in At,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrb _ _ _ _ G)in Run;exact(tracked_typed_terminal_post s t h hp live kinds br v vl ptr size arr count Pool In Kind Br V VL Data Range Descs Size Run).
- rewrite(Ym2 _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Side.
eapply(tracked_typed_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size arr count);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
End QaUE.
Module QaUF.
Import QaTo.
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
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt QyZ QPO QdA QaMB QaKP QMc QaD QaKS QaUE Qf8 QaSr QaU3 QaU0 Qac.
Definition YcgB {F}(s:state 64 F)h hp live kinds k l v vl:=exists key len ptr size,Ya s k key/\Ya s l len/\Ya s v ptr/\Ya s vl size/\Yeb s h hp live kinds key len/\YmE h ptr size.
Lemma tracked_typed_named_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXj lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcgB s h hp live kinds k l v vl ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXj lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf&Range)Data Desc Size Run.
exact(tracked_typed_split_step start s t h hp live kinds br lf k l v vl key len ptr size arr count M B Site P In Kind Br K L V VL FB FK Buf Data Range Desc Size Run).
Qed.
Lemma YcgC {F}(s t:state 64 F)h hp live kinds next more ks k l v vl:YcgB s h hp live kinds k l v vl -> (forall name w,List.In name[k;l;v;vl] ->Ya s name w ->Ya t name w) -> (forall key len,Yeb s h hp live kinds key len ->Yeb t h next more ks key len) ->YcgB t h next more ks k l v vl.
Proof.
intros(key&len&ptr&size&K&L&V&VL&Buf&Range)Loc Keep;exists key,len,ptr,size.
split;[apply Loc;[cbn;auto|exact K]|split;[apply Loc;[cbn;auto|exact L]|split;[apply Loc;[cbn;auto|exact V]|split;[apply Loc;[cbn;auto|exact VL]|exact(conj(Keep key len Buf)Range)]]]].
Qed.
Theorem tracked_two_leaf_typed_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->Ydo s h hp live kinds ->YcgB s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcgB s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists next more ks,Ydo t h next more ks/\indexed_node_data t h more ks/\Yg5 t arr h count/\more hp/\ks hp=branch_block/\ (forall n,live n ->more n/\ks n=kinds n) /\forall key len,Yeb s h hp live kinds key len ->Yeb t h next more ks key len.
Proof.
intros M B At Pool First Second Data Descs Size Run.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_branch_data en z h hp live kinds val Me Heap(conj Lo Cap)Al Blocks Data Alloc)as(_&NewData).
pose proof(YaGo en z hp val(proj1 Me)Heap Cap Al Alloc)as Fresh.
pose proof(Ycg3 en z h hp arr count 176 val Fresh Descs Size ltac:(lia))as Dz.
destruct(YcKX start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YXj(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YXj(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaE one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaE two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yf4 kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yf4;destruct(decide _);congruence).
assert(F1:YcgB entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcgC;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcgB entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcgC;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(tracked_typed_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ arr count M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 NewData Dz Size A)as(h1&live1&ks1&P1&Data1&Desc1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcgB x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcgC;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
destruct(tracked_typed_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ arr count M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Data1 Desc1 Size B2)as(h2&live2&ks2&P2&Data2&Desc2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact Data2|split;[exact Desc2|]]];split;[exact R2|split;[exact T2|split]]].
- intros n H;destruct(Old1 n(or_introl H))as(I&K);destruct(Old2 n I)as(J&L);split;[exact J|rewrite L,K].
unfold ks0,Yf4;destruct(decide _)as[->|];[|reflexivity].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Fit&_) &_);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len(Keep1 key len(Keep key len Buf))).
Qed.
End QaUF.
Module QaUG.
Import QaTo.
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
Import QaZ QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QMc QaKS QaLU QaLT Qc8 QaMH Qa7S QfB QaU9 QaUF Qf8 QaSr.
Theorem tracked_typed_leaf_split_end `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib pl child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YYp s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YYp,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Buf Valid X Y Z Data Descs Room E.
let p:=eval hnf in YYp in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count).
{ intro R;destruct(Ymd s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|split;[left;reflexivity|]];exists hp,live,kinds;split;[exact Pool|split;[exact Data|split;[exact Descs|split;[exact Valid|auto 6]]]]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8n s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(tracked_tail_typed_extension start s t h hp live kinds _ _ _ nib pl child arr count ret M B Side Pool Buf(or_intror Valid)X Y Z Data Descs Room Tail)as(R&P);exists hp,extension_block;exact(conj R(conj(or_intror eq_refl)P)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem tracked_typed_leaf_split_binding `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ9 s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJ9,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 In Kind Node Data Range Desc Room E.
let p:=eval hnf in YcJ9 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es YYp,s)=(Some(panSem.Return ret),t))in E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yhi _ _ _ P)as(oldp& ->);destruct(Yhi _ _ _ Sz)as(oldsz& ->).
assert(LoadedValue:forall off val,eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some(ValWord val) ->val=theWord(memory s(node+n2w off)%w)).
{ intros off word Read;destruct(memory s(node+n2w off)%w)as[w]eqn:Cell;pose proof(Yw2 s node off w(ValWord word)Node Cell Read)as Eq;injection Eq as<-;reflexivity. }
pose proof(LoadedValue 48 oldp P)as OldP;pose proof(LoadedValue 56 oldsz Sz)as OldL.
assert(OldRange:YmE h oldp oldsz).
{ rewrite OldP,OldL;exact(proj2(proj2(proj1 Data node 48 In ltac:(rewrite Kind;reflexivity)))). }
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcgB en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Y8I s h hp live kinds ek el pl Old B1)OldRange)]]]]. }
assert(F2:YcgB en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Y8I s h hp live kinds rk rl pl Incoming B2)Range)]]]]. }
destruct(tracked_two_leaf_typed_paths start en z h hp live kinds arr count val M B Enter Pool F1 F2 Data Desc Room Run)as(-> &next&more&ks&Post&MoreData&MoreDesc&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(tracked_typed_leaf_split_end start after u h next more ks ek pl hp arr count ret M B Site Post(Keep ek pl(YcKn s h hp live kinds ek el pl Old B1))Live X Y Z MoreData MoreDesc Room End)as(r&k&R&Age&nh&final&tags&Pf&Df&Vf&Member&Kr&Grow2&Keep2).
assert(Bound:w2n hp<=w2n r)by(destruct Age as[->| ->];[lia|destruct Post as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp Live);lia]).
exists r,k;split;[exact R|split;[exact Bound|]];exists nh,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split]].
- intros n Member0;destruct(Grow n Member0)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QaUG.
Module QaUH.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque guestAst evaluate Yi.
Import QaZ.
Import lemmas.
Import Qrn QmQ.
Import Parameters.
Import QmQ Qt7 QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QaD QaL1 Qrn Qax QaL4 Qvj QaM8 QaRB QPO QaUD QaU9 QaSr Qf8.
Lemma tracked_indexed_memory_frame `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h live kinds arr count:memory t=memory s ->indexed_node_data s h live kinds ->Yg5 s arr h count ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros W(V&Cache&E)D;split;[split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold YceN in*;rewrite W;exact E]]|unfold Yg5;rewrite W;exact D].
Qed.
Theorem tracked_returning_leaf_types `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds n ptr len arr count ret:code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yjl(w2n hp)live kinds ->live n ->kinds n=leaf_block ->indexed_node_data s h live kinds ->YmE h ptr len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n n ->evaluate(YPr,s)=(Some(panSem.Return ret),t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros C Nd P L Blocks In Kind Data Range Descs Room Low Run;apply YcIB in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Tail& ->).
apply YcIB in Tail;rewrite C in Look.
pose proof(YPi(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(tracked_indexed_memory_frame s entry h live kinds arr count Gz Data Descs)as(De&Ve).
unfold YcI5 in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q entry u ret eq_refl Tail)as(m&A&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q m u ret eq_refl Rest)as(fin&B&End)end.
apply return_state in End;subst u.
exact(tracked_replace_indexed_node_data entry m fin h hp live kinds n 48(strlit "node")(strlit "vptr")(strlit "vlen")ptr len arr count Blocks In ltac:(rewrite Kind;reflexivity)De Range(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Ve Room Low A B).
Qed.
Theorem tracked_typed_matched_leaf `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds n ptr len arr count ret:code s=Yi ->Ydo s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->indexed_node_data s h live kinds ->YmE h ptr len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YPr,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\tracked_retained_typed_root s t h hp live kinds n leaf_block arr count.
Proof.
intros C Pool In K Nd P L Data Range Descs Room E;pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcX]in Fit.
destruct(YcIC s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcID s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=YcX(kinds n) /\(Q4t.Yua(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaP.YvP(YcKT n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(Yca9 s t h hp live kinds n[48;56]YPr _ Pool In Offs E G Post W)as(Pt&Keep).
destruct(tracked_returning_leaf_types s t h hp live kinds n ptr len arr count ret C Nd P L Blocks In K Data Range Descs Room ltac:(specialize(Above n In);lia)E)as(New&Ds).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact New|split;[exact Ds|]]];split;[exact In|split;[exact K|auto]]].
Qed.
End QaUH.
Module QaUI.
Import QaTo.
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
Import QQ.
Import lemmas.
Import Qsy Qrn QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ Q4t QaLp QPO QMc QaMI Qa6I Qa6H QaMJ QBh QaMP Qvj QaUG QaU9 QaUH QaSr Qf8.
Theorem tracked_typed_leaf_prefix `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1v s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Y1v,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Live Knd Node Data Range Descs Room E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPi(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6I.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0r en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YQU s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
assert(Nd:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(tracked_indexed_memory_frame s after h live kinds arr count(f_equal fst Obs)Data Descs)as(Da&Va).
destruct(tracked_typed_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size node arr count ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 Live Knd Nd Da Range Va Room End)as(r&kind&R&Age&nh&more&ks&Pf&Df&Vf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|split;[exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]].
Qed.
Theorem tracked_insert_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Data Range Descs Room E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yua(kinds node))by(left;exact Kind).
assert(Old:Yeb s h hp live kinds ek el)by(split;[eapply YcJk;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yw2 s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yw2 a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YPr Y1v,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YPr Y1v)en)in Site.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YPr,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;destruct(tracked_typed_matched_leaf en mid h hp live kinds node ptr size arr count ret C Pool In Kind Nd P Ln Data Range Descs Room Probe)as(R&New);exact(conj R(conj(or_introl eq_refl)New)).
- destruct(YcL6 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YQU en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(tracked_indexed_memory_frame en mid h live kinds arr count Mem Data Descs)as(Dm&Vm).
destruct(tracked_typed_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size node arr count ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 In Kind Nm Dm Range Vm Room Run)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|split;[right;exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]].
Qed.
End QaUI.
Module QaUJ.
Import QaTo.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaSr QaSo QyZ QaP QwY Qqd.
Import Parameters SourceSemantics.
Import alignment.
Import QaUA QaKI QKL QFT QaCj QgJ.
Theorem invalidate_indexed_node {F}(s t:state 64 F)h(hp:word64)live kinds node:code s=Yi ->Yjl(w2n hp)live kinds ->live node ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->evaluate(YYj,s)=(None,t) ->indexed_node_data t h live kinds.
Proof.
intros C Blocks In N(Val&Cache&Edges)Run;split;[exact(Ycg6 s t hp h node live kinds C Blocks In N Val Run)|].
split.
- intros n I;destruct(Cache n I)as(A&D&Len);split;[exact A|split;[exact D|]].
rewrite(proj2(Ybi6 s t node C N Run));destruct(decide _);[vm_compute;discriminate|exact Len].
- assert(W:forall n off,live n ->32<=off ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Lo Hi;pose proof(proj1 Blocks node In);pose proof(proj1 Blocks n I);pose proof(YkH(kinds node));pose proof(w2n_lt hp).
apply(YcDK s t node n(YcX(kinds n))off C N Run);try lia.
destruct(decide(node=n))as[Eq|Ne];[left;exact Eq|right;unfold YbeB;destruct(proj2 Blocks node n In I Ne);lia]. }
intros n I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite W;[exact Edges|exact I|lia|rewrite K;cbn;lia].
+intros i B;unfold YkV,QwY.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem YcgD `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h arr count node:code s=Yi ->Ya s(strlit "node")node ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->w2n node+32<dimword 64 ->evaluate(YYj,s)=(None,t) ->Yg5 t arr h count.
Proof.
intros C N V Room Above Cap Run;destruct(Ybi4 s t node C N Run)as(_&Away).
assert(W:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
intros j J;destruct(V j J)as(ptr&len&P&L&Good);exists ptr,len;unfold Ypl in*.
rewrite !W by(rewrite Yo;lia);auto.
Qed.
End QaUJ.
Module QaUK.
Import QaTo.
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
Import QaZ QaB QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB Qf1.
Import QaX QAd QbJ QyZ QPO QRu Qf1 Qa6F QP6 Qsy QaMR QaUI QaUJ QaU9 QaSr Qf8 QaSo.
Lemma tracked_assign_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size arr count:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YAW;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(tracked_insert_typed_leaf start en z h hp live kinds node rk rl ptr size arr count v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Data Range Descs Room Run)as(r&tag& -> &Age&Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Age Post)].
Qed.
Theorem tracked_typed_leaf_dispatch `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yq5,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGN en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:YkA u key len level ptr size).
{ unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkH(kinds node))as Minimum;pose proof(w2n_lt hp)as Limit.
pose proof(YcgD en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
destruct(tracked_assign_typed_leaf start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size arr count M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Du Range Vu Room Choice)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[exact Age|split]].
{ exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]. }
intros k w Kr Kk H;apply Ycw;[congruence|].
destruct(Yqi _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaUK.
Module QaUL.
Import QaTo.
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
Import QaZ QaB QjU QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB Qf1.
Import QaX QAd QbJ QyZ QPO Qf1 QaMR QmA Qmu QdP Qnt QbB Qa6R QdM Qa1 QfB QaUK QaU6 QaTx QaSr Qf8.
Theorem tracked_typed_leaf_root_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)Data Range Descs Room E.
unfold Ydw,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\YkA en key len level ptr size).
{ unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
destruct(tracked_typed_leaf_dispatch start en last h hp live kinds node key len level ptr size arr count M B ChoSite Pool In Kind Nz Nd Buf Keys Data Range Descs Room Choice)as(r&tag&R&_& (next&more&ks&Pnew&Dnew&Vnew&Member&_) &Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
assert(Ready:returned_node_fields last h r/\Yg5 last arr h count)by(split;[apply returned_field_snapshot;exists next,more,ks;exact(conj Pnew(conj Dnew(or_intror Member)))|exact Vnew]).
destruct(tracked_typed_null_relink last _ h arr count r ltac:(rewrite Code;exact(YJ _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Ready(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply Ycw;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply Ycw;try discriminate;exact Off]].
Qed.
Lemma tracked_one_typed_leaf_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yev Ydw,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_leaf_root_row start(dec_clock s)u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row)as(r&R&Ready&Off).
assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_leaf_root_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Data Range Descs Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkA entry key len level ptr size)by(unfold entry,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(tracked_one_typed_leaf_row start entry u h hp live kinds node key len level ptr size arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Data Range Descs Room Loop)as(r&R&Ready&Off).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaUL.
Module QaUM.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QyZ Qp9 QaP QaLx QaLs QPO QaSr QaTd.
Theorem buffered_typed_root {F}(s:state 64 F)h root:YKC s h ->typed_root_handle s h ->memory s h=Word root ->exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ Ydo s h hp live kinds/\(indexed_node_data s h live kinds/\YfG live root) /\Yeb s h hp live kinds key len.
Proof.
intros Enc(hp1&r1&nodes&tags& (_&_&_&_&_&_&_&_&_&_&_&_&TypedGraph&_) & (Value&Cache&Edges) &Cell1&Vr)Cell.
destruct(YcK1 s h Enc)as(key&len&Pair&hp&out&dst&r&sec&live&kinds& (Hp&Out&Dst&Room&Low&Dlow&High& (Cr&Sec) &Blocks&Graph&Valid&Paths&Height) & (Slice&Away) &Upper).
rewrite Cell in Cr,Cell1;injection Cr as<-;injection Cell1 as<-;clear Cell.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yk8 kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDD in*;destruct(kinds n);try exact Logic.I.
- apply YcfO;assumption.
- intros i LT;apply YcfO;auto. }
exists key,len,hp,both,kinds;split;[exact Pair|split;[|split]].
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(pk&pl&Ptr&Len&V&Apart).
exists pk,pl;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split.
+split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
*intros n I;exact(Cache n(proj2 I)).
*intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
+exact(YcfO live nodes root Valid Vr).
- split;[split;[exact Slice|]|exact Upper].
intros a Cell(n&I&Bound);apply(Away a Cell);exists n;exact(conj(proj1 I)Bound).
Qed.
End QaUM.
Module QaUN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ.
Import QaN QyZ QUa.
Import QaTc.
Local Opaque guestAst Yi evaluate.
Lemma structural_typed_handle {F}(s:state 64 F)h:typed_root_handle s h ->Y7E s h.
Proof.
intros(hp&root&live&kinds& (out&dst&sec&Hp&O&D&Room&Low&Key&Above&Sec&Blocks&Graph&Paths&High) &_&Cell&In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
End QaUN.
Module QaUO.
Import QaOG QaTo.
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
Import QaZ QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QbJ QyZ Q6A QPO Qaj Qf1 Qa6F QP6 Qsy QaOv QaMR Qa6J QaLX QcY QbB QaUH QaUD QaUJ QaSr QaSo Qf8.
Lemma tracked_typed_branch_choice `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds node key len level ptr size arr count:code s=Yi ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb0w,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros C Pool In Kind N(K&Len&Lv&P&V)Data Range Desc Room E.
let p:=eval hnf in Yb0w in change(evaluate(p,s)=(None,t))in E.
pose proof(Yb11 s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yrb _ _ _ _ G)in E;destruct(Ya1 _ _ _ _ E)as(u&A&Tail);destruct(Ya1 _ _ _ _ Tail)as(z&B&Save).
destruct Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
destruct(YcZ _ _ _ _ Save)as(x&_& ->).
exact(tracked_replace_indexed_node_data s u z h hp live kinds node 160(strlit "node")(strlit "vptr")(strlit "vlen")ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range N P V Desc Room ltac:(specialize(Above node In);lia)A B).
- rewrite(Ym2 _ _ _ _ G)in E;change(evaluate(YcJE,s)=(None,t))in E.
pose proof(Ygj no_reads(@YhD F)YcJE eq_refl s t None C E)as Obs.
exact(tracked_indexed_memory_frame s t h live kinds arr count(f_equal fst Obs)Data Desc).
Qed.
Theorem framed_tracked_typed_branch_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yq5,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcGN en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y1U;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWD track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Ym2 _ _ _ _ T1),(Ym2 _ _ _ _ T2)in Choice.
assert(Args:YkA u key len level ptr size)by(unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkH(kinds node))as Min;pose proof(w2n_lt hp)as Lim.
pose proof(YcgD en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
exact(tracked_typed_branch_choice u z h hp live kinds node key len level ptr size arr count Cu Post In Kind Nu Args Du Range Vu Room Choice).
Qed.
End QaUO.
Module QaUP.
Import QaOG QaTo.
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
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F QmA QdP QbB QaQp QaQq QaMR QPO QyZ QaUO QaUH Qf8 QaSr.
Theorem framed_tracked_typed_root_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZB track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZC z fin node C Zero R Tail)as(Res&Mem&Gl&Select).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Descs Room Choice)as(Dz&Vz).
exact(tracked_indexed_memory_frame z fin h live kinds arr count Mem Dz Vz).
Qed.
End QaUP.
Module QaUQ.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 QwY.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QyZ QPO Qgq.
Import QaPe QaPf QaQs Qa6G QaUB QaSr QaR2.
Definition YcgE(k:trie_block_kind)(parent slot:word64):= (k=extension_block/\slot=(parent+n2w 48)%w) \/(k=branch_block/\exists i,i<16/\slot=QwY.slot_address parent i).
Theorem framed_tracked_typed_interior_tail(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr parent slot r arr count:code s=Yi ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->live parent ->YcgE(kinds parent)parent slot ->YfG live r ->r<>parent ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YT2,s)=(None,t) ->Ydo t h hp live kinds/\indexed_node_data t h live kinds/\Yg5 t arr h count/\(Yj2 track)t hdr/\ (forall k l,Yeb s h hp live kinds k l ->Yeb t h hp live kinds k l) /\ (forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\memory t slot=Word r/\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C P T Low In Link Child Ne Sl R Data Descs Size E.
assert(Slot:YYe live kinds slot)by(exists parent;exact(conj In Link)).
destruct((YcZv track)s t h hp live kinds hdr slot r C P T Low Slot Child Sl R E)as(Pt&Tt&Buf&Res&Cell&Away&Next).
assert(W:forall a,memory t a=if decide(a=slot)then Word r else memory s a)by(intros;destruct(decide _)as[->|D];[exact Cell|exact(Away _ D)]).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(Off:exists off,slot=(parent+n2w off)%w/\32<=off/\off+8<=YcX(kinds parent)).
{ destruct Link as[(K& ->)|(K&i&L& ->)];[exists 48;split;[reflexivity|rewrite K;change(32<=48/\48+8<=56);lia]|exists(32+i*8);split;[reflexivity|rewrite K;change(32<=32+i*8/\32+i*8+8<=176);lia]]. }
destruct Off as(off&Eq&Lo&Hi);assert(S:Y2A kinds live slot).
{ exists parent;split;[exact In|right];destruct Link as[(K&L)|(K&i&Lim&L)];rewrite K;[exact L|exists i;auto]. }
rewrite Eq in S,W.
destruct(tracked_write_indexed_child s t h hp live kinds parent off r arr count Blocks In Lo Hi S Ne W Data Descs Size ltac:(specialize(Above parent In);lia))as(Dt&Vt).
exact(conj Pt(conj Dt(conj Vt(conj Tt(conj Buf(conj Res(conj Cell Next))))))).
Qed.
End QaUQ.
Module QaUR.
Import QaOG QaTo.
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
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F QmA QdP QbB QaQp QaMR QPO QyZ QaQs Qqd QaUQ QaUO QaSr Qf8.
Lemma loaded_child_apart {F}(s:state 64 F)h live kinds parent slot child:indexed_node_data s h live kinds ->live parent ->YcgE(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_&_&E)In[(K& ->)|(K&i&B& ->)]Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold YkV in E;rewrite Cell in E;exact E.
Qed.
Theorem framed_tracked_typed_interior_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->YYe live kinds oldslot ->memory s oldslot=Word node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZB track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as(Dz&Vz).
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yq5 eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&Ip&Link).
pose proof(loaded_child_apart s h live kinds parent oldslot node Data Ip Link Old)as Ne.
destruct((framed_tracked_typed_interior_tail track)z fin h hp live kinds hdr parent oldslot node arr count C Pz Tz Low Ip Link(or_intror In)Ne(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_).
exact(conj Df Vf).
Qed.
End QaUR.
Module QaUS.
Import QaOG QaTo.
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
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt Qax QRu Qf1.
Import asm.
Import QaM0 QyZ QaPV QaMH QaMB QPO QaU3 QaSr Qf8 QaU9 Qac.
Theorem framed_tracked_assigning_typed_index_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr key len level dst p l arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds key len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->Ya s(strlit "vptr")p ->Ya s(strlit "vlen")l ->YmE h p l ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8,s)=(None,t) ->Ya t dst hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
unfold YcK8 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite Pt0,Vl0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord p;ValWord l]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(P2:Ya entry(strlit "vptr")p/\Ya entry(strlit "vlen")l)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct P2 as(Pt&Vl).
pose proof(Y8I s h hp live kinds key len level Buffer Bound)as Suffix.
destruct((YcXB track)start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R&_&Tab&_).
destruct(YcKY start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&Pz&Bz).
pose proof Pool as(_&_&_&Heap&_&_&Fit&_&_&_&_&Blocks&_).
destruct(YMy start entry(Yh guestFn_node_new_leaf)M B eq_refl At)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(fresh_indexed_leaf_data entry z h hp live kinds _ _ p l v Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&New).
assert(SC:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])entry)by(intros name Hit;destruct(Sc name Hit)as(w&Val);eexists;exact Val).
pose proof(Y3C entry z hp v(proj1 Me)Heap Cap SC Leaf)as Fresh.
pose proof(Ycg3 entry z h hp arr count 64 v Fresh Descs Room ltac:(lia))as Dz.
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[|exact Tab]].
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Yf4 kinds hp leaf_block).
split;[exact Pz|split;[exact New|split;[exact Dz|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Bz];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);destruct(kinds hp);cbn[YcX]in*;lia|reflexivity]].
Qed.
End QaUS.
Module QaUT.
Import QaOG QaTo.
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
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6G Qgn QmA QdP QbB QaMR QPO QyZ QaQs QaM0 QaTt QaUQ QaUS QaSr Qf8 QaSo.
Theorem framed_tracked_typed_interior_null_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live root ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYe live kinds slot ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K&Len&Lv&V&VL).
destruct((framed_tracked_assigning_typed_index_leaf track)start en z h hp live kinds hdr key len level(strlit "r")ptr size arr count M Base Leaf Pool Buf Low Table K Len Lv Bound V VL Range Data Descs Room Choice)as(R& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YcK8)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybf k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:YcgE(ks parent)parent slot)by(unfold YcgE;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>parent)by(intro Eq;subst parent;pose proof(proj1 Blocks hp ParentIn);pose proof(YkH(kinds hp));lia).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot hp arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycw;[discriminate|]);exact Done|split;[repeat(apply Ycw;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End QaUT.
Module QaUU.
Import QaOG QaTo.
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
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6G QmA QdP QbB QaMR QPO QyZ QaQs QaPE QaMH QaUQ QaUK QaSr Qf8 QaSo QaTt.
Theorem framed_tracked_typed_interior_leaf_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYe live kinds slot ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Y8I s h hp live kinds key len level Buf Bound)as Suffix.
destruct(tracked_typed_leaf_dispatch start en z h hp live kinds node key len level ptr size arr count M Base Site Pool Member Kind Nz Nd Suffix Args Data Range Desc Room Choice)as(r&tag&R&Age& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Loc).
pose proof((YcWj track)start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:YcgE(ks parent)parent slot)by(unfold YcgE;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:r<>parent).
{ intro Eq;subst parent;destruct Age as[->|Age].
- destruct Cases as[(Bad&_)|(Bad&_)];congruence.
- pose proof(proj1 Blocks r ParentIn);pose proof(YkH(kinds r));lia. }
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot r arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycw;[discriminate|]);exact Done|split;[repeat(apply Ycw;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End QaUU.
Module QaUV.
Import QaOG QaTo.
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
Import QmQ QaP Qp9 QwY.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QaMR QPO QyZ QwY QaQs QaR4 QaUP QaUR QaRu QaQr QaRG QaTt QaSr Qf8.
Definition framed_tracked_typed_insert_exit(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hdr arr count:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\typed_returned_node s h r/\Yg5 s arr h count/\(Yj2 track)s hdr.
Definition framed_tracked_typed_row_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:= (framed_tracked_typed_insert_exit track)s h hdr arr count \/((Ycc2 track)s h hp live kinds hdr key len/\indexed_node_data s h live kinds/\Yg5 s arr h count).
Definition framed_tracked_typed_extension_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Theorem framed_tracked_typed_branch_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root -> (slot=n2w 0 \/(live root/\YYe live kinds slot/\memory s slot=Word node)) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M At Pool In Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E.
assert(Result:exists pub,live pub/\Ydo t h hp live kinds/\(Yj2 track)t hdr/\Yeb t h hp live kinds key len/\Ya t(strlit "result")pub/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YfG live child) /\indexed_node_data t h live kinds/\Yg5 t arr h count).
{ destruct Parent as[->|(Live&Par&Cell)].
- destruct((YcZD track)start s t h hp live kinds hdr node key len level ptr size M At Pool In Kind Nz N Sl Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_root_branch_row track)start s t h hp live kinds hdr node key len level ptr size arr count M At Pool In Kind Nz N Sl Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists node;auto 9.
- destruct((YcZz track)start s t h hp live kinds hdr root slot node key len level ptr size M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_interior_branch_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists root;auto 9. }
destruct Result as(pub&Live&Pf&Tf&Bf&Rf& [Off|(i&I&On&Slot&Nd&Ch)] &Dt&Vt).
- left;exists pub;split;[exact Off|split;[exact Rf|split;[exists hp,live,kinds;exact(conj Pf(conj Dt(or_intror Live)))|auto]]].
- right;split;[|auto];set(next:=slot_address node i)in*;set(child:=theWord(memory t next))in*;exists pub,next,child.
split;[exact Live|split;[exact Rf|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Ch|split;[exact Nd|split;[unfold child;destruct(memory t next);reflexivity|exact(conj On(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End QaUV.
Module QaUW.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 QwY.
Import Parameters.
Import Qp9 QmQ QaH Qf1.
Import QaX QAd QbJ QXt Qax QyZ QPO Qgq.
Import QaMB QaQ8 QaU3 QaSo QaSr Qac QaLh QaU9 QaUB Qf8.
Theorem tracked_allocating_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YmE h vp vl ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count.
Proof.
intros M B Site Pool Buf Range Data Descs RoomD N Len Ptr Size Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(fresh_indexed_leaf_data s t h hp live kinds nib len vp vl ret Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range N Len Ptr Size Run)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycg3 s t h hp arr count 64 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcKY start s t h hp live kinds nib len vp vl ret M B Site Pool Buf N Len Ptr Size Run)as(R&P&Buf1).
split;[exact R|exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Yf4 kinds hp leaf_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia|reflexivity]].
Qed.
Theorem tracked_allocating_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YfG live child ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros M B Site Pool Buf Valid Data Descs RoomD N Len Ch Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia]. }
destruct(fresh_indexed_extension_data s t h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycg3 s t h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcYK start s t h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
split;[exact R|exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Yf4 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia|reflexivity]].
Qed.
Theorem framed_tracked_typed_split_edge(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr br child i idx name arr count:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->child<>br ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ybbo idx name,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros P In Kind V T Low Small I Br Ch Ne Data Desc Room E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbS s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&Cell&Away).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(W:forall a,memory t a=if decide(a=slot_address br i)then Word child else memory s a)by(intros;destruct(decide _)as[->|N];[exact Cell|exact(Away _ N)]).
exact(tracked_write_indexed_child s t h hp live kinds br(32+i*8)child arr count Blocks In ltac:(lia)ltac:(rewrite Kind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[exact In|right;rewrite Kind;exists i;auto])Ne W Data Desc Room ltac:(specialize(Above br In);lia)).
Qed.
End QaUW.
Module QaUX.
Import QaOG QaTo QfB Qgn QaRn Q0y QaD.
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
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 Qaa.
Import Parameters.
Import Qp9 QmQ Qgn QaO Qf1.
Import QaX QAd QbJ Qf1.
Import asm.
Import QBh QAd QaLh QEv QaRn QaOL QaMH QyZ QPO QaPV QaUW QaUE QaU9 Qf8 QaSr QaSo QaOI.
Theorem framed_tracked_typed_old_suffix_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJV s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->Yeb s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJV,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Data Desc Room Run.
let q:=eval hnf in YcJV in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybbo(YcJT(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yeb s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Y8I _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof((YcVM track)start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(tracked_allocating_typed_extension start en u h hp live kinds(seg+off)%w(sl-off)%w child arr count val M B Enter Pool Suf Valid Data Desc Room N L C Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbs after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct((Ycbt track)after fin h nh more ks hdr br hp i(YcJT(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkH(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(YcJT(strlit "seg"))(strlit "ex")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_suffix_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJW s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Yeb s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJW,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Data Range Desc Room Run.
let q:=eval hnf in YcJW in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybbo(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yeb s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Y8I _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct((YcXB track)start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(tracked_allocating_typed_leaf start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size arr count val M B Enter Pool Suf Range Data Desc Room N L P Len Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct((Ycbt track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkH(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_split_side(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJU s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Yeb s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJU,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V Data Range Descs Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Ymd u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrb _ _ _ _ G)in Choice.
destruct(tracked_typed_terminal_post en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size arr count Pool In Kind BrE Pe Ve Data Range Descs Room Choice)as(nh&more&ks&Pf&Du&Vu&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 9|exact((YcVH track)en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ym2 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YvJ _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Ycbs en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJT(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya1 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YIu _ _ inner z(YJ _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact((framed_tracked_typed_new_suffix_leaf track)start inner last h hp live kinds hdr br rk rl pl i ptr size arr count M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Data Range Descs Room Alloc).
Qed.
End QaUX.
Module QaUY.
Import QaOG QaTo QaPY QaMB.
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
Import QaO QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaO Qf1.
Import QaX QAd QbJ QXt Qf1.
Import asm.
Import QaLf QMc QBh QXt QdA QAd QaLg QaLh Q0y QaD QaLj QaRn QyZ QPO QaUW QaUX QaU9 QaSr Qf8 QaSo QaU3 QaU0 Qac.
Definition framed_tracked_typed_suffix_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcJS s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->Yeb s h hp live kinds seg sl ->Yeb s h hp live kinds rk rl ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->child<>br ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJS,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Theorem framed_tracked_typed_suffix_update_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_suffix_update track)start h hdr arr count.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem Ne Data Range Desc Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:Ydo u h hp live kinds/\indexed_node_data u h live kinds/\Yg5 u arr h count/\(Yj2 track)u hdr/\forall k l,Yeb s h hp live kinds k l ->Yeb u h hp live kinds k l).
{ destruct(YcJZ start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Ycbs en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct((Ycbt track)en u h hp live kinds hdr br child i(YcJT(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_).
destruct((framed_tracked_typed_split_edge track)en u h hp live kinds hdr br child i(YcJT(strlit "seg"))(strlit "child")arr count Pool Live Kind Valid Tab Low Small Id Be Ce Ne Data Desc Room Put)as(Du&Vu);auto 6.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto 6. }
destruct First as(Pu&Du&Vu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybf k direct Fd _ _ _ Direct I);exact H).
assert(Second:tracked_retained_typed_root u z h hp live kinds br branch_block arr count/\(Yj2 track)z hdr).
{ destruct(YcJZ start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact((framed_tracked_typed_old_suffix_wrap track)start u z h hp live kinds hdr br child seg sl pl arr count M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Du Vu Room Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 9|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Dz&Vz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Different H;unfold Ya;rewrite(Ybf k wrap Fw _ _ _ Wrap I),(Ybf k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct((framed_tracked_typed_new_split_side track)start z fin h nh more ks hdr br rk rl pl ptr size arr count ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Dz Range Vz Room Last)as(R& (nh2&final&tags&Pf&Df&Vf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Bf|split;[exact Kf|split]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
Theorem framed_tracked_typed_extension_split_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJR s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds rk rl ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJR,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem Data Range Desc RoomD E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yw2 s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yw2 a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yw2 b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YJ _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YMy start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&Lo&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(fresh_indexed_branch_data en u h hp live kinds val(path_mapped _ _ _ _ M Enter)H0(conj Lo Cap)Al Blocks Data Alloc)as(_&Du).
pose proof(YaGo en u hp val Code H0 Cap Al Alloc)as Fresh0.
pose proof(Ycg3 en u h hp arr count 176 val Fresh0 Desc RoomD ltac:(lia))as Vu.
destruct(YaGo en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:(Yj2 track)u hdr)by(apply((Y6A track)en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKX start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXH s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfG live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfG live child)in Edge.
set(nh:=Yac hp(n2w 176));set(more:=fun x=>live x \/x=hp);set(ks:=Yf4 kinds hp branch_block).
assert(Pu:Ydo after h nh more ks)by exact New.
assert(BrLive:more hp)by(right;reflexivity).
assert(BrKind:ks hp=branch_block)by(unfold ks,Yf4;destruct(decide _);congruence).
assert(Grow:forall x,live x ->more x/\ks x=kinds x).
{ intros x X;split;[left;exact X|unfold ks,Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp X);pose proof(YkH(kinds hp));lia|reflexivity]]. }
pose proof Keep as Preserve.
assert(Ne:child<>hp)by(intro Eq;subst child;destruct Edge as[Z0|I0];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp I0);pose proof(YkH(kinds hp));lia]).
assert(NewChild:YfG more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct((framed_tracked_typed_suffix_update_closed track)start h hdr arr count M B Low after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Ne Du Range Vu RoomD Tail)as(R& (endhp&finlive&finks&Pfin&Dfin&Vfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|]]];split;[exact Mem|split;[exact Rkind|split]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QaUY.
Module QaUZ.
Import QaOG QaTo.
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
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaM QbJ QRu Qf1.
Import QaLd QaOL QyZ QPO QaUW QaU9 QaSr.
Theorem framed_tracked_typed_split_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr seg pl br arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJP s ->Ydo s h hp live kinds ->Yeb s h hp live kinds seg pl ->live br ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJP,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\(r=br \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br Data Desc Room E.
let p:=eval hnf in YcJP in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yqi _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof((YcVM track)start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(tracked_allocating_typed_extension start en z h hp live kinds seg pl br arr count v M B Enter Pool Buf(or_intror In)Data Desc Room N L C Run)as(-> &Post).
exists hp,extension_block;split;[reflexivity|split;[right;reflexivity|exact(conj Post Tz)]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMc _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[left;reflexivity|split;[exists hp,live,kinds;auto 9|exact Tab]]].
Qed.
End QaUZ.
Module QaUa.
Import QaOG QaTo.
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
Import QaB QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB Qf1.
Import QaX QAd QbJ Qf1.
Import QaLc QaLd.
Import asm.
Import QaLf QaMH QaPY QPO QyZ QaUY QaUZ QaU9 QaSr Qf8.
Theorem framed_tracked_typed_extension_mismatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJL s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds key len ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJL,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining Data Range Desc Room E.
let p:=eval hnf in YcJL in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJP,s)=(None,t))in E.
pose proof(YHV _ _ _ _ _ s t E)as Tick.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJR,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct((framed_tracked_typed_extension_split_body track)start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size arr count v M B Site Pool In Kind(Y8I s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Data Range Desc Room Run)as(-> & (nh&more&ks&Pz&Dz&Vz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJP after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXH s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((framed_tracked_typed_split_wrap track)start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(YcKn s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r&tag&R&Age& (endhp&final&tags&Pfin&Dfin&Vfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End QaUa.
Module QaUb.
Import QaOG QaTo.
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
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaO Qf1.
Import QaX QAd QbJ QyZ QPO Qgq.
Import QaMJ QaPe QaPf QaRH QaMR QaLc Qyj Qba Qa6J QaUa QaU9 QaUH Qf8 QaSr.
Theorem framed_tracked_typed_insert_extension(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb0v s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds key len ->Ya s(strlit "node")node ->YkA s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb0v,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj2 track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfG live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T Data Range Desc Room E.
destruct(YcJO start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbJ _ _ _ _ Site),(YbJ _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qyj.reached_byte_order _ _ _ _ Site),(Qyj.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YQU s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:(Yj2 track)en hdr)by(apply((Y6A track)s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct((YcaI track)en fin h hp live kinds hdr node(YJ _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(tracked_indexed_memory_frame s en h live kinds arr count Mem Data Desc)as(De&Ve).
destruct((framed_tracked_typed_extension_mismatch track)start en fin h hp live kinds hdr node key len level seg sl pl ptr size arr count M B Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen De Range Ve Room Run)as(r&tag&R&Age& (nh&more&ks&Pf&Dfin&Vfin&Hit&Kr&Grow&Buff) &Tf).
destruct(YQU fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybf(strlit "go")YcJL eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split;[exact Age|split]]].
+destruct(tracked_indexed_memory_frame fin t h more ks arr count RetMem Dfin Vfin)as(Dend&Vend).
exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Dend|split;[exact Vend|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]]]].
+apply((Y6A track)fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QaUb.
Module QaUc.
Import QaOG QaTo.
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
Import QaZ QaB QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qgn QaB QFT Qf1.
Import QaX QAd QbJ Q6A QPO QaMJ Qf1 Qa6F QP6 Qsy QaOv QaMR QFT QaR3 QaQs QaLb QaFh QaUb QaU9 QaUH Qf8 QaSr QaUJ QyZ.
Theorem framed_tracked_typed_extension_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yq5,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj2 track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in Ydo t h hp live kinds/\(Yj2 track)t hdr/\Yeb t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfG live child/\ indexed_node_data t h live kinds/\Yg5 t arr h count/\forall a,YYe live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Desc Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGN en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y1U;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWD track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ym2 _ _ _ _ T1),(Yrb _ _ _ _ T2)in Choice.
assert(Args:YkA u key len level ptr size)by(unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Hi;pose proof(w2n_lt hp)as Cap.
pose proof(YcgD en u h arr count node C Ne Desc Room ltac:(specialize(Above node In);lia)ltac:(rewrite Kind in Hi;change(w2n node+56<=w2n hp)in Hi;lia)W)as Vu.
destruct((framed_tracked_typed_insert_extension track)start u z h hp live kinds hdr node key len level ptr size arr count M B Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Du Range Vu Room Choice)as[(r&tag&R&Done&Age& (nh&more&ks&Pf&Dz&Vz&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[apply Ycw;[discriminate|exact Done]|split;[exact Age|split;[exists nh,more,ks;split;[exact Pf|split;[exact Dz|split;[exact Vz|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]]]|exact Tf]]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YQU u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:(Yj2 track)z hdr)by(apply((Y6A track)u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
destruct(tracked_indexed_memory_frame u z h live kinds arr count Mem Du Vu)as(Dz&Vz).
right;cbv zeta;change(memory(YcU s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply Ycw;[discriminate|exact R]|split;[apply Ycw;[discriminate|exact On]|split;[apply Ycw;[discriminate|exact Ns]|split;[apply Ycw;[discriminate|exact Nc]|split;[exact Valid|split;[exact Dz|split;[exact Vz|]]]]]]]]]].
intros a Hit;destruct(Ybi4 en u node C Ne W)as(_&Away).
pose proof(YcJK(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcZx _ _ _ Hit))as Out;apply Away;unfold Ybu5 in Out;tauto.
Qed.
End QaUc.
Module QaUd.
Import QaOG QaTo QaSo QyZ.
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
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F Qa6G QdP QbB QaQq QaMR QyZ QaRG.
Import Logic.FunctionalExtensionality.
Import QaUV QaUc QaUQ QaUH QaQq QaSr.
Theorem framed_tracked_typed_extension_rows_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count.
Proof.
intros M Base s t hp live kinds root oldslot node key len level ptr size At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof((framed_tracked_typed_extension_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yq5 eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off&Age& (nh&more&ks&Pz&Dz&Vz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&Dz&Vz&OldCells)].
- destruct((YcaG track)z fin h nh more ks hdr root oldslot r C Pz Tz Low(YcaF _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
assert(EndData:indexed_node_data fin h more ks/\ Yg5 fin arr h count).
{ destruct Parent as[Zero|(_&parent&Pin&Link)].
- subst oldslot;destruct(YcZC z fin r C(proj1 Sz)R Tail)as(_&Mem&_);exact(tracked_indexed_memory_frame z fin h more ks arr count Mem Dz Vz).
- destruct(Grow parent Pin)as(LiveP&Kp);assert(Apart:r<>parent).
{ intro Eq;subst r;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks parent Pin);pose proof(YkH(kinds parent));lia. }
assert(Link2:YcgE(ks parent)parent oldslot)by(rewrite Kp;exact Link).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent oldslot r arr count C Pz Tz Low LiveP Link2(or_intror Hit)Apart(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_);exact(conj Df Vf). }
destruct EndData as(Df&Vf).
left;exists pub;split;[repeat(apply Ycw;[discriminate|]);exact(Go _ Off)|split;[repeat(apply Ycw;[discriminate|]);exact Res|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror Live)))|exact(conj Vf Tf)]]].
- destruct((YcaG track)z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
assert(EqMem:memory fin=memory z)by(apply functional_extensionality;exact Same).
destruct(tracked_indexed_memory_frame z fin h live kinds arr count EqMem Dz Vz)as(Df&Vf).
right;split;[|exact(conj Df Vf)];set(next:=(node+n2w 48)%w)in*;set(child:=theWord(memory z next))in*.
exists pub,next,child;split;[exact Live|split;[repeat(apply Ycw;[discriminate|]);exact Res|split;[exists node;split;[exact In|left;auto]|split;[repeat(apply Ycw;[discriminate|]);exact Sf|split;[exact Valid|split;[repeat(apply Ycw;[discriminate|]);exact Cf|split]]]]]].
+change(memory fin next=Word child);rewrite Same;unfold child;destruct(memory z next);reflexivity.
+split;[repeat(apply Ycw;[discriminate|]);exact(Go _ On)|exact(conj Pf(conj Tf(Bf _ _ Bz)))].
Qed.
Definition tracked_typed_extension_rows_closed `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_extension_rows_closed true pair_check F.
End QaUd.
Module QaUe.
Import QaTo.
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
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QaMR QRu Qf1 QdP QaL0 QaLs QaUL QaUM QaMU Qf8 QaTc QaTx QaTt.
Local Opaque guestAst Yi evaluate.
Theorem tracked_typed_leaf_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(YcLE start s t h node M B At H Old Own Cell Nz Tag E)as(q&Hq&Q&Tree).
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)vp vl)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:Yeb entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_insertion start entry z h hp live kinds node key len(n2w 0)vp vl arr count v M B Visit N Pool In Kind Nz Buf0 Keys Data Range Descs Room Run)as(r& -> &Flds&Vz).
assert(R:Ya(set_var(strlit "root")(ValWord r)(set_locals(locals s)z))(strlit "root")r)by reflexivity.
unfold Ya in Q,R;rewrite R in Q;injection Q as<-.
exists r;exact(conj Hq(conj R(conj(join_returned_node_fields _ h r Tree Flds)Vz))).
Qed.
End QaUe.
Module QaUf.
Import QaOG QaTo.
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
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QdM.
Import QaQs QaMR QPO QaR0 QyZ QaUV QaUT QaUU QaTt QaSr Qf8 QaRG.
Definition YcgF {F}(s:state 64 F)(live:word64->Prop)(kinds:word64->trie_block_kind)(root slot node:word64):= (slot=n2w 0/\live node/\node<>n2w 0/\(kinds node=extension_block \/kinds node=branch_block)) \/ (live root/\YYe live kinds slot/\memory s slot=Word node/\YfG live node).
Theorem framed_tracked_typed_cursor_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->YcgF s live kinds root slot node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M B Ext At Pool Cursor N Sl R Buf Keys Bound Low T Data Range V Room E.
assert(Par:slot=n2w 0 \/(live root/\YYe live kinds slot/\memory s slot=Word node))by(destruct Cursor as[(Z&_)|(Live&P&Cell&_)];auto).
assert(ExtPar:insertion_parent live kinds root slot/\(slot=n2w 0 \/memory s slot=Word node))by(unfold insertion_parent;tauto).
assert(Non:live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count).
{ intros I Nz[K|K].
- exact(Ext s t hp live kinds root slot node key len level ptr size At Pool I K Nz N Sl R(proj1 ExtPar)(proj2 ExtPar)Buf Keys Bound Low T Data Range V Room E).
- exact((framed_tracked_typed_branch_outcome track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool I K Nz N Sl R Par Buf Keys Bound Low T Data Range V Room E). }
destruct Cursor as[(_&I&Nz&K)|(Live&Parent&Cell&Ch)];[exact(Non I Nz K)|].
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact((framed_tracked_typed_interior_null_row track)start s t h hp live kinds hdr root slot key len level ptr size arr count M B At Pool Live N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
- destruct Ch as[Z|I];[contradiction|];destruct(kinds node)eqn:Kind.
+destruct Data as(_&_&Edges);specialize(Edges node I);rewrite Kind in Edges;contradiction.
+left;exists root;exact((framed_tracked_typed_interior_leaf_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M B At Pool Live I Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
+apply Non;auto.
+apply Non;auto.
Qed.
Theorem framed_tracked_typed_insert_loop(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->YcgF s live kinds root slot node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yev Ydw,s)=(None,t) ->exists r,Ya t(strlit "result")r/\typed_returned_node t h r/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M B Low Ext s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Pool Table Cursor Buf Keys Bound Data Range Desc Room E.
assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yev Ydw)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZs start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydw=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydw Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd P T(or_intror(conj Vpub(conj Slot(conj Link Ch))))KeyB(conj K(conj L(conj Lv(conj V Size))))Fit Du Range Vu Room E).
Qed.
End QaUf.
Module QaUg.
Import QaOG QaTo.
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
Import QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QaLs QPO QRu Qf1 QaMR QmA QdP Qa6R QdM Qa1 QfB QaUf QaUV QaTt QaSr Qf8 QaUM QaTc.
Theorem framed_tracked_typed_internal_insert_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len ptr size arr count ret hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->Yeb s h hp live kinds key len ->YkA s key len(n2w 0)ptr size ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M B Low Ext At Nd Pool In Nz Kind Buf Keys Table Data Range Desc Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkA entry key len(n2w 0)ptr size)by(unfold entry,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_tracked_typed_insert_loop track)start h hdr arr count M B Low Ext entry u hp live kinds(n2w 0)(n2w 0)node key len(n2w 0)ptr size Site eq_refl eq_refl eq_refl N Pool Table(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Loop)as(r&R&Ready&Vz&Tab).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
Import QaL0 QaLs.
Local Opaque guestAst Yi evaluate.
Theorem framed_tracked_typed_internal_insert_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->(framed_tracked_typed_extension_row track)start h hdr arr count ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as T;destruct Tag as[Z|Z];rewrite Z in T;destruct(kinds node);try discriminate T;auto).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)vp vl)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:Yeb entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct((framed_tracked_typed_internal_insert_body track)start entry z h hp live kinds node key len vp vl arr count v hdr M B Low Ext Visit N Pool In Nz Kind Buf Keys Table Data Range Descs Room Run)as(r& -> &TypedR&Vz&_).
exists r;split;[|split;[|exact(conj TypedR Vz)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Definition tracked_typed_internal_insert_update `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_internal_insert_update true pair_check F.
End QaUg.
Module QaUh.
Import QaTo QaU8.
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
Import QmQ Qtu Qan QaP.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QbJ Qtu QyZ Qf1 Qgn QdP QZe QaL0 QaLs QcG Qf8 QaTc QaTt.
Local Opaque guestAst Yi evaluate.
Import QaUd QaUg QaUe.
Theorem tracked_positive_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKC s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->len<>n2w 0 ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(YwN,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Low Table Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym2 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YmH]in Tag;intuition congruence. }
exact(tracked_typed_internal_insert_update start s t h old ptr len arr n hdr M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Low Table(tracked_typed_extension_rows_closed start h hdr arr n M B)Run).
Qed.
End QaUh.
Module QaUi.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QI5 QaP QaS QHd.
Import Parameters.
Import Quf QmQ Qf1.
Import QaX QAd QbJ Quf Qtu.
Import Qa1 QaD QaN QZe QyZ QUa QaLs.
Import QaOq QaOl QaS QaTs QaTc QaTd QaTt QaTv QaTw QD9.
Local Opaque guestAst Yi evaluate.
Lemma structural_typed_handle {F}(s:state 64 F)h:typed_root_handle s h ->Y7E s h.
Proof.
intros(hp&root&live&kinds& (out&dst&sec&Hp&O&D&Room&Low&Key&Above&Sec&Blocks&Graph&Paths&High) &_&Cell&In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import QaUh.
Theorem tracked_positive_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->tracked_descriptor_setter_effect start lower.
Proof.
intros M B s t h hdr arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size Below(out&dst&O&D&OL&DL)Order Table E Time.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcI0 _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJs start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycfs start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgG out<=w2n arr)by(unfold YgG;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcEf start s M B At)as(hp&argn&P&Cap&_).
assert(Credit:YaK(w2n hdr)(globals s)).
{ destruct Own as(p&o0&d0&root&sec&live&kinds&Ptr0&_&_&Room&_);rewrite P in Ptr0;injection Ptr0 as<-;exists hp;split;[exact P|lia]. }
pose proof(YcWB start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(YcW5 start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC4 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFV en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKC(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(tracked_positive_typed_setter_arm start row before h hdr arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcJr row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Below T Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_typed_indexed_root before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
Definition positive_descriptor_setter {F} := @tracked_positive_descriptor_setter Ycfm F.
End QaUi.
Module QaUj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qai.
Import Qaw Qah QaN QaTl QyZ QaTn QaTs QaUi.
Theorem validated_descriptor_builder input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(descriptor_rows_build input ctxt s0 k hdr lower D Prior Saved).
apply(descriptor_rows_via_setter input ctxt s0 k hdr lower D);apply positive_descriptor_setter.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)].
- exact(Yab _ _ _ D).
Qed.
End QaUj.
Module Qil.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QbJ QaT.
Import SourceSemantics.
Import QUo.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qai Qae QhY QhB Qgq QhG Qfh QaTm QaTl QaUj Qh4.
Theorem YcgG input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaK(w2n hdr)(globals pre) ->Ycz pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->Yn pre mark ->eval pre(Ykf(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykf(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->YxY start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->exists b,reached indexed_transactions pre Yxx b/\ evaluate(Yxx,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaK(w2n hdr)(globals b) /\Ycz b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved EndTime;eapply(Ycfl input ctxt s0 k pre last hdr dst wd arr n mark ret lower D);try eassumption.
exact(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved).
Qed.
Theorem YcgH input ctxt s0 k s t hdr wd(n:N)ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yxx s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->eval s(Ykf(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yxx s YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\Ycz u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved E Cut;eapply(Ycfj input ctxt s0 k s t hdr wd n ret lower D);try eassumption.
exact(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved).
Qed.
End Qil.
Module QiB.
Import QaW QhB Qai Qaa.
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
Import Qaw QU Qaa QcG Qec Qac Qhp Qic QgU Qit Qh1 Qiv Qio Qh5 Qiw Qil QhG QhJ Qfh QgJ Qan.
Theorem YcgI input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists b last wd,reached Ygh en Yxx b/\evaluate(Yxx,b)=(Some(panSem.Return ret),last) /\ Ya b(strlit "wr")wd/\w2n hdr<=w2n wd/\w2n wd+32<=w2n Yy/\YaK(w2n hdr)(globals b) /\Ycz b hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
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
destruct(YcgG input ctxt s0 k pre last hdr dst wd arr n mark ret lower D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved ltac:(lia))as(b&Path&Rest&Out&CreditB&Tab).
exists b,last,wd;split;[exact(reached_trans _ _ _ _ _ _ To Path)|auto 8].
Qed.
End QiB.
Module QaUk.
Import QaO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QhI.
Import string.
Import mlstring.
Import Ast.
Import QT Qw2 QdM QU Qad Qaa QhI QdB.
Theorem YcgJ {F}(s t:state 64 F)arr n:mapped s ->w2n arr<=w2n Yy ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")n ->Ya s(strlit "i")(n2w 0) ->evaluate(While(fst Yams)Yhf,s)=(None,t) ->w2n n<=2147483648.
Proof.
intros M Cap Ar Nn I Run;destruct(N.le_gt_cases(w2n n)2147483648)as[Ok|Big];[exact Ok|exfalso].
assert(No:forall fuel(st:state 64 F)i,clock st=fuel ->i<=2147483648 ->mapped st ->Ya st(strlit "slice_arr")arr ->Ya st(strlit "n")n ->Ya st(strlit "i")(n2w i) ->evaluate(While(fst Yams)Yhf,st)=(None,t) ->False).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i<- Small Map A N J E.
assert(G:eval st(fst Yams)=Some(ValWord(n2w 1))).
{ change(eval st(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 1)));cbn[eval];rewrite J,N;cbn[asm.word_cmp ValWord].
assert(L:((n2w i:word 64)<+n)%w=true)by(apply WORD_LO;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]);rewrite L;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yhf,dec_clock st))as[[o|]u]eqn:Row;[pose proof(YfQ Yhf eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E|].
destruct(N.eq_dec i 2147483648)as[->|Less].
- destruct(Yamu(dec_clock st)u Map Row)as(w&Read&Range).
unfold Yamt,dec_clock in Read;rewrite eval_set_clock in Read;rewrite(Yvc _ _ _ _ _ 16 A J)in Read;injection Read as<-.
unfold YgW in Range;rewrite word_mul_n2w,Yo in Range;change heapEnd with 33806089704 in Range;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia.
- pose proof(YhZ(strlit "i")Yhf 1 eq_refl(dec_clock st)(n2w i)J)as Step;rewrite Row,word_add_n2w in Step.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock st-1)in Drop.
apply(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(YI _ _ _ _ Row Map));try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhf eq_refl _ _ _ Row Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhf eq_refl _ _ _ Row Logic.I);exact N. }
exact(No(clock s)s 0 eq_refl ltac:(lia)M Ar Nn I Run).
Qed.
End QaUk.
Module QaUl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaKv QQ QbJ QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QBh QyZ QnV Q0y Qaz QaOV QaKv QaUk QMc.
Theorem YcgK {F}(s t:state 64 F)arr n ret:mapped s ->w2n arr<=w2n Yy ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")n ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->w2n n<=2147483648.
Proof.
intros M Cap A N Run;pose proof(reached_root(Yh guestFn_build_mpt_indexed)s)as At.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&z&last&_&_&_&_&_&Site&Tail&_).
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs2&body2&ls2&rt2&val2&z2&last2&_&_&_&_&_&Init&Body&_).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final& [= <-] &_&To&Phase&_).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in*end.
change(evaluate(Seq Ytb index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
destruct(Qaz.YdE Ytb _ head final ret(fun x y v X=>YfQ Ytb eq_refl x y _ X)Phase)as(post&Loop&_).
assert(Args:Ya head(strlit "slice_arr")arr/\Ya head(strlit "n")n).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(YcgJ head post arr n(path_mapped _ _ _ _ M To)Cap(proj1 Args)(proj2 Args)eq_refl Loop).
Qed.
End QaUl.
Module QiC.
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
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QQ QbJ QaT Qah Qac.
Import SourceSemantics.
Import QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qaz Qai QhB Qgq Qh4 QaSh QhG QaTe QhJ.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y5n entry mark arr n ->(0<n ->YxY start hdr arr) ->matched_builder_result entry hdr lower.
Import QaUl QaSh Qil.
Theorem YcgL input ctxt s0 k s t hdr wd ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yxx s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycz s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yxx s YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\Ycz u hdr.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved E Cut.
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
apply(YcgH input ctxt s0 k s t hdr wd(w2n count)ret lower D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QiC.
Module QaUm.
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
Import QN QT QU QaN Qbc QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD Qad Qae QaLP.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaH3 Qw4 QaLS QaH6 Qa39 QaF2 Qkj Qlv QrZ.
Theorem YcgM input(start s t:state 64 HostMemory)base scratch hash ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\YcJ3(memory t)si fin hash.
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Yacm Y1p s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start Y1p a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0X(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(YcJ8 input start a t base scratch hash ret M Ra ltac:(unfold Yn;rewrite(Yc0W s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0W s a _(proj1 Ms)Pre);exact Sc)Gap Low Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YcgN input(start s t:state 64 HostMemory)base scratch hash:mapped start ->reached QG.entry_call start YgX s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YgX,s)=(None,t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\Ya t(strlit "si")si/\YcJ3(memory t)si fin hash.
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold YgX in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Ybqt L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(YcgM input start en u base scratch hash rv M At Hp Sc Gap Low Fit Al O H Dom Run)as(fin&Hz&Bound&Eq&Layout);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply YaT|exact Layout].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y9E Ya1a);[reflexivity|exact E].
Qed.
End QaUm.
Module QaUn.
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
Import QN QT QU QaN QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac Qad Qae QaLP.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaUm QaHC QaHD QaHB QaHA Qah Qaw Qv3 Qpq QvI Qbo QaHk QaHj Qag.
Local Opaque guestAst evaluate_decls.
Theorem YcgO input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->exists base scratch fin,Yn s base/\w2n scratch+32<=w2n base/\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\Yn t fin/\w2n fin<=w2n Yy/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\YcJ3(memory t)si fin scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Yc0o start s YgX M Base(Yc0h _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0y start s YgX M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0x HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrE _ _ _ D))).
destruct(Yc3S start s YgX M Base(Yc3Q _ _ D)eq_refl At)as(hash&Sh&h&Hh&Floor&_).
rewrite Hp in Hh;injection Hh as<-.
destruct(YcgN input start s t base scratch hash M At Hp Sc Low Floor Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(YajD _ _ _ _ At)(Yall guestAst _ s0 D))Run)as(fin&Ht&Bound&Si&Hash).
destruct length_path_checks as(_&Post&_).
assert(Keep:FLOOKUP(globals t)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk"))by(exact(Yap _ _ Post(YgX,s) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)).
exists base,hash,fin;split;[exact Hp|];split;[exact Floor|];split;[exact(eq_trans Keep Sh)|];auto.
Qed.
End QaUn.
