From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0022 ProofBatch0030 ProofBatch0031 ProofBatch0047 ProofBatch0005 ProofBatch0004 ProofBatch0014 ProofBatch0049 ProofBatch0035 ProofBatch0009 ProofBatch0001 ProofBatch0040 ProofBatch0038 ProofBatch0041 ProofBatch0045 ProofBatch0033 ProofBatch0013 ProofBatch0044 ProofBatch0007 ProofBatch0032 ProofBatch0019 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0028 ProofBatch0023 ProofBatch0017 ProofBatch0025 ProofBatch0034 ProofBatch0039 ProofBatch0043 ProofBatch0042 ProofBatch0037 ProofBatch0046 ProofBatch0048 ProofBatch0036.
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

Module Qa2Q.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import alignment.
Import QaU2 QaU3 QaJ7 QaCx QL0 QnY Qaqg Qad QbY QwB QO8 QaL.
Definition YblE {F}(s:state 64 F)fr hp live kinds:=
Yc7N s fr hp 0 /\((n2w 0<+Ya27(memory s)fr)%w=true ->
let a:=byte_align(Ya26(memory s)fr)in w2n YF<=w2n a /\~Yvg live kinds a).
Lemma YcC2 {F}(s t:state 64 F)fr hp next live kinds:
YblE s fr hp live kinds ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
holds(YeuS(memory s)fr)(memory t) ->YblE t fr next live kinds.
Proof.
intros(Saved & Safe)Grow Dom Be Snapshot;split;[exact(YkYH s t fr hp next 0 Saved Grow Dom Be Snapshot)|].
assert(F24:memory t(fr+n2w 24)%w=memory s(fr+n2w 24)%w)by(apply Snapshot;left;cbn;auto).
assert(F32:memory t(fr+n2w 32)%w=memory s(fr+n2w 32)%w)by(apply Snapshot;left;cbn;auto).
unfold Ya27,Ya26;rewrite F24,F32;exact Safe.
Qed.
Theorem YiLC {F}(s t:state 64 F)h hp next live kinds node q fr:
mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->YdT s h hp live kinds ->
live node ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->
YbY s Yc3 Yc2 YF ->YN2 s q node ->
YblE s fr hp live kinds ->evaluate(YGn,s)=(None,t) ->YblE t fr next live kinds.
Proof.
intros M Top Nd Pool In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved & Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YcC2 s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]].
- apply(Yf9u s t h hp live kinds node q M Top Nd Pool In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(Safe Pos)as(Above & Disj);apply(YcQk s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf & len & f & Buf & Len & _ & _ & Size & _).
unfold Ya27 in Pos;unfold Ya26;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
End Qa2Q.

Module Qdkw.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import Parameters.
Import Qa2Q QaJ7 QaCx Qa6r Qa2H Qa1E QoA QaCZ Qaw QwB QO8 QaL Qad.
Theorem YhJn {F}(s t:state 64 F)fr node hp fp sp live kinds ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
eval s YaFD=Some(ValWord(n2w 2)) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
YjG(w2n hp)live kinds ->w2n YF<=w2n hp ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,Yo t next /\w2n hp+8<=w2n next<=w2n Yy /\YblE t fr next live kinds.
Proof.
intros M P Ord Fr Node Tag Low High Blocks Floor Run.
destruct(YeAB s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_intror eq_refl)Run)as(next & Next & Adv & Cap).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(Aligned:w2n(byte_align hp)=w2n hp).
{ destruct Ord as(_ & _ & _ & _ & _ & Al & _);apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;unfold byte_align;rewrite w2n_align;change(w2n hp/8*8=w2n hp);lia. }
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Apart:forall i,List.In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w).
{ intros i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;change(w2n Yy)with scratchStart in Cap;lia. }
destruct(YeAn s t fr node hp(n2w 2)0 ret M(proj1 P)Base Fr Node Tag(or_introl(conj eq_refl eq_refl))Apart Run)
as(len & f & Buf & Len & Pay & Size & First & _).
exists next;split;[exact Next|split;[lia|split]].
- exists hp,len,f;split;[exact Buf|split;[exact Len|split;[exact Pay|split;[exact First|split;[intros;lia|exact Size]]]]].
- unfold Ya27,Ya26;rewrite Buf,Len;cbn[theWord];intros _;split;[lia|].
intros(n & I & Range);pose proof(proj1 Blocks n I);lia.
Qed.
End Qdkw.

Module QaBh.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qa2Q Qak5 QnY QaCx QaF1 QL0 QwB Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Definition YOe {F}(s:state 64 F)fr node hp live kinds:=
match kinds node with
|hashed_block=>False|leaf_block=>YbY4 s fr node
|extension_block=>YblE s fr hp live kinds|branch_block=>memory s(fr+n2w 40)%w=Word(n2w 0)end.
Theorem YgU1 {F}(s:state 64 F)h hp fp sp fr node live kinds:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YdT s h hp live kinds ->
Ymw s h live kinds ->live node ->YbY s Yc3 Yc2 YF ->
YOe s fr node hp live kinds ->YN2 s fr node.
Proof.
intros M Ap Ord Pool Typed In Layout Saved;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & Work & _ & _ & _ & _ & Graph & _).
assert(Low:w2n YF<=w2n h)by(unfold Ygm in Work;pose proof(N.le_max_l(w2n YF)(w2n out+40));lia).
pose proof(YcT0 s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YOe in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply YgOd;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];
destruct Input as[(v & len & f & TL & _)|(st & pad & St & Pad & [Ext|(_ & Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c & tag & len & TE & _);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End QaBh.

Module Qdkx.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import Qdkw QaBh Qa2Q QnY QaX Qa1F QoA Qa1E Qpt QwB Qad Qaw QbP QaNO Qm1 QaHh QaC Qa2H QlP.
Theorem YhJj {F}(s t:state 64 F)fr node hp fp sp live kinds ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
memory s node=Word(YnA(kinds node)) ->Y40 s node hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
YjG(w2n hp)live kinds ->w2n YF<=w2n hp ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,Yo t next /\w2n hp<=w2n next<=w2n Yy /\YOe t fr node next live kinds.
Proof.
intros M Ap Ord Fr Node Kind Input Low High Blocks Floor Run.
assert(Tag:eval s YaFD=Some(ValWord(YnA(kinds node)))).
{ destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & _).
assert(V:v=ValWord(YnA(kinds node)))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Kind|exact Read]).
exact(eq_trans Read(f_equal Some V)). }
destruct(YcFc(Yh guestFn__node_rlp_begin)s t hp(Some(panSem.Return ret))ltac:(vm_compute;reflexivity)M(proj1 Ap)(proj1(proj2 Ord))Run Logic.I)as(next & Next & Grow).
exists next;split;[exact Next|split;[exact Grow|]];unfold YOe;destruct(kinds node)eqn:K;cbn[YnA]in Kind,Tag.
- destruct Input as[(v & len & f & Leaf & _)|(st & pad & _ & _ & [(c & tag & len & Ext & _)|(_ & Br)])];try solve[rewrite Leaf in Kind;discriminate|rewrite Ext in Kind;discriminate];pose proof(proj1 Br)as GB;rewrite GB in Kind;discriminate.
- destruct Input as[(value & vlen & vf & Leaf & Before & Ptr & Len & Pd & Ld & First & Sep & Bound)|(st & pad & _ & _ & [(c & tag & len & Ext & _)|(_ & Br)]) ];try solve[rewrite Ext in Kind;discriminate].
+ exact(YfuJ s t fr node hp fp sp value vlen vf ret M Ap Ord Fr Node Tag Leaf Before Low High Ptr Len Pd Ld First Sep Bound Run).
+ pose proof(proj1 Br)as GB;rewrite GB in Kind;discriminate.
- destruct(YhJn s t fr node hp fp sp live kinds ret M Ap Ord Fr Node Tag Low High Blocks Floor Run)as(next' & H & _ & Saved).
unfold Yo in H;rewrite Next in H;injection H as <-;exact Saved.
- exact(proj1(Ygak s t fr ret Fr Tag Run)).
Qed.
End Qdkx.

Module Qdky.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import Qdkx QaBh Qp6 Qav QiQ QaCY QnY QwB Qaw Qad.
Theorem YfuG {F}(s t:state 64 F)kf kn fr node hp fp sp live kinds:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s kf fr ->Ya s kn node ->
memory s node=Word(YnA(kinds node)) ->Y40 s node hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
YjG(w2n hp)live kinds ->w2n YF<=w2n hp ->
evaluate(Call(Some(None,None))(strlit "_node_rlp_begin")[Var Local kf;Var Local kn],s)=(None,t) ->
exists next,Yo t next /\w2n hp<=w2n next<=w2n Yy /\YOe t fr node next live kinds.
Proof.
intros M Ap Ord Fr Node Kind Input Low High Blocks Floor Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & u & Args & L & Exec & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Fr,Node in Args;injection Args as <-.
rewrite(proj1 M)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbUy L)as(-> & -> & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fe:Ya en(strlit "fr")fr)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:Ya en(strlit "node")node)by reflexivity.
assert(Ie:Y40 en node hp)by(apply(Ybn0 s en node hp Input);intros;reflexivity).
destruct(YhJj en u fr node hp fp sp live kinds ret M Ap Ord Fe Ne Kind Ie Low High Blocks Floor Exec)as(next & Next & Grow & Data).
exists next;split;[exact Next|split;[exact Grow|]];unfold YOe in *;destruct(kinds node);exact Data.
Qed.
End Qdky.

Module QbWo.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 Qaqg QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QiQ QoS Qa2H.
Import Qpt.
Import QnY Qp6.
Import Qoz.

Import Qdky QaBh Qakw QwB Qad QnI Qan.
Theorem Yh06 {F} (s t:state 64 F)q parent node hp fp live kinds:
mapped s ->YaL s hp fp q ->YbK hp fp q ->Ya s(strlit "cf")q ->
Ya s(strlit "top")parent ->Ya s(strlit "child")node ->w2n q+48<=scratchEnd ->Y40 s node hp ->
YjG(w2n hp)live kinds ->live node ->memory s node=Word(YnA(kinds node)) ->w2n YF<=w2n hp ->
evaluate(YbeJ,s)=(None,t) ->exists next,Yo t next /\w2n hp<=w2n next<=w2n Yy /\YOe t q node next live kinds.
Proof.
intros M P O Cf Top Child Room Input Blocks In Tag Floor Run;destruct(YdmR s t q parent node Cf Top Child Run)as(u & Tail & L & G & C & Mem).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _);pose proof(evaluate_invariants _ _ _ _ Tail)as(Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs s)by congruence.
assert(Mu:mapped u)by(split;[rewrite C;apply M|rewrite Dom;apply M]).
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
pose proof O as Bounds;destruct Bounds as(_ & Fit & Low & Order & _).
assert(InputU:Y40 u node hp).
{ apply(Ybn0 s u node hp Input Dom ltac:(congruence));[intros;rewrite G;reflexivity|].
intros a Below;rewrite Mem;apply QiQ.YdyP;[exact End|left;lia]. }
destruct(Ya3 _ _ _ _ Tail)as(v & Call & Assign).
assert(Kind:memory u node=Word(YnA(kinds node))).
{ rewrite Mem,QiQ.YdyP;[exact Tag|exact End|left;pose proof(proj1 Blocks node In);pose proof(Yoo(kinds node));lia]. }
destruct(YfuG u v(strlit "cf")(strlit "child")q node hp fp q live kinds Mu
ltac:(unfold YaL;rewrite G;exact P)O ltac:(unfold Ya;rewrite L;exact Cf)ltac:(unfold Ya;rewrite L;exact Child)Kind InputU ltac:(lia)Room Blocks Floor Call)as(next & Hp & Grow & Data).
destruct(YcU _ _ _ _ Assign)as(value & _ & ->);exists next;split;[exact Hp|split;[exact Grow|]].
unfold YOe in *;destruct(kinds node);exact Data.
Qed.
Theorem Ye2U {F} (s t:state 64 F)fr node hp fp live kinds:
mapped s ->YaL s hp fp fr ->YbK hp fp fr ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
w2n fr+48<=scratchEnd ->Y40 s node hp ->YjG(w2n hp)live kinds ->live node ->memory s node=Word(YnA(kinds node)) ->w2n YF<=w2n hp ->
evaluate(Yats,s)=(None,t) ->
exists next,Yo t next /\w2n hp<=w2n next<=w2n Yy /\YOe t fr node next live kinds.
Proof.
intros M P O Fr Node Room Leaf Blocks In Tag Floor Run.
destruct P as(Hp & Fp & Sp);pose proof O as Ord;destruct Ord as(_ & Fit & Low & Order & _).
destruct(Ya3 _ _ _ _ Run)as(x & A & R1).
destruct(Ya3 _ _ _ _ R1)as(y & B & R2).
destruct(Ya3 _ _ _ _ R2)as(u & D & Call).
destruct(QiQ.header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx & Gx & Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(QiQ.header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly & Gy & My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(QiQ.header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu & Gu & Mu0).
assert(Mu:mapped u)by(exact(YP _ _ _ _ D(YP _ _ _ _ B(YP _ _ _ _ A M)))).
assert(G:globals u=globals s)by congruence.
assert(L:locals u=locals s)by congruence.
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Away:forall a,w2n a+8<=w2n hp ->forall i,i<=16 ->a<>(fr+n2w i)%w).
{ intros a H i I E;apply(f_equal w2n)in E;rewrite Yq in E by lia;lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a H;rewrite Mu0,My,Mx;destruct(decide _)as[E|_];[exfalso;exact(Away a H 16 ltac:(lia)E)|];destruct(decide _)as[E|_];[exfalso;exact(Away a H 8 ltac:(lia)E)|];destruct(decide _)as[E|_];[exfalso;exact(Away a H 0 ltac:(lia)E)|reflexivity]. }
assert(Dom:memaddrs u=memaddrs s)by(rewrite(proj2 Mu),(proj2 M);reflexivity).
pose proof(evaluate_invariants _ _ _ _ A)as(_ & _ & Ba & _);pose proof(evaluate_invariants _ _ _ _ B)as(_ & _ & Bb & _);pose proof(evaluate_invariants _ _ _ _ D)as(_ & _ & Bd & _).
assert(Input:Y40 u node hp)by(exact(Ybn0 s u node hp Leaf Dom ltac:(congruence)ltac:(intros;rewrite G;reflexivity)Same)).
assert(Kind:memory u node=Word(YnA(kinds node)))by(rewrite Same;[exact Tag|pose proof(proj1 Blocks node In);pose proof(Yoo(kinds node));lia]).
apply(YfuG u t(strlit "fr")(strlit "node")fr node hp fp fr live kinds Mu);try assumption;
try solve[unfold YaL;rewrite G;auto|unfold Ya;rewrite L;assumption|lia].
Qed.
End QbWo.

Module QbI3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qaw Qm1 QaNO QaS QbP QQ QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Definition fill_encoding_loop:=match YKD with Seq p _=>p|_=>panLang.Skip end.
Import QnY.
Import QbWn QbWo QaBh QwB Qan Qad.
Theorem YkLT {F}(s t:state 64 F)fr node hp fp live kinds ret:
mapped s ->YaL s hp fp fr ->YbK hp fp fr ->Y40 s node hp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
YjG(w2n hp)live kinds ->live node ->memory s node=Word(YnA(kinds node)) ->w2n YF<=w2n hp ->
evaluate(Yak9,s)=(Some(panSem.Return ret),t) ->
exists entry post next,reached Yak9 s fill_encoding_loop entry /\evaluate(fill_encoding_loop,entry)=(None,post) /\YmP entry fr[fr] /\
Yo entry next /\YOe entry fr node next live kinds /\memory entry(fr+n2w 16)%w=Word(n2w 0) /\memory entry(fr+n2w 8)%w=Word node /\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post /\(mapped s ->Y7 s ->Y7 entry /\YaG(w2n hp)(globals entry)).
Proof.
intros M ArenaPtr Ordered Input Fr Node Sp Hp Fit Low Room Blocks In Tag Floor Run;pose proof(proj1 M)as C.
destruct(YcM _ _ _ _ _ _ Run)as(x & A & R1).
destruct(YcM _ _ _ _ _ _ R1)as(y & B & R2).
destruct(YcM _ _ _ _ _ _ R2)as(u & D & R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_ =>
destruct(Ydl p _ _ _ _(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)R3)as(z & Call & Rest)end.
assert(Setup:evaluate(Yats,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(Yc0K _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack & Child & LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached Yak9 s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v & last & Read & _ & Hit & Body & ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as <-.
set(head:=set_var YbF(ValWord fr)z)in *.
change(evaluate(Seq fill_encoding_loop(Seq(Y0g(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as -> _;pose proof(YfQ fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaB(Y0g(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin & Release & End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Ycyy _ _ _ post fin scratch_release_decl Cp Release)as(mark & _ & _ & Mem & _).
destruct(Yly fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
destruct(Ye2U s z fr node hp fp live kinds M ArenaPtr Ordered Fr Node Room Input Blocks In Tag Floor Setup)as(next & Next & Grow & Data).
assert(Cur:memory head(fr+n2w 16)%w=Word(n2w 0))by(exact(Ye20 s z fr node hp C Fr Node Hp Fit Low ltac:(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup)).
assert(HD:YOe head fr node next live kinds)by(unfold YOe in *;destruct(kinds node);exact Data).
exists head,post,next;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Next|split;[exact HD|split;[exact Cur|split;[exact Child|split;[|split;[exact Mem|]]]]]]]]].
- exact(YdTB s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(Yc66 s z None Map Arena Setup Logic.I)|].
exists next;exact(conj Next Grow).
Qed.
End QbI3.

Module QbCi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG.
Import QnY Qp6 QbmV.
Import QbI3 QaBh Qad QwB Qan.
Theorem YgW2 {F}(origin:prog 64)(start s t:state 64 F)node hp live kinds ret:
Y40 s node hp ->mapped s ->Y7 s ->Yo s hp ->Ya s(strlit "node")node ->
YjG(w2n hp)live kinds ->live node ->memory s node=Word(YnA(kinds node)) ->w2n YF<=w2n hp ->
reached origin start(Yh guestFn__node_rlp_fill)s ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post next,reached origin start fill_encoding_loop head /\evaluate(fill_encoding_loop,head)=(None,post) /\
YmP head fr[fr] /\Yo head next /\YOe head fr node next live kinds /\memory head(fr+n2w 16)%w=Word(n2w 0) /\memory head(fr+n2w 8)%w=Word node /\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post /\Y7 head /\YaG(w2n hp)(globals head).
Proof.
intros Input M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _);intros H Node Blocks In Tag Floor At E.
unfold Yo in H;rewrite H in Hp;injection Hp as <-.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & p & ls & sh & rv & u & fin & [= <-] & L & _ & Mark & _ & Site & Tail & ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & pc & locals0 & rt & v & z & fin' & [= <-] & Look & _ & Alloc & _ & Init & Run & ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YyY in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:Y7 z)by(exact(YbyL st z(n2w 48)v Arena C eq_refl Alloc))end.
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_ & _ & Be & _).
apply(Yya(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=Ypx(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q /\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y40 entry node hp).
{ apply(Ybn0 s entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Ae:Y7 entry)by(exact Az);destruct Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
unfold Yo in H0;rewrite H0 in Ap;injection Ap as <-;rewrite S in As;injection As as <-.
assert(TagE:memory entry node=Word(YnA(kinds node)))by(change(memory z node=Word(YnA(kinds node)));rewrite Mem;exact Tag).
destruct(YkLT entry fin' q node hp fp' live kinds ret Me(conj H0(conj Af S))Ordered Ie(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Blocks In TagE Floor Run)
as(head & post & next & Hit & Walk & Packed & Next & Data & Cur & Child & Older & Exit & Layout).
exists q,head,post,next;split;[exact(Yn _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Next|split;[exact Data|split;[exact Cur|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbCi.

Module QaU4.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Parameters.
Import Qakw Qfh QaAe QwB QaL QnY Qa9f QaLD QaUr Qa70 Qee QbY Qaqg Qad.
Lemma Yedo hp live kinds n m i j:YjG(w2n(hp:word64))live kinds ->live n ->live m ->
i+8<=Yde(kinds n) ->j+8<=Yde(kinds m) ->(n<>m \/i<>j) ->(n+n2w i)%w<>(m+n2w j)%w.
Proof.
intros(Fit & Sep)Nn Mm I J D Eq;pose proof(Fit n Nn);pose proof(Fit m Mm);pose proof(w2n_lt hp);
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;destruct(decide(n=m))as[->|Ne];[intuition lia|destruct(Sep n m Nn Mm Ne);lia].
Qed.
Theorem YcTY {F}(s t:state 64 F)hp live kinds fr node n off:
mapped s ->Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
(forall c,live c ->w2n YF<=w2n c) ->live node ->live n ->off+8<=Yde(kinds n) ->
(node<>n \/(off<>8 /\off<>16)) ->off<>24 ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->evaluate(YGn,s)=(None,t) ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w.
Proof.
intros M H Blocks Graph High In Nn Fit Other NC(S & P & _ & _ & RS & RP)Top Nd Info Run.
pose proof(proj1 Blocks n Nn)as R;pose proof(w2n_lt hp)as Dim;pose proof(Yoo(kinds node))as Min.
assert(Addr:w2n(n+n2w off)%w=w2n n+off)by(apply Yq;lia).
apply(YfYn s t fr node hp(n+n2w off)%w M Top Nd Info H ltac:(lia));[|exact Run].
intros[E|[E|[(_ & st & pad & S' & P' & Over)|(ch & Link & Need & E)]]].
- exact(Yedo hp live kinds n node off 8 Blocks Nn In Fit ltac:(lia)ltac:(intuition congruence)E).
- exact(Yedo hp live kinds n node off 16 Blocks Nn In Fit ltac:(lia)ltac:(intuition congruence)E).
- rewrite S in S';rewrite P in P';injection S' as <-;injection P' as <-;pose proof(High n Nn);unfold YnM in Over;lia.
- pose proof(YdMv s live kinds node ch Graph In(proj1 Need)Link)as Ic.
pose proof(Yoo(kinds ch));exact(Yedo hp live kinds n ch off 24 Blocks Nn Ic Fit ltac:(lia) (or_intror NC)E).
Qed.
End QaU4.

Module QbyL.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters.
Import QaU4 QaU3 Qakw QwB QaL QnY QbY Qaqg Qad QO8 QOc QzW QYC QWH.
Theorem YiK1 {F}(s t:state 64 F)(h hp next:word64)live kinds fr node:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n(next:word64) ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
w2n YF<=w2n h ->(forall n,live n ->w2n h+16<=w2n n) ->live node ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->evaluate(YGn,s)=(None,t) ->
YuQ s(w2n hp)live kinds ->YvC s(w2n h+16)live kinds ->
YuQ t(w2n next)live kinds /\YvC t(w2n h+16)live kinds.
Proof.
intros M H Al Grow Blocks Graph Low High In Layout Top Nd Data Run Paths Above.
assert(L:forall n,live n ->w2n YF<=w2n n)by(intros n I;pose proof(High n I);lia).
assert(Header:forall n,live n ->YtN(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;assert(Size:48<=Yde(kinds n))by(destruct K as[->| ->];cbn[Yde];lia).
exact(YcTY s t hp live kinds fr node n off M H Blocks Graph L In I ltac:(lia)ltac:(right;lia)ltac:(lia)Layout Top Nd Data Run). }
split.
- intros n I K;destruct(Paths n I K)as(key & len & Ptr & Len & V & Disj).
exists key,len;rewrite !Header by(assumption || auto);split;[exact Ptr|split;[exact Len|split;[|exact Disj]]].
destruct V as[Z|Slice];[left;exact Z|right].
assert(Same:forall a,YJY key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(Above n I K key len Ptr Len a Cell)as Base.
pose proof(YaPE key len(w2n hp)a(proj1 Slice)(w2n_lt hp)Cell)as Below.
assert(Aligned:aligned 3 a)by(destruct Cell as(j & _ & ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,Aligned;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in Aligned.
exact(YcQk s t hp live kinds fr node a M H Blocks Graph In ltac:(lia)ltac:(lia) (Disj a Cell)Layout Top Nd Data Run). }
assert(St:Yxs t key len(w2n hp)).
{ apply(YaN3 s t YGn None key len(w2n hp)(fun a=>memory t a<>memory s a)Run Slice);[intros a NN;apply NNPP;exact NN|intros a C NE;exact(NE(Same a C))]. }
destruct St as(B & Bytes);split;[lia|exact Bytes].
- intros n I K key len Ptr Len;rewrite Header in Ptr,Len by(assumption || auto);exact(Above n I K key len Ptr Len).
Qed.
End QbyL.

Module Qbay.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Parameters.
Import QaU4 Qakw Qak5 Qfh QaAe QwB QaL QnY QaLD Qaqg Qad QbY Qm2 Qtq QL0.
Theorem YiK3 {F}(s t:state 64 F)hp live kinds fr node:
mapped s ->Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
(forall c,live c ->w2n YF<=w2n c) ->live node ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->evaluate(YGn,s)=(None,t) ->
holds(Yli kinds live)(memory t) /\(Yc2K s live kinds ->Yc2K t live kinds).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Run.
assert(Field:forall n off,live n ->off+8<=Yde(kinds n) ->off<>8 ->off<>16 ->off<>24 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O8 O16 O24;exact(YcTY s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit(or_intror(conj O8 O16))O24 Layout Top Nd Data Run). }
assert(Frame:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & Nn & [->|Edges]).
- pose proof(Field n 0 Nn ltac:(pose proof(Yoo(kinds n));lia)ltac:(lia)ltac:(lia)ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in Edges;try contradiction.
+ subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[Yde];lia)ltac:(lia)ltac:(lia)ltac:(lia)).
+ destruct Edges as(i & I & ->);exact(Field n(32+i*8)Nn ltac:(rewrite K;cbn[Yde];lia)ltac:(lia)ltac:(lia)ltac:(lia)). }
split;[apply(holds_local _(memory s)(memory t));assumption|].
intros Proper n Nn;pose proof(Proper n Nn)as E;destruct(kinds n)eqn:K;try exact E.
- rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
- intros i I;unfold YmR;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
End Qbay.

Module Qbaz.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Parameters.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Theorem YiK4 {F}(s t:state 64 F)h hp live kinds fr node:
mapped s ->Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
(forall c,live c ->w2n YF<=w2n c) ->live node ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->
holds(Y2u h kinds live)(memory s) ->holds(Yary live)(memory s) ->evaluate(YGn,s)=(None,t) ->
holds(Y2u h kinds live)(memory t) /\holds(Yary live)(memory t).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Values Cache Run.
split.
- apply(holds_local _(memory s)(memory t));[|exact Values].
intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & Nn & -> & Fit & K).
apply(YcTY s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit);try assumption;destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al & Dom & Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+ destruct(YfX6 s t fr node M Top Nd Data Run)as(buf & bytes & _ & Room & _ & Len & _).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n Yy)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+ pose proof(Yoo(kinds n))as Size.
rewrite(YcTY s t hp live kinds fr node n 16 M H Blocks Graph High In Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia)Layout Top Nd Data Run);exact Old.
Qed.
End Qbaz.

Module Qa9l.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import QbyL Qbay Qbaz QaU3 QL0 Qak5 QnY Qaqg Qad QbY QwB QyT QaNO Qm1 Qa2 ProtectedGlobal QaM QlP.
Theorem YiK2 {F}(s t:state 64 F)h hp live kinds fr node:
mapped s ->YdT s h hp live kinds ->Ymw s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->
live node ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->evaluate(YGn,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n Yy /\YdT t h next live kinds /\Ymw t h live kinds.
Proof.
intros M(out & dst & sec & Hp & Out & Dst & Room & WS & DS & High & Sec & Blocks & Graph & Paths & Above)
(Val & Cache & Edges)Al Cap In Layout Top Nd Data Run.
assert(Low:w2n YF<=w2n h)by(unfold Ygm in WS;pose proof(N.le_max_l(w2n YF)(w2n out+40));lia).
assert(Nodes:forall n,live n -> w2n YF<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(YcFc YGn s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next & Next & Growth).
destruct(YiK1 s t h hp next live kinds fr node M Hp Al(proj1 Growth)Blocks Graph Low High In Layout Top Nd Data Run Paths Above)as(P & A).
destruct(YiK3 s t hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Run)as(G & E).
destruct(YiK4 s t h hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Val Cache Run)as(V & C).
assert(Addr:w2n(h+n2w 8)%w=w2n h+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(S:memory t(h+n2w 8)%w=Word sec).
{ rewrite <-Sec;apply(YcQk s t hp live kinds fr node _ M Hp Blocks Graph In);try assumption;try lia.
intros(n & I & B);pose proof(High n I);lia. }
exists next;split;[exact Growth|split;[|exact(conj V(conj C(E Edges)))]].
exists out,dst,sec;split;[exact Next|split].
- rewrite(YbD(strlit "mpt_hash_scratch")_(Ybw _ 12)YGn ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Out.
- split.
+ rewrite(YbD(strlit "mpt_key_scratch")_(Ybw _ 12)YGn ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Dst.
+ assert(B:YjG(w2n next)live kinds)by(split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]).
repeat first[assumption|split|lia].
Qed.
End Qa9l.

Module QaIh.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Definition Y9w {F}(s:state 64 F)fr hp live kinds:=
w2n Yy<=w2n fr /\w2n fr+48<=dimword 64 /\exists n i,live n /\i<=16 /\
memory s(fr+n2w 8)%w=Word n /\memory s(fr+n2w 16)%w=Word(n2w i) /\
(kinds n=extension_block \/kinds n=branch_block) /\YOe s fr n hp live kinds.
Lemma YeuV {F}(s t:state 64 F)fr hp next live kinds:
Y9w s fr hp live kinds ->
(forall off,off=8 \/off=16 \/off=40 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w) ->
(YblE s fr hp live kinds ->YblE t fr next live kinds) ->
Y9w t fr next live kinds.
Proof.
intros(Low & Room & n & i & In & Bound & Nd & Idx & K & Data)W Compact.
split;[exact Low|split;[exact Room|exists n,i]].
rewrite W by auto;rewrite(W 16)by auto;repeat first[assumption|split].
unfold YOe in *;destruct K as[Ext|Br];[rewrite Ext in *;auto|rewrite Br in *;rewrite W by auto;assumption].
Qed.
Theorem YiLH {F}(s t:state 64 F)(frames:list word64)h hp next live kinds n q:
mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")n ->YdT s h hp live kinds ->
live n ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->
YbY s Yc3 Yc2 YF ->YN2 s q n ->
evaluate(YGn,s)=(None,t) ->(forall fr,List.In fr frames ->Y9w s fr hp live kinds) ->
forall fr,List.In fr frames ->Y9w t fr next live kinds.
Proof.
intros M Top Nd Pool In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low & Room & _);apply(YeuV s t fr hp next live kinds Old).
- intros off O;apply(Yf9u s t h hp live kinds n q M Top Nd Pool In Cap Lay Data Run).
rewrite Yq by lia;lia.
- intros Susp;exact(YiLC s t h hp next live kinds n q fr M Top Nd Pool In Cap Grow Low Room Lay Data Susp Run).
Qed.
End QaIh.

Module QaJG.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaBh QaIh QwB QlP.
Definition Yfm5 {F}(s:state 64 F)fr hp live kinds:=
w2n Yy<=w2n fr /\w2n fr+48<=dimword 64 /\exists n i,live n /\i<=16 /\
memory s(fr+n2w 8)%w=Word n /\memory s(fr+n2w 16)%w=Word(n2w i) /\YOe s fr n hp live kinds.
Definition Yagc {F}(s:state 64 F)frames hp live kinds:=
match frames with nil=>True|fr::rest=>Yfm5 s fr hp live kinds /\
forall p,List.In p rest ->Y9w s p hp live kinds end.
Lemma YlIT {F}(s:state 64 F)fr hp live kinds:
Y9w s fr hp live kinds ->Yfm5 s fr hp live kinds.
Proof.
intros(Low & Room & n & i & In & B & Nd & Cur & _ & Data).
split;[exact Low|split;[exact Room|exists n,i;repeat first[assumption|split]]].
Qed.
Lemma YgU7 {F}(s:state 64 F)rest hp live kinds:
(forall p,List.In p rest ->Y9w s p hp live kinds) ->Yagc s rest hp live kinds.
Proof.
destruct rest as[|fr tail];[intros;exact Logic.I|intros All;split;[apply YlIT,All;left;reflexivity|intros;apply All;right;assumption]].
Qed.
End QaJG.

Module QcUA.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Theorem Yf9V {F}(s t:state 64 F)h hp live kinds node ret:
mapped s ->Y7 s ->YdT s h hp live kinds ->Ymw s h live kinds ->live node ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "node")node ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post next,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head /\
evaluate(fill_encoding_loop,head)=(None,post) /\YmP head fr[fr] /\Yagc head[fr]next live kinds /\
w2n hp<=w2n next<=w2n Yy /\YdT head h next live kinds /\
Ymw head h live kinds /\Y7 head /\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post.
Proof.
intros M Arena Pool Typed In Lay Node Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & Work & _ & _ & _ & Blocks & Graph & _).
pose proof Arena as(p & fp & sp & (P & _) & _ & Cap & _ & _ & _ & Al & _);rewrite Hp in P;injection P as <-.
assert(Low:w2n YF<=w2n h)by(unfold Ygm in Work;pose proof(N.le_max_l(w2n YF)(w2n out+40));lia).
pose proof(YcT0 s h hp live kinds node M Pool Typed In Low Cap Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YnA(kinds node))in Tag;subst k.
destruct(YgW2 _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia) (reached_root _ _)Run)
as(fr & head & post & next & At & Loop & Stack & Next & Data & Cur & Child & Old & Exit & Ar & next' & Next' & Grow).
unfold Yo in Next;rewrite Next in Next';injection Next' as <-.
destruct(Ydwj s head h hp next live kinds Pool Typed Al(proj1 Grow)Next
(fun k K=>YgLG s head _ k(proj1 M)At K)
(YbN _ _ _ _ At)(QNI.reached_byte_order _ _ _ _ At)Old)as(PH & DH).
assert(Frames:Yagc head[fr]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
exists fr,head,post,next;repeat first[assumption|split].
Qed.
End QcUA.

Module QbvZ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import QaIh Qa2Q QaJ7 QaCx.
Theorem YeMl {F}(s t:state 64 F)fr hp next live kinds:
Y9w s fr hp live kinds ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp \/w2n fr<=w2n a ->memory t a=memory s a) ->
Y9w t fr next live kinds.
Proof.
intros Old Grow Dom Be W;pose proof Old as(Low & Room & _).
apply(YeuV s t fr hp next live kinds Old).
- intros off O;apply W;right;rewrite Yq by lia;lia.
- intros Susp;apply(YcC2 s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]];apply W.
+ right;destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
+ left;destruct Susp as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold Ya27 in Pos;unfold Ya26;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
End QbvZ.

Module QbqR.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QaA0 QaF2 QaIh QbvZ Qaw QlP Qe5 QaSZ QbY Qa2 ProtectedGlobal.
Theorem YdVq {F}(s u:state 64 F)hp fp sp fr rest live kinds:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp(fr::rest) ->
YbY s Yc3 Yc2 YF ->
(forall p,List.In p rest ->Y9w s p hp live kinds) ->evaluate(Ywk,s)=(None,u) ->
YaL u hp fp sp /\YbY u Yc3 Yc2 YF /\
(forall p,List.In p rest ->Y9w u p hp live kinds) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M(Hp & Fp & Sp) (_ & Cap & _ & _ & _ & _) (_ & Low & Top & Base & _ & _ & Tail)Lay Wait Run.
assert(G:forall key,List.In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key I;assert(Check:call_global_check key(preserves_key key 4)Ywk=true)by(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity).
exact(YbD key _(Ybw key 4)Ywk Check s u None(proj1 M)Run). }
pose proof(Yaoj _ _ _ Tail)as End.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yq;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,w2n a+8<=w2n hp \/w2n fr+48<=w2n a ->memory u a=memory s a).
{ intros a B;apply(Ycan s u fr a(proj1 M)Top);[intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia|exact Run]. }
split;[unfold YaL;rewrite !G by(cbn;auto 8);auto|split].
- unfold YbY in *;rewrite !G by(cbn;auto 8);exact Lay.
- split;[|intros;apply W;auto].
intros p I;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YeMl s u p hp hp live kinds(Wait p I)(N.le_refl _)Dom Be).
intros a[Below|Above];apply W;[auto|right;pose proof(Yc0J _ _ _ Tail p I);lia].
Qed.
End QbqR.

Module Qdkz.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 Qaqg QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QiQ QoS Qa2H.
Import Qpt QnI.
Import QnY Qp6.
Import Qoz.
Theorem Yh05 {F} (s t:state 64 F)q parent node hp fp:
mapped s ->YaL s hp fp q ->YbK hp fp q ->Ya s(strlit "cf")q ->
Ya s(strlit "top")parent ->Ya s(strlit "child")node ->w2n q+48<=scratchEnd ->Y40 s node hp ->
evaluate(YbeJ,s)=(None,t) ->YN2 t q node.
Proof.
intros M P O Cf Top Child Room Input Run;destruct(YdmR s t q parent node Cf Top Child Run)as(u & Tail & L & G & C & Mem).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _);pose proof(evaluate_invariants _ _ _ _ Tail)as(Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs s)by congruence.
assert(Mu:mapped u)by(split;[rewrite C;apply M|rewrite Dom;apply M]).
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
pose proof O as Bounds;destruct Bounds as(_ & Fit & Low & Order & _).
assert(InputU:Y40 u node hp).
{ apply(Ybn0 s u node hp Input Dom ltac:(congruence));[intros;rewrite G;reflexivity|].
intros a Below;rewrite Mem;apply QiQ.YdyP;[exact End|left;lia]. }
destruct(Ya3 _ _ _ _ Tail)as(v & Call & Assign).
pose proof(YhJf u v(Var Local(strlit "cf")) (Var Local(strlit "child"))q node hp fp q Mu
ltac:(unfold YaL;rewrite G;exact P)O ltac:(cbn[eval];rewrite L;exact Cf)ltac:(cbn[eval];rewrite L;exact Child)ltac:(lia)Room InputU Call)as Data.
destruct(YcU _ _ _ _ Assign)as(value & Read & ->);exact Data.
Qed.
End Qdkz.

Module Qbtz.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 Qaqg QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QiQ QoS Qa2H.
Import Qpt QnI.
Import QnY Qp6.
Import Qoz.
Import Qdkz Qqm QmZ QaX QhP.
Theorem YeUr {F} (s t:state 64 F)hp fp sp frames node:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp frames ->
Ya s(strlit "child")node ->Y40 s node hp ->evaluate(YXy,s)=(None,t) ->
let q:=Ypx(n2w 48)sp in YmP t q(q::frames) /\memory t(q+n2w 8)%w=panSem.Word node /\YN2 t q node.
Proof.
intros M P O(Sp & Low & Top & Links)Child Input Run q;destruct P as(Hp & Fp & Sp0).
pose proof O as Bounds;destruct Bounds as(_ & Fit & Lo & Order & Height & _).
destruct(Yb5z s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Fit Lo Run)
as(actual & _ & _ & _ & Packed & Cell & _).
rewrite fill_push_code in Run;destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
rewrite(proj1 M)in L;pose proof(YP _ _ _ _ Alloc M)as Mz;pose proof(evaluate_invariants _ _ _ _ Alloc)as(D & _ & BE & _).
destruct(Yg2F s z hp fp sp pc ls sh v M(conj Hp(conj Fp Sp))O L Alloc)as(-> & Pz & Oz & Room & Mem & G).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in Fill end.
assert(K:Ya entry(strlit "cf")q /\Ya entry YbF(YDu frames) /\Ya entry(strlit "child")node).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Cf & Parent & Ch).
assert(InputE:Y40 entry node hp).
{ apply(Ybn0 s entry node hp Input D BE);[intros key[<-|[<-|[]]];change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|intros;exact(f_equal(fun m=>m a)Mem)]. }
change(w2n q+48<=w2n sp)in Room.
assert(Heap:YN2 u q node)by(exact(Yh05 entry u q(YDu frames)node hp fp Mz Pz Oz Cf Parent Ch ltac:(lia)InputE Fill)).
assert(H:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q)).
{ rewrite(YbD _ _(Ybw _ 16)YbeJ push_tail_global entry u None(proj1 Mz)Fill);exact(proj2(proj2 Pz)). }
pose proof(proj1 Packed)as Pa;change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord actual))in Pa;rewrite H in Pa;injection Pa as <-.
exact(conj Packed(conj Cell Heap)).
Qed.
End Qbtz.

Module QbyM.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QbWo QbWn QaBh Qbtz QnY Qp6 QoS Qmf QbL Qfx Qe5 QhP Qqm QmZ QaX Qaw QwB QlP Qad QaC.
Theorem YgI5 {F}(s t:state 64 F)hp fp sp frames node live kinds:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp frames ->
Ya s(strlit "child")node ->Y40 s node hp ->YjG(w2n hp)live kinds ->live node ->
memory s node=Word(YnA(kinds node)) ->w2n YF<=w2n hp ->evaluate(YXy,s)=(None,t) ->
let q:=Ypx(n2w 48)sp in exists next,Yo t next /\YOe t q node next live kinds /\memory t(q+n2w 16)%w=Word(n2w 0).
Proof.
intros M P O(Sp & Low & Top & Links)Child Input Blocks In Tag Floor Run q.
rewrite fill_push_code in Run;destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
rewrite(proj1 M)in L;pose proof(YP _ _ _ _ Alloc M)as Mz;pose proof(evaluate_invariants _ _ _ _ Alloc)as(D & _ & BE & _).
destruct(Yg2F s z hp fp sp pc ls sh v M P O L Alloc)as(-> & Pz & Oz & Room & Mem & G).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in Fill end.
assert(K:Ya entry(strlit "cf")q /\Ya entry YbF(YDu frames) /\Ya entry(strlit "child")node).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Cf & Par & Ch);change(w2n q+48<=w2n sp)in Room.
assert(Ie:Y40 entry node hp).
{ apply(Ybn0 s entry node hp Input D BE);[intros key[<-|[<-|[]]];change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|intros;exact(f_equal(fun m=>m a)Mem)]. }
assert(Te:memory entry node=Word(YnA(kinds node)))by(change(memory z node=Word(YnA(kinds node)));rewrite Mem;exact Tag).
pose proof O as(_ & Fit & _ & _ & High & _).
destruct(Yh06 entry u q(YDu frames)node hp fp live kinds Mz Pz Oz Cf Par Ch ltac:(lia)Ie Blocks In Te Floor Fill)as(next & Next & Grow & Data).
pose proof Oz as(_ & _ & FL & FQ & _);change(w2n fp<=w2n q)in FQ;assert(LowQ:w2n Yy<=w2n q)by(change(w2n Yy)with scratchStart;lia).
pose proof(Yh1i entry u q(YDu frames)node hp(proj1 Mz)Cf Par Ch(proj1 Pz)Fit LowQ ltac:(unfold scratchEnd in High;change(w2n q+48<=18446744073709551616);lia)Fill)as Cur.
exists next;split;[exact Next|split;[|exact Cur]];unfold YOe in *;destruct(kinds node);exact Data.
Qed.
End QbyM.

Module QbaA.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QaSo Qbtz QoS Qak5 QL0 Qaw Qad QbY QnY QlP Qmf Qaqg QaNO Qm1 Qa2 ProtectedGlobal QaM QyT.
Theorem Ykle {F}(s t:state 64 F)h hp fp sp live kinds frames node:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp frames ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "child")node ->evaluate(YXy,s)=(None,t) ->
exists q next,YmP t q(q::frames) /\memory t(q+n2w 8)%w=Word node /\YN2 t q node /\
w2n hp<=w2n next<=w2n Yy /\YdT t h next live kinds /\Ymw t h live kinds /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena Ordered Stack Pool Typed In Lay Child Run.
pose proof Pool as(out & dst & sec & H & _ & _ & _ & Work & _).
pose proof Ordered as(_ & Cap & Lo & Order & Upper & Al & _);pose proof Arena as(Hp & Fp & Sp).
assert(Low:w2n YF<=w2n h)by(unfold Ygm in Work;pose proof(N.le_max_l(w2n YF)(w2n out+40));lia).
destruct(YeUr s t hp fp sp frames node M Arena Ordered Stack Child
(YcT0 s h hp live kinds node M Pool Typed In Low Cap Lay)Run)as(Packed & Nd & Data).
pose proof Stack as(_ & _ & Top & Links).
destruct(Yb5z s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Cap Lo Run)
as(q & _ & _ & _ & _ & _ & Old).
destruct(YcFc YXy s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next & Next & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 12)YXy=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbD k _(Ybw k 12)YXy Check s t None(proj1 M)Run). }
destruct(Ydwj s t h hp next live kinds Pool Typed Al(proj1 Grow)Next Gl Dom Be(fun a B=>Old a(or_introl B)))as(P & D).
eexists;exists next;split;[exact Packed|split;[exact Nd|split;[exact Data|split;[exact Grow|auto]]]].
Qed.
End QbaA.

Module QbaB.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QbyM QbaA QbvZ QaJG QaIh Qak5 QL0 Qaw QlP Qad QbY QwB QyT QaSZ Qmf Qbtz QhP.
Theorem Yklv {F}(s t:state 64 F)h hp fp sp live kinds frames node:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp frames ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y9w s fr hp live kinds) ->
evaluate(YXy,s)=(None,t) ->
exists q next,YmP t q(q::frames) /\w2n hp<=w2n next<=w2n Yy /\
YdT t h next live kinds /\Ymw t h live kinds /\Yagc t(q::frames)next live kinds /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Lay Ch Wait Run.
pose proof Pool as(o & d & sec & _ & _ & _ & Room & Work & _ & _ & _ & Blocks & Graph & _).
assert(Low:w2n YF<=w2n h)by(unfold Ygm in Work;pose proof(N.le_max_l(w2n YF)(w2n o+40));lia).
pose proof(YcT0 s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YnA(kinds node))in Tag;subst k.
destruct(YgI5 s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(lia)Run)as(heap & H & Data & Cur).
destruct(Ykle s t h hp fp sp live kinds frames node M Ap Ord Stack Pool Typed In Lay Ch Run)as(q & next & P & Nd & _ & Grow & Pnext & TypedNext & W).
pose proof Pnext as(_ & _ & _ & Np & _);unfold Yo in H;rewrite H in Np;injection Np as <-.
pose proof(YeUr s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Pact & _);pose proof(proj1 P)as Ptr;rewrite(proj1 Pact)in Ptr;injection Ptr as <-.
exists(Ypx(n2w 48)sp),heap;split;[exact P|split;[exact Grow|split;[exact Pnext|split;[exact TypedNext|split;[|exact W]]]]].
pose proof P as(_ & Lower & _ & _ & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YeMl s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply W;[left;exact Older|right;pose proof(Yc0J _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
End QbaB.

Module QbaC.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import Qa9l QaSZ Qak5 Qaqg QlP QL0 QOc Qad QnY QbY QbqQ QaS Qmf QiB Qe5 Qfx QaGR.
Theorem Ykbl {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:
mapped s ->YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->
YdT s h hp live kinds ->Ymw s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->
live node ->w2n hdr<=w2n h ->YbY s Yc3 Yc2 YF ->
YN2 s fr node ->evaluate(Y5w,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n Yy /\YdT t h next live kinds /\Ymw t h live kinds /\
YmP t sp rest /\(forall a,YaGY(w2n hdr)a ->memory t a=memory s a).
Proof.
intros M Packed Nd Pool Typed Al Cap In Below Layout Data Run.
assert(W:forall mid,evaluate(YGn,s)=(None,mid) ->forall a,List.In a(fr::rest) \/YaGY(w2n hdr)a ->memory mid a=memory s a).
{ intros mid E;exact(Yhld s mid h hp hdr live kinds node sp fr rest M Packed Nd Pool In Below Cap Layout Data E). }
destruct(Ycux s t sp fr rest(proj1 M)Packed(fun mid E a I=>W mid E a(or_introl I))Run)as(Stack & _).
destruct(Ya3 _ _ _ _ Run)as(mid & Fin & Pop);change(evaluate(YGn,s)=(None,mid))in Fin.
destruct(YiK2 s mid h hp live kinds fr node M Pool Typed Al Cap In Layout(proj1(proj2(proj2 Packed)))Nd Data Fin)
as(next & Grow & P & D).
destruct(YcU _ _ _ _ Pop)as(v & _ & ->).
exists next;split;[exact Grow|split;[exact P|split;[exact D|split;[exact Stack|]]]].
intros a I;exact(W mid Fin a(or_intror I)).
Qed.
End QbaC.

Module QbaD.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import QbaC QaIh Qak5 Qaqg QaGR QlP QL0 Qad QnY QbY Qmf Qfx.
Theorem YkbL {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:
mapped s ->YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->
YdT s h hp live kinds ->Ymw s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->
live node ->w2n hdr<=w2n h ->YbY s Yc3 Yc2 YF ->
YN2 s fr node ->(forall p,List.In p rest ->Y9w s p hp live kinds) ->
evaluate(Y5w,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n Yy /\YdT t h next live kinds /\Ymw t h live kinds /\
YmP t sp rest /\(forall a,YaGY(w2n hdr)a ->memory t a=memory s a) /\
forall p,List.In p rest ->Y9w t p next live kinds.
Proof.
intros M Stack Nd Pool Typed Al Cap In Low Lay Data Rest Run.
destruct(Ykbl s t h hp hdr live kinds node sp fr rest M Stack Nd Pool Typed Al Cap In Low Lay Data Run)
as(next & Grow & P & T & S & Keep).
exists next;split;[exact Grow|split;[exact P|split;[exact T|split;[exact S|split;[exact Keep|]]]]].
destruct(Ya3 _ _ _ _ Run)as(mid & Fin & Pop);destruct(YcU _ _ _ _ Pop)as(v & _ & ->).
exact(YiLH s mid rest h hp next live kinds node fr M(proj1(proj2(proj2 Stack)))Nd Pool In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
End QbaD.

Module Qa74.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qbs QbL QJ Qfx QL0 QwB.
Definition Yc75:prog 64:=Call(Some(Some(Local,strlit "found"),None))(strlit "_node_needs_rlp")[Var Local(strlit "child")].
Lemma YjLF {F}(s t:state 64 F)ret:
Ya s(strlit "child")(n2w 0) ->evaluate(Yh guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
intros Ch;cbn[Yh guestFn__node_needs_rlp body].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];unfold Ya in Ch;rewrite Ch.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];intros[= <- _];reflexivity.
Qed.
Theorem Ye41 {F}(s t:state 64 F)(live:word64->Prop)child:
code s=Yi ->Ya s(strlit "child")child ->(child=n2w 0 \/live child) ->evaluate(Yc75,s)=(None,t) ->
Ya t(strlit "child")child /\(forall found,Ya t(strlit "found")found ->found<>n2w 0 ->live child).
Proof.
intros C Ch Maybe Run;destruct(YcW s t(Some(strlit "found"))_ _ Run)as(pc & ls & sh & ret & u & (vs & A & L & _) & Body & _ & Loc).
split;[unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Ch|].
intros found Fd NZ;destruct Maybe as[->|I];[|exact I].
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
rewrite C in L;assert(D:FLOOKUP Yi(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(Yh guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Arg & ->).
pose proof(YjLF(set_locals ls(dec_clock s))u ret Arg Body)as ->;unfold Ya in Fd;rewrite Loc in Fd;cbn[YCU]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as Eq;exfalso;apply NZ;symmetry;exact Eq.
Qed.
End Qa74.

Module Qa75.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qa74 Qjs QaA0 QaM Qm2 Qtq QwB Qnk QaL QaHh QiQ.
Definition YbeA:=match Ywk with If _ ext _=>ext|_=>panLang.Skip end.
Theorem YiHV {F}(s t:state 64 F)n fr i live kinds:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=extension_block ->
Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->
evaluate(YbeA,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
(forall found,Ya t(strlit "found")found ->found<>n2w 0 ->exists c,Ya t(strlit "child")c /\live c).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(YpI _ _ _ _ Run)as[(w & Guard & NZ & Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(Ya3 _ _ _ _ Take)as(x & Store & Tail);destruct(Ya3 _ _ _ _ Tail)as(y & Assign & Call).
destruct(QiQ.header_store s x(strlit "top")fr 16(panLang.Const(n2w 1))(n2w 1)Top eq_refl Store)as(Lx & _ & Mx).
assert(Nx:Ya x(strlit "nd")n)by(unfold Ya;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(YcU _ _ _ _ Assign)as(v & Read & ->);pose proof(YK5 x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold YGP in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:Ya en(strlit "child")c)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)).
destruct(Ye41 en t live c Ce Ch Edge Call)as(CT & Live).
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;exact(conj CT(Live f Fd Non))].
rewrite(YcAx Yc75 en t None eq_refl Ce Call);change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
Qed.
End Qa75.

Module QbyN.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaA0 Qn6 Qa75 Qjs Qex QwB.
Theorem YgI7 {F}(s t:state 64 F)k found:
Ya s(strlit "k")(YnA k) ->Ya s(strlit "found")(n2w 0) ->
evaluate(Ywk,s)=(None,t) ->Ya t(strlit "found")found ->found<>n2w 0 ->
k=extension_block \/k=branch_block.
Proof.
intros Tag Zero Run Fd NZ;destruct k;try solve[auto];cbn[YnA]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YbeA Yamb,s)=(None,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(Yamb,s)=(None,t))in Run;
cbv[Yamb Ywk Yj0 first_loop Yh guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;unfold Ya in Fd;rewrite Zero in Fd;injection Fd as E;exfalso;apply NZ;symmetry;exact E.
Qed.
End QbyN.

Module QaS0.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import Parameters.
Import QaSo QaA0 QaF2 Qak5 QL0 Qad QlP Qmf Qaqg Qa2 ProtectedGlobal QaM Qjs Qfx Qe5.
Theorem Ye4W {F}(s t:state 64 F)h hp sp live kinds fr rest:
mapped s ->YmP s sp(fr::rest) ->YdT s h hp live kinds ->Ymw s h live kinds ->
aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ywk,s)=(None,t) ->
YmP t sp(fr::rest) /\YdT t h hp live kinds /\Ymw t h live kinds /\
forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Typed Al Cap Run;pose proof Pool as(out & dst & sec & Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(Yaoj _ _ _ Tail)as Room.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yq;unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(Ycan s t fr _(proj1 M)Top);assumption).
assert(Ht:Yo t hp)by(unfold Yo;rewrite(YbD(strlit "heap_ptr")_(Ybw _ 4)Ywk(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 4)Ywk=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbD k _(Ybw k 4)Ywk Check s t None(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(Ydwj s t h hp hp live kinds Pool Typed Al(N.le_refl _)Ht Gl Dom Be Old)as(P & D).
exact(conj(YbvA s t sp fr rest(proj1 M)Stack Run)(conj P(conj D W))).
Qed.
End QaS0.

Module QbaE.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qa74 Qjs QaA0 QaM Qm2 Qtq QwB Qnk Qbs QaL.
Definition Yk2C:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma Yg14 {F}(s:state 64 F)n i v:
Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->eval s Yk2C=Some v ->
v=ValWord(YmR(memory s)n i).
Proof.
intros Nd Idx;set(addr:=Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qtq.slot_address n i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nd,Idx.
change(Some(ValWord(n+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(Qtq.slot_address n i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(YmR(memory s)n i));cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f].
destruct(classical_dec _);[|discriminate];unfold YmR;destruct(memory s _);intros[= <-];reflexivity.
Qed.
Theorem Yfxn {F}(s t:state 64 F)live kinds n i:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=branch_block ->
Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<16 ->evaluate(child_step,s)=(None,t) ->
Ya t(strlit "i")(n2w(i+1)) /\Ya t(strlit "child")(YmR(memory s)n i) /\
(forall found,Ya t(strlit "found")found ->found<>n2w 0 ->live(YmR(memory s)n i)).
Proof.
intros C Graph In K Nd Idx Small Run.
destruct(Ya3 _ _ _ _ Run)as(x & Select & Rest);destruct(Ya3 _ _ _ _ Rest)as(y & Inc & Call).
destruct(YcU _ _ _ _ Select)as(v & Read & ->);pose proof(Yg14 s n i v Nd Idx Read)as ->.
destruct(YcU _ _ _ _ Inc)as(v & ReadI & ->).
assert(V:v=ValWord(n2w(i+1))).
{ change(eval(set_var(strlit "child")(ValWord(YmR(memory s)n i))s)(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])=Some v)in ReadI;cbn[eval extra.OPT_MMAP set_var locals]in ReadI;rewrite Idx in ReadI.
change(Some(ValWord(n2w i+(n2w 1+n2w 0))%w)=Some v)in ReadI.
rewrite(proj1 WORD_ADD_0),word_add_n2w in ReadI;injection ReadI as <-;reflexivity. }
subst v;pose proof(proj2(Graph n In))as Edges;unfold YGP in Edges;rewrite K in Edges.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:Ya en(strlit "child")(YmR(memory s)n i))by(unfold en,Ya;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ye41 en t live _ C Ch(Edges i Small)Call)as R;split;[|exact R].
unfold Ya;rewrite(Ybl(strlit "i")Yc75 eq_refl _ _ _ Call Logic.I).
unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbaE.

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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbaE Qjs QaA0 QaM Qdz Qh2 QwB QaL.
Definition YbPo {F}(s:state 64 F)(live:word64->Prop):=
forall found,Ya s(strlit "found")found ->found<>n2w 0 ->exists c,Ya s(strlit "child")c /\live c.
Theorem YhPk {F}(s t:state 64 F)live kinds n i:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=branch_block ->
Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<=16 ->YbPo s live ->
evaluate(While YauW child_step,s)=(None,t) ->
(exists j,i<=j<=16 /\Ya t(strlit "i")(n2w j)) /\YbPo t live.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YauW)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;split;[exists i;split;[lia|exact Idx]|exact Sel]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(Yd8r s w G Nz)as(j & J & Small);unfold Ya in J,Idx;rewrite Idx in J;injection J as <-.
assert(Lt:i<16).
{ change(YfG(n2w i)<YfG(n2w 16))in Small;unfold YfG in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ywh child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(Yfxn(dec_clock s)mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next & Ch & When).
pose proof(YcAx child_step(dec_clock s)mid None eq_refl C Step)as Mem.
assert(Gm:holds(Yli kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:Ya mid(strlit "nd")n)by(unfold Ya;rewrite(Ybl(strlit "nd")child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Sm:YbPo mid live)by(intros f Fd Non;eexists;split;[exact Ch|exact(When f Fd Non)]).
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH(clock mid)ltac:(lia)mid t(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Gm In K Nm Next ltac:(lia)Sm E)
as((j & Bounds & Final) & Good);split;[exists j;split;[lia|exact Final]|exact Good].
Qed.
End QaTE.

Module QbaF.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaTE Qjs QaA0 QaM QwB QaL QaHh QiQ QaC QSh.
Definition Yfxm:=match Ywk with If _ _(If _ b _)=>b|_=>panLang.Skip end.
Theorem YhPj {F}(s t:state 64 F)n fr i live kinds:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=branch_block ->
Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(Yfxm,s)=(None,t) ->
(exists j,i<=j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YbPo t live.
Proof.
intros C Graph In K Nd Top Zero Cur B Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Read & Body & ->);pose proof(YK5 s _ fr 16 _ v Top Cur Read)as ->.
destruct(Ya3 _ _ _ _ Body)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ne:Ya en(strlit "nd")n)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:Ya en(strlit "i")(n2w i))by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:YbPo en live).
{ intros f Fd Non;unfold en,Ya in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(YhPk en mid live kinds n i C Graph In K Ne Ie B Init Loop)as((j & Bounds & Idx) & Sel).
assert(Tm:Ya mid(strlit "top")fr).
{ unfold Ya;rewrite(Ybl(strlit "top")(While YauW child_step)eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(QiQ.header_store mid u _ fr 16(Var Local(strlit "i"))(n2w j)Tm Idx Store)as(L & _ & W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:Ya mid(strlit "found")f).
{ unfold Ya in Fd;rewrite YanL in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c & Ch & Good);exists c;split;[apply YcI;[discriminate|unfold Ya;rewrite L;exact Ch]|exact Good].
Qed.
End QbaF.

Module QaLE.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import Qjs Qex Qmf QaTE QbaF Qa75 QaA0 Qn6 QaL QwB QL0 QlP Qe5.
Theorem Yjay {F}(s t:state 64 F)h hp live kinds n fr sp rest i:
mapped s ->YdT s h hp live kinds ->YmP s sp(fr::rest) ->w2n hp<=w2n Yy ->live n ->
Ya s(strlit "nd")n ->Ya s(strlit "k")(YnA(kinds n)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(Ywk,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YbPo t live.
Proof.
intros M(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _)Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_ & Low & Top & Base & _ & _ & Tail).
assert(Idle:t=s ->(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YbPo t live).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[YnA]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YbeA Yamb,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(YbeA,s)=(None,t))in Run.
apply(YiHV s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yde]in Fit.
pose proof(Yaoj _ _ _ Tail)as End;pose proof(w2n_lt hp);intro Eq;apply(f_equal w2n)in Eq.
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;unfold scratchEnd in End;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
all:change(evaluate(Yamb,s)=(None,t))in Run;cbv[Yamb Ywk Yj0 first_loop Yh guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;apply Idle;reflexivity.
destruct(YhPj s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B Run)as((j & Bounds & Cell) & Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End QaLE.

Module Qa6C.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import Parameters.
Import QaS0 QaLE QaTE Qa2Q QaJ7 QaCx Qa75 QaIh QaBh QaA0 Qn6 Qjs Qex QL0 QwB Qak5 QlP Qe5.
Theorem Yg1I {F}(s t:state 64 F)h hp sp live kinds fr rest node i:
mapped s ->YmP s sp(fr::rest) ->YdT s h hp live kinds ->Ymw s h live kinds ->
aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->
Ya s(strlit "k")(YnA(kinds node)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
YOe s fr node hp live kinds ->evaluate(Ywk,s)=(None,t) ->
YOe t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
YbPo t live /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur B Saved Run.
destruct(Yjay s t h hp live kinds node fr sp rest i M Pool Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(Ye4W s t h hp sp live kinds fr rest M Stack Pool Typed Al Cap Run)as(_ & _ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YOe in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YnA]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YbeA Yamb,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(Yamb,s)=(None,t))in Run.
cbv[Yamb Ywk Yj0 first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YcC2 s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold Ya26;unfold Ya27 in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
End Qa6C.

Module Qa6D.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Theorem Yjax {F}(s u t:state 64 F)h hp(hdr:word64)fp sp fr rest live kinds node i:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp(fr::rest) ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->w2n hdr<=w2n h ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "nd")node ->Ya s(strlit "k")(YnA(kinds node)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
YOe s fr node hp live kinds ->(forall p,List.In p rest ->Y9w s p hp live kinds) ->
evaluate(Ywk,s)=(None,u) ->evaluate(If YbGF YXy Y5w,u)=(None,t) ->
exists frames ptr next,YmP t ptr frames /\YdT t h next live kinds /\Ymw t h live kinds /\
Yagc t frames next live kinds /\forall a,YaGY(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Below Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(YdVq s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au & Lu & Wu & Old).
destruct(Ye4W s u h hp sp live kinds fr rest M Stack Pool Typed Al Cap Scan)as(Su & Pu & Tu & _).
destruct(Yg1I s u h hp sp live kinds fr rest node i M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du & (j & Bj & J) & Sel & Nu).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Hroom & _).
pose proof(YP _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybl(strlit "nd")Ywk eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbzS s u Ywk _ _ eq_refl Zero Scan)as(found & Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YXy Y5w,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(Y5w,u)=(None,t))in Choice.
destruct(YkbL u t h hp hdr live kinds node sp fr rest Mu Su Ndu Pu Tu Al Cap In Below Lu
(YgU1 u h hp fp sp fr node live kinds Mu Au Ord Pu Tu In Lu Du)Wu Choice)as(next & Grow & P & T & S & W & Rest).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact T|split;[exact(YgU7 t rest next live kinds Rest)|]]]].
intros a I;rewrite W by exact I;apply Old;destruct I;lia.
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YXy,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c & Ch & Live).
pose proof(YgI7 s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y9w u fr hp live kinds).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|
split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(Yklv u t h hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Tu Live Lu Ch
ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(q & next & S & Grow & P & T & Frames & W).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact T|split;[exact Frames|]]]].
intros a I;destruct I as(_ & Small);rewrite W by(left;lia);apply Old;lia.
Qed.
End Qa6D.

Module QboQ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Theorem Yf9n {F}(s t:state 64 F)h hp(hdr:word64)sp fr rest live kinds:
mapped s ->Y7 s ->YmP s sp(fr::rest) ->YdT s h hp live kinds ->
Ymw s h live kinds ->Yagc s(fr::rest)hp live kinds ->w2n hdr<=w2n h ->
YbY s Yc3 Yc2 YF ->evaluate(Yj0,s)=(None,t) ->
exists frames ptr next,YmP t ptr frames /\YdT t h next live kinds /\Ymw t h live kinds /\
Yagc t frames next live kinds /\forall a,YaGY(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(heap & fp & ptr & (H & Fp & Sp) & Ord)Stack Pool Typed((LowFr & Room & node & i & In & Bound & Ncell & Cur & Data) & Wait)Below Lay Run.
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);rewrite Hp in H;injection H as <-.
pose proof Stack as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(YdH _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
pose proof(YK5 s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdH _ _ _ _ _ _ A)as(k & b & ReadK & B & ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=YnA(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(Kv:k=ValWord(YnA(kinds node)))by(apply(YK5 u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdH _ _ _ _ _ _ B)as(c & d & [= <-] & D & ->);destruct(YdH _ _ _ _ _ _ D)as(f & last & [= <-] & E & ->).
destruct(Ya3 _ _ _ _ E)as(mid & Scan & Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(K:Ya en YbF fr /\Ya en(strlit "nd")node /\Ya en(strlit "k")(YnA(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Pack:YmP en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(Yjax en mid last h hp hdr fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool Typed In Below Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)
as(frames & nextptr & next & Final & P & Ty & Walk & Older).
exists frames,nextptr,next;split;[repeat(apply YbLB;[discriminate|]);exact Final|].
exact(conj P(conj Ty(conj Walk Older))).
Qed.
End QboQ.

Module QbtA.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qjs QbY QboP Qah QJ.
Lemma YfXP key:key=strlit "keccak_st" \/key=strlit "keccak_pad" ->
List.forallb(entry_ok key YbGH)(functions guestAst)=true /\
keeps_key key YbGH(Yh guestFn__node_rlp_fill)=true /\keeps_key key YbGH Yj0=true.
Proof. intros[->| ->];vm_compute;auto. Qed.
Theorem Yc3M {F}(s t:state 64 F)p:
code s=Yi ->reached(Yh guestFn__node_rlp_fill)s p t ->
YbY s Yc3 Yc2 YF ->
YbY t Yc3 Yc2 YF.
Proof.
intros C At(St & Pad & Static).
assert(G:forall key,key=strlit "keccak_st" \/key=strlit "keccak_pad" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key K;destruct(YfXP key K)as(Closed & Root & _).
exact(proj2(Yam key YbGH Closed _ _ _ _ C Root At)). }
split;[rewrite G by auto;exact St|split;[rewrite G by auto;exact Pad|exact Static]].
Qed.
Theorem Yhne {F}(s t:state 64 F):
code s=Yi ->YbY s Yc3 Yc2 YF ->
evaluate(Yj0,s)=(None,t) ->YbY t Yc3 Yc2 YF.
Proof.
intros C(St & Pad & Static)Run.
assert(G:forall key,key=strlit "keccak_st" \/key=strlit "keccak_pad" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key K;destruct(YfXP key K)as(Closed & _ & Body).
exact(Yao key YbGH Closed(Yj0,s)C Body None t Run). }
split;[rewrite G by auto;exact St|split;[rewrite G by auto;exact Pad|exact Static]].
Qed.
End QbtA.

Module QcUB.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QboQ QbtA Qcqo QaJG Qak5 QL0 QbY Qaw QlP Qjs Qm1 Qe5 QaGR Qfx QbyK Qh2.
Theorem YgWM {F}(s t:state 64 F)h hp(hdr:word64)sp frames live kinds:
mapped s ->Y7 s ->YmP s sp frames ->YdT s h hp live kinds ->
Ymw s h live kinds ->Yagc s frames hp live kinds ->w2n hdr<=w2n h ->
YbY s Yc3 Yc2 YF ->
evaluate(fill_encoding_loop,s)=(None,t) ->forall a,YaGY(w2n hdr)a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Typed Frames Below Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbF)(panLang.Const(n2w 0)))Yj0,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as <-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(Yj0,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfQ Yj0 eq_refl _ _ _ Run)as Bad;destruct r;contradiction || discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_ & _ & Top & _);cbn[eval]in G;rewrite Top in G;injection G as <-;contradiction Nz;reflexivity. }
destruct(Yf9n(dec_clock s)u h hp hdr sp q rest live kinds M Arena Pack Pool Typed Frames Below Layout Run)
as(after & ptr & next & Pa & Po & Ty & Fs & Old).
assert(Mu:mapped u)by(exact(YP _(dec_clock s)_ _ Run M)).
assert(Au:Y7 u)by(exact(YbSj(dec_clock s)u None M Arena Run Logic.I)).
assert(Lu:YbY u Yc3 Yc2 YF)by(exact(Yhne(dec_clock s)u(proj1 M)Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Bound;rewrite(IH(clock u)Short u t next ptr after eq_refl Mu Au Pa Po Ty Fs Below Lu E a Bound);apply Old;exact Bound.
Qed.
End QcUB.

Module QbFR.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QcUA QcUB QaJG QbtA Qak5 QbCf Qa3W QbY QL0 Qa2 ProtectedGlobal Qa72 QaF3 QaGR Qab Qaw QcF QcL Qai Qa5f QJ.
Theorem YkQo {F}(s t:state 64 F)h hp hdr live kinds node ret:
mapped s ->Y7 s ->YdT s h hp live kinds ->Ymw s h live kinds ->live node ->
Ya s(strlit "node")node ->w2n hdr<=w2n h ->Yatq s hdr ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Yatq t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Layout Run;pose proof Layout as(base & _ & _ & _ & Lay & Tab).
destruct(Yf9V s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)
as(fr & head & post & next & At & Loop & Stack & Frames & Grow & PH & DH & AH & Older & Exit).
pose proof(YgWM head post h next hdr fr[fr]live kinds
(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(Yc3M s head _(proj1 M)At Lay)Loop)as Keep.
apply(YfXL s t hdr ret M Layout Run).
apply(Yqm s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbD _ _(Ybw(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
- intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia.
Qed.
Definition YddD {F}(s:state 64 F)h node:=exists hp live kinds,YdT s h hp live kinds /\Ymw s h live kinds /\live node.
End QbFR.

Module QbRR.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qam Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.

Import QbFR Qak5 QbCf Qaw Qa3W.
Definition YalG {F}(root:prog 64)(start:state 64 F):=
(forall s hp,reached root start(Yh guestFn_node_rlp)s ->Yo s hp ->
w2n hp<=w2n Yy /\YbY s Yc3 Yc2 YF) /\
(forall en,reached root start(Yh guestFn__node_rlp_fill)en ->Y7 en).
Theorem Yhlg {F}root(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start(Yh guestFn_node_rlp)s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->Ycw s hdr ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yo t next /\
w2n hdr<=w2n next /\w2n next<=w2n Yy /\YbY t Yc3 Yc2 YF /\Ycw t hdr.
Proof.
intros M Low(Runtime & Arena)At Pool Typed In Nd T E.
destruct(Yc6B root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & Floor & _);destruct(Runtime s hp At Hp)as(Cap & Lay).
assert(Initial:Yatq s hdr)by(exists hp;repeat first[assumption|split|lia]).
assert(Result:Yatq t hdr).
{ destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- exact(YdtG s t hdr Mem Gl Dom Initial).
- apply(YdtG z t hdr Mem Gl Dom);apply(YkQo en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
destruct Result as(next & Facts);exists ptr,len,next;auto.
Qed.
Theorem YlEO {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start YadD s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->
Ycw s hdr ->evaluate(YadD,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhlg root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(YfpI after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QbRR.

Module QaUs.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QOc QL0 Qwe.
Import Qa3X QbmS Qc0 QlM Qav Qa2P Qam Qaj7 QHX.

Import QEE QbRR QaTD QaWD Qak5 Qnk Qa1M.
Theorem YlEI {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start(Yh guestFn_node_hash)s ->YdT s h hp live kinds ->
Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->Ycw s hdr ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yyq s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YadD en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycw last hdr);apply(YlEO root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;exact T.
Qed.
Theorem YlEJ {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start nonempty_root_hash s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Hlow Runtime At Pool Data In R Out Low Fit T E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycw z hdr).
{ exact(YlEI root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(YaB copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(Yly u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qee.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(Yqm after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qik.globals_check_sound _ YzT call eq_refl after u None C Copy);reflexivity end.
Qed.
Definition YHr {F}(s:state 64 F)h:=exists hp root live kinds,YdT s h hp live kinds /\Ymw s h live kinds /\memory s h=Word root /\Ygq live root.
Theorem YlEB {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->YalG origin start ->reached origin start(Yh guestFn_mpt_root)s ->
YHr s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Hlow Runtime At(hp & root & live & kinds & Pool & Data & Cell & Valid)H O Low Fit T E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(Yeqr s t h dst ret C H Cell O Fit E)as(G & Before).
apply(Yqm s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(YaEa s v Read)as(m & old & Key & Stored & ->);unfold Ya in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Yn1 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YlEJ origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Low Fit T Run).
Qed.
Theorem YlEC {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->YalG origin start ->reached origin start index_root_tail s ->
YHr s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycw t hdr.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Low Fit T E.
destruct(YaB(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after & Root & Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbI _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkY _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(YlEB origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaB(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released & Release & End).
destruct(Yabp(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_ & Mem & Gr).
destruct(Yly released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(Yqm(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End QaUs.

Module Qa30.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs QOc QL0 QwB Qak5 Qfh Qakw QO8 Qnk QaL Qm2 QWH QUO.
Definition Yawa {F}(s:state 64 F)h:=
exists root live kinds,memory s h=Word root /\Ygq live root /\holds(Yli kinds live)(memory s) /\
Ymw s h live kinds.
Lemma Yby4(left right:word64->Prop)c:
Ygq left c ->Ygq right c ->Ygq(fun n=>left n /\right n)c.
Proof. unfold Ygq;tauto. Qed.
Theorem YaBY {F}(s:state 64 F)h:Y7X s h ->Yawa s h ->YHr s h.
Proof.
intros(hp & out & dst & root & sec & live & kinds & Hp & Out & Dst & Room & Low & Dlow & High &
(Root & Sec) & Blocks & Graph & Valid & Paths & Height)
(r & nodes & tags & R & Vr & TypedGraph & (Value & Cache & Edges)).
rewrite Root in R;injection R as <-.
set(both:=fun n=>live n /\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A & B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yli kinds both)(memory s)).
{ intros n I;destruct I as(A & B);destruct(Graph n A)as(Tag & L);destruct(TypedGraph n B)as(_ & R).
split;[exact Tag|];rewrite <-(K n(conj A B))in R;unfold YGP in *;destruct(kinds n);try exact Logic.I.
- apply Yby4;assumption.
- intros i LT;apply Yby4;auto. }
exists hp,root,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+ intros n I;apply High,I.
+ split;[exact Sec|split].
* split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
* split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key & len & Ptr & Len & V & Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c & C & Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(conj Root(Yby4 live nodes root Valid Vr))].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+ intros n I;exact(Cache n(proj2 I)).
+ intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End Qa30.

Module Qbjs.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa3W Qa3X Qa9j.
Import QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.


Import Qa30 QaUs QbRR QcL Qa5f Qai QfO.
Theorem Yfej {F}(start s t:state 64 F)ret lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start index_root_tail s ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YalG index_root_tail s.
Proof.
intros M Base Prior Saved At E Time;split.
- intros u hp Hit H;destruct(YeqP start u(Yh guestFn_node_rlp)M Base eq_refl(Yn _ _ _ _ _ _ At Hit))as((next & Hp & _ & Cap) & Lay).
unfold Yo in H;rewrite H in Hp;injection Hp as <-;auto.
- intros u Hit;pose proof(YwH _ _ _ _ Hit)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(YlZ start u(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl(Yn _ _ _ _ _ _ At Hit)ltac:(lia)).
Qed.
Definition YdFR {F}(s:state 64 F)hdr lower:=forall h head post,
Yo s h ->w2n hdr<=w2n h ->YcPd head h ->YayV head hdr h ->
reached(Yh guestFn_build_mpt_indexed)s Yur head ->Ya head(strlit "i")(n2w 0) ->
(forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) ->
(forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->
evaluate(Yur,head)=(None,post) ->lower<=clock post ->Yawa post h.
Theorem Yd3h input ctxt s0 k s t hdr dst lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdFR s hdr lower ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycw t hdr.
Proof.
intros D start At Prior Saved Fill(mark & Hp & Low & Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Yb7H start u M B(Yn _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
assert(Tu:Ycw u hdr).
{ apply(Yqm s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yur,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(YfQ Yur eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YayV head hdr mark).
{ split;[exact(YbYk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s Yur head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YdAL input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
apply(YlEC index_root_tail post post final mark hdr dst mark ret(path_mapped _ _ _ _ M Post)Low(Yfej start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (YaBY post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybl(strlit "out")Yur eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybl(strlit "mark")Yur eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End Qbjs.

Module Qcqp.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import Qfh QAb Qal2.
Lemma Ydy5 h ptr len:w2n YF<=w2n ptr ->w2n ptr+8<=w2n h ->w2n h<=w2n Yy ->
w2n len<=heapEnd ->YuY h ptr len.
Proof.
intros Low Fit Cap Size;split;[exact Size|intro _Pos].
assert(Lane:w2n(byte_align ptr)=w2n ptr/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
change(w2n YF)with 2701132496 in *;change(w2n Yy)with 2952790016 in Cap.
split;[apply Y5E;[change sourceBase with 2701131776;lia|change scratchStart with 2952790016;lia|unfold byte_align;apply aligned_align]|split;lia].
Qed.
Theorem YlNR {F}(s:state 64 F)base h n k:
YbmG s base n n(w2n h) ->w2n YF<=w2n base ->w2n h<=w2n Yy ->k<n ->
exists ptr len,memory s(Yazq base k)=Word ptr /\memory s(Yazq base k+n2w 8)%w=Word len /\YuY h ptr len.
Proof.
intros Prefix Low Cap In;destruct(Prefix k In)as(ptr & size & Lo & Fit & Range & P & L).
exists ptr,(n2w size);split;[exact P|split;[exact L|apply Ydy5;try lia]].
rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qcqp.

Module Qcgt.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qa0 QaY Qae.
Import QapT Qabq Qdf.
Import QaJ QaC Qkk Qgk QbMV QbqJ QUp Qfr Qbd QaP Qg1 QaF.
Definition Ya9U(mem:word64->word_lab 64)(arr p len:word64)count:=forall k,k<count ->
exists off,w2n off<=w2n len /\mem(arr+n2w(16*k))%w=Word(p+off)%w.
Lemma Ylhe {F}(s t:state 64 F)arr p len prev curr j:
Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->
w2n prev<=w2n curr ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->Ya9U(memory s)arr p len j ->
evaluate(YajS,s)=(None,t) ->Ya9U(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold YajS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ye76 s k ltac:(lia)I)in E.
change(evaluate(YdNg,s)=(None,t))in E.
destruct(YdfA s t(strlit "i") "o" "prev" arr k curr prev A I O P Mono E)as(_ & Frame).
intros i Lt;destruct(Old i Lt)as(off & B & R);exists off;split;[exact B|rewrite Frame;[exact R|]].
intro Eq;apply(f_equal w2n)in Eq;unfold YpN in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Ylhj {F}(s t:state 64 F)arr p len first prev j:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->Ya9U(memory s)arr p len j ->
evaluate(split_row,s)=(None,t) ->Ya9U(memory t)arr p len(j+1) /\exists curr,Ya t(strlit "prev")curr /\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite YcB5 in E.
destruct(YdH _ _ _ _ _ _ E)as(v & last & Read & Body & ->);destruct(Yxb _ _ _ _ Read)as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in *.
assert(O:Ya b(strlit "o")curr)by apply YaS.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yav;congruence).
destruct(Ya3 _ _ _ _ Body)as(u & Check & Next).
destruct(Ye9C b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L)
(K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range & Same);subst u.
destruct(Ya3 _ _ _ _ Next)as(z & Maybe & Rest).
pose proof(Ylhe b z arr p len prev curr j(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O
(K(strlit "prev")_ ltac:(discriminate)Pr) (proj1 Range)Limit ltac:(lia)Old Maybe)as Prior.
assert(Kept:forall key w,QaP.framed key YajS=true ->Ya b key w ->Ya z key w)
by(intros key w Test V;unfold Ya;rewrite(QaP.Ybl _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya3 _ _ _ _ Rest)as(y & Ptr & Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yud z(strlit "arr")(strlit "i")arr(n2w j)16
(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbE _ _ _ _ _ _ Addr(Y0D z "p" "o" p curr Pz Oz)Ptr)as(_ & Written & Frame).
destruct(Ya3 _ _ _ _ Bumps)as(f & Prev & Inc);destruct(YcU _ _ _ _ Prev)as(pv & V & ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as <-.
destruct(YcU _ _ _ _ Inc)as(iv & _ & ->);split.
- intros k B;change(exists off,w2n off<=w2n len /\memory y(arr+n2w(16*k))%w=Word(p+off)%w).
unfold Ygh in Written,Frame;rewrite word_mul_n2w in Written,Frame;replace(j*16)with(16*j)in Written,Frame by lia.
destruct(N.eq_dec k j)as[->|Ne];[exists curr;split;[lia|exact Written]|].
destruct(Prior k ltac:(lia))as(off & Bound & Cell);exists off;split;[exact Bound|rewrite Frame;[exact Cell|]].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exists curr;split;[apply YcI;[discriminate|apply Yav;[discriminate|apply YaS]]|lia].
Qed.
End Qcgt.

Module QdkA.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq QaP.
Import Qd3 Qcgt QbFA QUp QbqJ Qdf.
Theorem Ylg2 {F} arr p len first n:forall(s t:state 64 F)j prev,
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->
Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->Ya9U(memory s)arr p len j ->
evaluate(While YSG split_row,s)=(None,t) ->Ya9U(memory t)arr p len n /\exists last,Ya t(strlit "prev")last /\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ye9z s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfQ split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(Ylhj(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(Sizes & last & Prev & Last).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaP.framed key split_row=true ->Ya s key w ->Ya u key w)
by(intros key w Good V;unfold Ya;rewrite(QaP.Ybl _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhS(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)
(K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit
(fun _=>Last)Sizes E).
Qed.
End QdkA.

Module QcUC.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq QaP.
Import Qbyy QdkA Qcgt Qbti QbFA QbqJ QUp Qav QaX Qbd QaC Qdf QaJ Qfr.
Theorem Ylht {F}(s t:state 64 F)arr p len first n ret:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ya9R,s)=(Some(panSem.Return ret),t) ->
ret=Y9e arr n /\Ya9U(memory t)arr p len n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite YcBZ in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yav;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)
by(intros;unfold b;apply Yav;[congruence|apply Yav;congruence]).
destruct(Qav.Ydl(While YSG split_row)_ _ _ _(fun st fin r X=>YfQ(While YSG split_row)eq_refl st fin _ X)Body)as(u & Loop & Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yav;[discriminate|apply YaS]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence || discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence || discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence || discriminate).
destruct(Ylg2 arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)
Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaS)
ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)Loop)as(Sizes & last & Prev & Bound).
assert(Ku:forall key w,QaP.framed key(While YSG split_row)=true ->Ya b key w ->Ya u key w)
by(intros key w Good H;unfold Ya;rewrite(QaP.Ybl _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put & End).
pose proof(proj1(Ybi _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Ycbs evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(Ya9U(memory y)arr p len n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
destruct(YdfA u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W & Frame).
intros j J;destruct(Sizes j J)as(off & OffBound & Cell);exists off;split;[exact OffBound|rewrite Frame;[exact Cell|]].
intro D;apply(f_equal w2n)in D;unfold YpN in D;rewrite !Yq in D by lia;lia.
Qed.
End QcUC.

Module QcCR.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QWk QaeF QU3 QbV7 QcUC Qcgt Qbti QbqJ QbFA Qbyy Qad Qbd QaS ProtectedGlobal QaX QUp QaC.
Import ast.
Theorem YhBr {F}(s t:state 64 F)hp p len first n ret:mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(YaEn,s)=(Some(panSem.Return ret),t) ->
ret=Y9e hp n /\Ya9U(memory t)hp p len n /\YaG(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val(proj1 M)eq_refl Run)as(arr & Ptr & Room & Limit & -> & _ & Gl)end.
change(Yo s arr)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yaa hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end;pose proof(YP _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(Yaa hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Ylht b fin hp p len first n ret C(YaS _ _ _) (K(strlit "p")_ ltac:(discriminate)P)
(K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yaa hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@Yvk F(strlit "heap_ptr")4)Ya9R eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ylg6 {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YabC,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=Y9e hp n /\Ya9U(memory t)hp p len n /\YaG(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaB(Ybzn YabC)YcB2 _ _ _ eq_refl E)as(u & Low & Decl).
destruct(YUU s u _(n2w 20)(proj1 M)Low)as(_ & ->).
destruct(returned_decl(strlit "first")One YdYw YbQA _ _ _ Decl)as(v & z & R & Body & ->).
destruct(installed_split_first F s v R)as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in *.
destruct(YaB(Ybzn YbQA) (Dec(strlit "count")One YcB6 Ycbm)_ _ _ eq_refl Body)as(w & Checked & Counted).
destruct(YUU b w _(n2w 21)(proj1 M)Checked)as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v & fin & Count & More & ->).
assert(Fb:Ya b(strlit "first")first)by apply YaS.
cbn[YcB6 loc eval]in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in *.
destruct(YaB(Ybzn Ycbm)YaEn _ _ _ eq_refl More)as(y & Lim & Alloc).
destruct(YUU c y _(n2w 22)(proj1 M)Lim)as(_ & ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yav;[congruence|apply Yav;congruence]).
exists(w2n cnt);split;[exact Small|];exact(YhBr c fin hp p len first(w2n cnt)ret M H Hi
(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)
ltac:(apply Yav;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaS)Small Cap Alloc).
Qed.
Theorem Yjhw {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YahT,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=Y9e arr n /\n<1073741824 /\Ya9U(memory t)arr p len n /\(0<n ->arr=hp) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq YaEo YabC,s)=(Some(panSem.Return ret),t))in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn YaEo s)in E;change YaEo with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with
|(None,u)=>evaluate(YabC,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with |(None,u)=>evaluate(YabC,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Ylg6 s t hp p len ret M H Hi P L Cap E)as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End QcCR.

Module QeF.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Parameters.
Import Qfh Qcqp QcCR QbV7 QbFA Qcgt Qbti Qad QaS Qfr QWk.
Definition Ybi1 {F}(s:state 64 F)arr h n:=forall j,j<n ->
exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr /\memory s(YpN arr j)=Word len /\YuY h ptr len.
Theorem Ygcq {F}(s t:state 64 F)hp p len ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
w2n len<=2^32 ->w2n YF<=w2n p ->w2n p+w2n len+8<=w2n hp ->
evaluate(YahT,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=Y9e arr n /\n<1073741824 /\Ybi1 t arr hp n /\
(0<n ->arr=hp) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M Hp Cap P L Size Lo Top Run.
destruct(YeBB s t hp p len ret M Hp Cap P L Size Run)as(arr & n & A & B & Sizes & Loc & Floor).
destruct(Yjhw s t hp p len ret M Hp Cap P L Size Run)as(arr' & n' & A' & B' & Ptrs & _).
rewrite A in A';unfold Y9e in A';injection A' as X Y;subst arr'.
rewrite !N.mod_small in Y by(change(dimword 64)with 18446744073709551616;lia);subst n'.
exists arr,n;split;[exact A|split;[exact B|split;[|auto]]].
intros j J;destruct(Sizes j J)as(bytes & Bound & Len);destruct(Ptrs j J)as(off & Small & Ptr).
exists(p+off)%w,(n2w bytes);split;[exact Ptr|split;[exact Len|]].
assert(Addr:w2n(p+off)%w=w2n p+w2n off)by(rewrite <-(n2w_w2n off)at 1;apply Yq;pose proof(w2n_lt hp);lia).
apply Ydy5;[lia|lia|exact Cap|rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;change(2^32)with 4294967296 in Bound;lia|change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia]].
Qed.
Definition Yod {F}(s:state 64 F)arr h n:=forall j,j<n ->
exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr /\memory s(YpN arr j)=Word len /\(YuY h ptr len /\ len<>n2w 0).
End QeF.

Module Qgc.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QeF Qcqp Qal2 Qfr Qfh Qad.
Definition Y7W {F}(s:state 64 F)(h arr:word64)n:=
Yo s h /\Ya s(strlit "slice_arr")arr /\Ya s(strlit "n")(n2w n) /\n<=2^32 /\
w2n arr+16*n<=w2n h /\Yod s arr h n.
Lemma YbsR h next ptr len:w2n h<=w2n(next:word64) ->YuY h ptr len ->YuY next ptr len.
Proof. intros G(S & V);split;[exact S|intros Pos;destruct(V Pos)as(D & Low & High);split;[exact D|split;[exact Low|lia]]]. Qed.
Theorem YfOS {F}(s t:state 64 F)arr h base next n:
Yod s arr h n ->w2n arr+16*n<=w2n(base:word64) ->w2n h<=w2n next ->
(forall a,w2n a+8<=w2n base ->memory t a=memory s a) ->Yod t arr next n.
Proof.
intros V Room Grow W j I;destruct(V j I)as(ptr & len & P & L & R & Nz);exists ptr,len;unfold YpN in *.
rewrite !W by(rewrite Yq;pose proof(w2n_lt base);lia);split;[exact P|split;[exact L|exact(conj(YbsR h next ptr len Grow R)Nz)]].
Qed.
Theorem Yfjh {F}(s:state 64 F)base h n:
YbmG s base n n(w2n h) ->w2n YF<=w2n base ->w2n h<=w2n Yy ->
Yod s base h n.
Proof.
intros P Low Cap j I;destruct(YlNR s base h n j P Low Cap I)as(ptr & len & Ptr & Len & Range).
destruct(P j I)as(buf & bytes & _ & _ & Bound & _ & Length);rewrite Len in Length;injection Length as Eq.
assert(Nz:len<>n2w 0)by(intro Z0;rewrite Z0 in Eq;apply(f_equal w2n)in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yazq in Ptr,Len;rewrite(N.mul_comm j 16)in Ptr,Len;exists ptr,len;split;[exact Ptr|split;[|exact(conj Range Nz)]].
unfold YpN;rewrite <-word_add_n2w,WORD_ADD_ASSOC;exact Len.
Qed.
Theorem YcXF {F}(s head:state 64 F)h arr n:
Y7W s h arr n ->
(forall key,List.In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) ->
(forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->
Ya head(strlit "slice_arr")arr /\Ya head(strlit "n")(n2w n) /\Yod head arr h n.
Proof.
intros(Hp & Arr & Count & Bound & Room & V)Keys Old;split;[unfold Ya;rewrite Keys by(cbn;auto);exact Arr|split].
- unfold Ya;rewrite Keys by(cbn;auto);exact Count.
- exact(YfOS s head arr h h h n V Room(N.le_refl _)Old).
Qed.
End Qgc.

Module Qcgu.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.
Import Qal2 QcCQ QaNP QPi Qab QfV QaS Qaf QbD Qaa QcF QJ Qdf Qav Qgm Qai QEE Qfl QcJ QaSm Qdw.
Theorem Yf6E {F}(s t:state 64 F)hdr wd n ret:
mapped s ->YaG(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->
eval s(YkL(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->
exists base top u last,reached Yv8 s YKl u /\
evaluate(YKl,u)=(Some(panSem.Return ret),last) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")(n2w n) /\Ya u(strlit "wr")wd /\
Yo u top /\w2n hdr<=w2n base /\w2n base+n*16+16<=w2n top /\w2n top<=w2n Yy /\
YbmG u base n n(w2n top) /\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\(Ycw s hdr ->Ycw u hdr).
Proof.
intros M Floor D Count Bound Run.
destruct(YgMn s t hdr wd ret M Floor D Run)as(v & base & hp & head & last & Hit & Phase & Val & I & Nn & W & Array & Hp & Low & Room & Cap & Mem & Table).
rewrite Count in Val;injection Val as <-;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by
(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
change(evaluate(Seq YaeR YKl,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qav.Ydl YaeR _ head last ret(fun x y v X=>YfQ YaeR eq_refl x y _ X)Phase)as(u & Loop & Tail).
assert(Prefix:YbmG head base n 0(w2n hp))by(intros k K;lia).
destruct(YhpZ head u base hp 0 n(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)Array I Nn ltac:(lia)Bound Prefix Loop)
as(top & Ht & TRange & Filled & Keys & Older).
exists base,top,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybl(strlit "nwd")YaeR eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybl(strlit "wr")YaeR eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[exact Low|split;[lia|split;[lia|split;[exact Filled|]]]]]]].
split;[intros a Fit;rewrite Older by lia;rewrite Mem;reflexivity|].
intro Tab;apply(Yqm head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.

Theorem Yi2S {F}(s t:state 64 F)hdr wd n ret:
mapped s ->YaG(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->
eval s(YkL(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->
exists base top u last,reached Yv8 s YKl u /\
evaluate(YKl,u)=(Some(panSem.Return ret),last) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")(n2w n) /\Ya u(strlit "wr")wd /\
Yo u top /\w2n hdr<=w2n base /\w2n base+n*16+16<=w2n top /\w2n top<=w2n Yy /\
YbmG u base n n(w2n top) /\(Ycw s hdr ->Ycw u hdr).
Proof.
intros M Floor W N B Run;destruct(Yf6E s t hdr wd n ret M Floor W N B Run)
as(base & top & u & last & Hit & Phase & Arr & Num & Out & Hp & Lo & Room & Cap & Prefix & _ & Table).
exists base,top,u,last;repeat first[assumption|split].
Qed.
End Qcgu.

Module QbFS.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Import QaNP Qb8v.
Import Qgu QbRQ QbCg QaW.
Import Qf6 Qbjs Qgc Qcgu.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y7W entry mark arr n ->(0<n ->Yw9 start hdr arr) ->YdFR entry hdr lower.
Theorem YlEP input ctxt s0 k s t hdr wd(n:N)ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yv8 s ->YaG(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycw s hdr ->
eval s(YkL(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
descriptor_builder_results start hdr lower ->evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached Yv8 s YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\Ycw u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved Build E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yi2S s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)
as(base & top & b & last & Hit & Phase & Arr & Nn & Wb & Hp & Before & Range & Limit & Prefix & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")args)YI2 b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached Yv8 s YI2 u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(YwH _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaG(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Yb05 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y7W entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(Yfjh b base top n Prefix);[destruct Tab as(bs & tab & _ & _ & L & Lo & Hi & _);lia|exact Limit]. }
eapply(Yd3h input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(Build entry top base n Enter Fields(fun _=>or_introl Before))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QbFS.

Module QgU.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl Qey.
Import QaW.
Import Qf6 QbFS Qbjs Qgc QeF.
Import QcJ QY Qat QdB.
Lemma Ye17 {F}(pre last:state 64 F)pl arr n ret:
Ya pre(strlit "pl")pl ->memory pre(pl+n2w 32)%w=Word arr ->memory pre(pl+n2w 40)%w=Word(n2w n) ->
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
eval pre(YkL(strlit "pl")32)=Some(ValWord arr) /\eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w n)).
Proof.
intros Pl Arr Count E;rewrite index_transactions_call in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl E)as(b & Call & _)end.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & v & mid & Args & _).
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(YkL(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(YkL(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yhm _ _ _ X)as(wx & ->);destruct(Yhm _ _ _ Y)as(wy & ->).
destruct(YJV _ _ _ _ X)as(px & Px & Ax);destruct(YJV _ _ _ _ Y)as(py & Py & Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold Yj in Ax,Ay;rewrite Arr in Ax;rewrite Count in Ay;injection Ax as <-;injection Ay as <-;auto.
Qed.
End QgU.

Module QdkB.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QaW.
Import Qf6 QbFS Qbjs Qgc QeF.
Theorem YlEN input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
YaG(w2n hdr)(globals pre) ->Ycw pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->
Yo pre mark ->eval pre(YkL(strlit "pl")32)=Some(ValWord arr) ->eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->Yw9 start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
descriptor_builder_results start hdr lower ->lower<=clock last ->exists b,reached indexed_transactions pre Yv8 b /\
evaluate(Yv8,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd /\YaG(w2n hdr)(globals b) /\Ycw b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved Build EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8 pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre Yv8 b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yhv _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Yb05 pre b Yac0(w2n hdr)C Floor Call)|]]]].
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y7W entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
exact(Yd3h input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(Build entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QdkB.

Module QbI4.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14 QOc.
Import QaVU Qb1W QboM Qai.

Import Qf6 Qau Qaj Qad QaM Qa30 Qgc QbFS Qbjs QeF Qfh Qak5 Qa3Z QapS QwB Qdz.
Definition YfOM {F}(start:state 64 F)hdr lower:=forall row t h arr n i,
reached QG.entry_call start YkH row ->YayV row hdr h ->Yawa row h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yod row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(YkH,row)=(None,t) ->lower<=clock t ->Yawa t h /\Yod t arr h n.
Lemma YcPe {F}(s:state 64 F)h:YcPd s h ->Yawa s h.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & Root & _);exists(n2w 0),(fun _:word64=>False),(fun _:word64=>leaf_block).
split;[exact Root|split;[left;reflexivity|split;[intros n[]|split;[intros n off[]|split;intros n[]]]]].
Qed.
Theorem Yir7 input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YfOM start hdr lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved RowResult entry mark arr n Enter Call Order h head t Hp Low Owned Inv Loc I0 Keys Old Loop End.
pose proof Call as(H & _ & _ & Bound & Room & _);unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
destruct(YcXF entry head mark arr n Call Keys Old)as(Arr & Count & V).
pose proof(Yn _ _ _ _ _ _ Enter Loc)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeBK start mark hdr lower M(Yad _ _ _ D)Low Prior Saved)as Writes.
assert(All:forall fuel s,clock s=fuel ->reached Yur head Yur s ->YayV s hdr mark ->
Yawa s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->
evaluate(Yur,s)=(None,t) ->Yawa t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YkH,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YkH,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ YkH eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YdrH input ctxt s0 k(dec_clock s)hdr arr D M(Yad _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu & Vu).
destruct Tree as(Graph & Tab & Hm);pose proof(Yfef input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+ unfold Ya;rewrite(Ybl(strlit "slice_arr")YkH eq_refl _ _ _ B Logic.I);exact A.
+ unfold Ya;rewrite(Ybl(strlit "n")YkH eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv(YcPe head mark Owned)Arr Count V Loop).
Qed.
End QbI4.

Module QaQX.
Import Base.
Import words.
Import panSem.
Import Qfh Qfr QeF.
Open Scope N_scope.

Class DescriptorPairCheck := { accept_pair : word 64 -> word 64 -> word 64 -> Prop }.
Definition YeR6 : DescriptorPairCheck :=
{| accept_pair := fun h ptr len => YuY h ptr len /\ len <> n2w 0 |}.

Definition Yng `{check : DescriptorPairCheck} {F}
(s : state 64 F) (arr h : word 64) (n : N) := forall j,j < n ->
exists ptr len,memory s(arr+n2w(16*j))%w = Word ptr /\
memory s(YpN arr j) = Word len /\ @accept_pair check h ptr len.
End QaQX.

Module Qbk5.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QeF Qfh Qaj7 Qb1T QJ Qpk QaEq QHX Qg1 Qfr.
Definition YdrI:exp 64:=Op asm.Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma YbRd {F}(s:state 64 F)e a w v:
eval s e=Some(ValWord a) ->memory s a=Word w ->eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A Cell;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;intros[= <-];reflexivity|discriminate].
Qed.
Theorem YdAp {F}(s:state 64 F)arr h n j ls rt:
code s=Yi ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")(n2w j) ->
Yod s arr h n ->j<n ->QJ.entry_call s(strlit "mpt_set")YbsK setter_body ls rt ->
exists ptr len,Ya(set_locals ls(dec_clock s))(strlit "vptr")ptr /\Ya(set_locals ls(dec_clock s))(strlit "vlen")len /\(YuY h ptr len /\len<>n2w 0).
Proof.
intros C Arr I V J(vs & Args & Look & _);destruct(V j J)as(ptr & len & P & L & Range).
assert(Pa:eval s Ya0Z=Some(ValWord(arr+n2w(16*j))%w)).
{ unfold Ya0Z;rewrite(Yud s _ _ arr(n2w j)16 Arr I);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s YdrI=Some(ValWord(YpN arr j))).
{ cbn[YdrI eval extra.OPT_MMAP];rewrite Arr,I;
change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(YpN arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold YpN;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");panLang.Load One Ya0Z;panLang.Load One YdrI]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "m"))),(eval s(Var Global(strlit "mpt_key_scratch"))),(eval s(Var Local(strlit "klen")));try discriminate Args.
destruct(eval s(panLang.Load One Ya0Z))as[pointerValue|]eqn:Pr;[|discriminate];destruct(eval s(panLang.Load One YdrI))as[lengthValue|]eqn:Le;[|discriminate].
pose proof(YbRd s _ _ _ _ Pa P Pr)as ->;pose proof(YbRd s _ _ _ _ La L Le)as ->;injection Args as <-.
unfold lookup_code in Look;rewrite C,YaGw in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate].
exists ptr,len;split;[|split;[|exact Range]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qbk5.

Module QdkC.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0.
Theorem YiPO {F}(s t:state 64 F)h:
YHr s h ->(forall a,w2n h<=w2n a ->memory t a=memory s a) ->Yawa t h.
Proof.
intros(hp & root & live & kinds & (_ & _ & _ & H & _ & _ & _ & _ & _ & High & _ & Blocks & Graph & _) & (V & C & E) & R & In)W.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yq by lia;lia. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & I & Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Yli kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(Y2u h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(Yay7 _ _ _ Cell)as(n & off & I & -> & Room & _);exact(Fit n off I Room).
- split.
+ apply(holds_local(Yary live)(memory s)(memory t));[|exact C];intros a(n & I & ->);apply Fit;[exact I|pose proof(Yoo(kinds n));lia].
+ intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
* intros i B;unfold YmR;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdkC.

Module Qcqq.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
Ycw s hp ->w2n hp<=w2n next -> FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycw t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as <-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yi evaluate.

Import QdkC Qa30 QeF QaUs Qfh Qfr.
Theorem YdAo {F}(row st:state 64 F)h arr dst i n:
code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
w2n dst+16<=w2n arr ->w2n arr+16*n<=w2n h ->Yod row arr h n ->
YHr row h ->follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->
Yawa st h /\Yod st arr h n /\globals st=globals row.
Proof.
intros C Ix Key Low Room V Graph(b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
inversion SeqEdge;subst;destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaZw entry z dst i val C D0 W ltac:(pose proof(w2n_lt arr);lia)Run)as(width & Limit & _ & G & Mem).
assert(Older:forall a,w2n arr<=w2n a ->memory z a=memory row a)by(intros;apply Mem;right;lia).
split;[apply(YiPO row _ h Graph);intros;apply Older;lia|].
split;[|exact G].
intros j J;destruct(V j J)as(ptr & len & P & L & R);exists ptr,len.
change(memory z(arr+n2w(16*j))%w=Word ptr /\memory z(YpN arr j)=Word len /\(YuY h ptr len /\len<>n2w 0)).
unfold YpN in *;rewrite !Older by(rewrite Yq;pose proof(w2n_lt h);lia);auto.
Qed.
End Qcqq.

Module Qb8x.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 Qb1T QfV QbmT QcF Qab Qaj QG QaS Qau QDv QauC.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QbFN Qc0 Qav QaEq Qam.
Import QbfE QbCc QbM9 QOc Q14 Qafr QaY QbN.
Local Opaque guestAst Yi evaluate.
Import Qcge QboM Qai QbCd.

Import QbI4 Qbk5 Qcqq Qa30 Qfh QaUs QeF Qcgc QanQ Qbjs QbmT.
Definition YhiE `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)lower:=forall s t h hdr arr n ptr len ret,
reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YHr s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YuY h ptr len /\len<>n2w 0) ->
Yng s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr) ->Ydyt s ->Ycw s hdr ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yawa t h /\Yng t arr h n.
Definition Yir9 {F} := @YhiE YeR6 F.
Theorem YfOO input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yir9 start lower ->YfOM start hdr lower.
Proof.
intros D start Effect row t h arr n i Seen(Graph & Tr & Hr)Fields Ar Count Ix LT Bound Low Room Values(key & Key & Safe)Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(Ybu3 _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(Ya3 _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]YkH row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YbgF _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YedL input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(Yez3 input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(Yc1p start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(YbI _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C YaGw Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkY;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YdAo row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
(YaBY row h Graph Fields)Path)as(Fst & Vst & Gl).
destruct(YcHe start row YkH M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YdAp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(Yc9c st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcU _ _ _ _ Inc)as(val & _ & ->).
exact(Effect(set_locals ls(dec_clock st))mid h hdr arr n ptr len v Visit Hin(YaBY st h Owned Fst)Ptr Len Good Vst Room Low Ord Order T Call Time).
Qed.
End Qb8x.

Module QbqS.
Import QaQX.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Import Qnk QQ6 QeF Qfr.
Definition Yaue {F}(s:state 64 F)h r:=exists hp live kinds,
YdT s h hp live kinds /\Ymw s h live kinds /\Ygq live r.
Theorem YhiH `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h root ret arr n:
Ya s(strlit "m")h ->Ya s(strlit "root")root ->Yaue s h root ->
Yng s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(YaKS,s)=(Some(panSem.Return ret),t) ->Yawa t h /\Yng t arr h n.
Proof.
intros Hm Root(hp & live & kinds & (_ & _ & _ & H & _ & _ & Room0 & _ & _ & High & _ & Blocks & Graph & _) & (V & C & E) & In)Desc Size Run.
destruct(YaZ6 s t h root ret Hm Root Run)as(_ & _ & Mem).
assert(New:memory t h=Word root)by(rewrite Mem;destruct(decide _);congruence).
assert(Other:forall a,a<>h ->memory t a=memory s a)by(intros;rewrite Mem;destruct(decide _);congruence).
split.
2:{ intros j J;destruct(Desc j J)as(ptr & len & P & L & Range);exists ptr,len;unfold YpN in *.
rewrite !Other;try assumption;try tauto;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(W:forall a,w2n h+16<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Other;intro Eq;subst;lia).
clear Desc Size n.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yq by lia;lia. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & I & Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[exact New|split;[exact In|split;[exact(holds_local(Yli kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(Y2u h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(Yay7 _ _ _ Cell)as(n & off & I & -> & Room & _);exact(Fit n off I Room).
- split.
+ apply(holds_local(Yary live)(memory s)(memory t));[|exact C];intros a(n & I & ->);apply Fit;[exact I|pose proof(Yoo(kinds n));lia].
+ intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
* intros i B;unfold YmR;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QbqS.

Module QdkD.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Theorem YiQA {F}(s t:state 64 F)h base:
YHr s h ->Yo s base ->(forall a,w2n h<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->Yawa t h.
Proof.
intros(hp & root & live & kinds & (_ & _ & _ & H & _ & _ & Room0 & _ & _ & High & _ & Blocks & Graph & _) & (V & C & E) & R & In)Hb W;unfold Yo in Hb;rewrite H in Hb;injection Hb as <-.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yq by lia;lia. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & I & Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Yli kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(Y2u h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(Yay7 _ _ _ Cell)as(n & off & I & -> & Room & _);exact(Fit n off I Room).
- split.
+ apply(holds_local(Yary live)(memory s)(memory t));[|exact C];intros a(n & I & ->);apply Fit;[exact I|pose proof(Yoo(kinds n));lia].
+ intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
* intros i B;unfold YmR;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdkD.

Module QcCS.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Import Qbec.
Import QOc QbyH QaaK.
Import alignment.
Import QWH QO8 QYC QEf.
Local Opaque guestAst.
Import QdkD QaUs Qa30 QeF Qfr Qad Qfh QL0.
Theorem Yk81 {F}(start st before:state 64 F)handle hp out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->Yo st hp ->
FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->child_run setter_body st Yapc before ->
forall a,Ygm out<=w2n a ->w2n a+8<=w2n hp ->memory before a=memory st a.
Proof.
intros M B Site Hm Hp Out Edge;unfold Yo in Hp.
destruct(YaYG start st M B Site)as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(YcBc start st setter_body M B eq_refl Site)as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcqG entry z hp n val Yc3 Yc2 YF out)as Transfer.
assert(Window:forall a,Ygm out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=Yij a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x ->;exact Hi).
assert(Safe:YxZ frame Yc3 Yc2 out).
{ apply YbBv;intros x ->;lia. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
exact Window.
Qed.
Theorem YhiI `{pair_check : DescriptorPairCheck} {F}(start st before:state 64 F)h arr n out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")h ->YHr st h ->Yng st arr h n ->
FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygm out<=w2n arr ->w2n arr+16*n<=w2n h ->
child_run setter_body st Yapc before ->Yawa before h /\Yng before arr h n.
Proof.
intros M Base At H Typed V Out Low Size Edge.
destruct Typed as(hp & root & live & kinds & Pool & Data & R & I).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & Room & _).
pose proof(Yk81 start st before h hp out M Base At H Hp Out Edge)as W.
split.
- apply(YiQA st before h hp);[exists hp,root,live,kinds;auto|exact Hp|intros;apply W;lia].
- intros j J;destruct(V j J)as(ptr & len & P & L & Range);exists ptr,len;unfold YpN in *.
rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);auto.
Qed.
End QcCS.

Module QbWp.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import QHu Qf1 QCd QdK QbP Qhp.


Lemma Yg9M {F}(c d:state 64 F)low:
mapped c ->YaG low(globals c) ->evaluate(mpt_ssz_start,c)=(None,d) ->YaG low(globals d).
Proof.
intros M A E;apply(Yp8 _(Ytr low)_(YCI _(Ytr low)YcQN(strlit "ssz_init") (YfZp low))mpt_ssz_start ltac:(vm_compute;reflexivity)c d None M A E Logic.I).

Qed.
Theorem Yg5e {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached QG.entry_call start p u ->
forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n YF<=w2n out.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YbbH Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YbbH Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbbH YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbbH mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YbbH YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7C d e hp(proj1 Md)Ptr Hi Mpt)as(out & Order & Stable).
destruct(Stable setter_site(proj2 setter_scratch_checks)p u T5 Mark)as(Val & Span).
intros actual Eq;rewrite Val in Eq;injection Eq as <-.
destruct(Yg9M c d _ Mc(Y8z entry a b c M0 Base Mem Sha Sponge)SSZ)as(cur & Cursor & Bound & _).
unfold Yo in Ptr;rewrite Ptr in Cursor;injection Cursor as <-;lia.
Qed.
End QbWp.

Module QbWq.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs QOc QL0 QwB Qak5 Qfh Qakw QO8 Qnk QaL Qm2 QWH QUO.
Import Qa30 QbqS Q14.
Definition YaRk {F}(s:state 64 F)h root:=exists nodes tags,Ygq nodes root /\holds(Yli tags nodes)(memory s) /\Ymw s h nodes tags.
Lemma YjPC {F}(s:state 64 F)h:YaRk s h(n2w 0).
Proof.
exists(fun _:word64=>False),(fun _:word64=>leaf_block);split;[left;reflexivity|].
split;[intros n[]|split;[intros n off[]|split;intros n[]]].
Qed.
Theorem YeCB {F}(s:state 64 F)h root:
path_returned_root s h root ->YaRk s h root ->Yaue s h root.
Proof.
intros(hp & out & dst & sec & live & kinds & Hp & Out & Dst & Room & Low & Dlow & High & Sec & Blocks & Graph & Valid & Paths & Height)
(nodes & tags & Vr & TypedGraph & (Value & Cache & Edges)).
set(both:=fun n=>live n /\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A & B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yli kinds both)(memory s)).
{ intros n I;destruct I as(A & B);destruct(Graph n A)as(Tag & L);destruct(TypedGraph n B)as(_ & R).
split;[exact Tag|];rewrite <-(K n(conj A B))in R;unfold YGP in *;destruct(kinds n);try exact Logic.I.
- apply Yby4;assumption.
- intros i LT;apply Yby4;auto. }
exists hp,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+ intros n I;apply High,I.
+ split;[exact Sec|split].
* split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
* split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key & len & Ptr & Len & V & Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c & C & Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(Yby4 live nodes root Valid Vr)].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+ intros n I;exact(Cache n(proj2 I)).
+ intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QbWq.

Module QcUD.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import SourceSemantics Parameters.
Import QaAe Qfh QwB QaL.
Definition YjNu h kind(m:YxR)(node:word64):=
forall off,YRi kind=Some off ->ordinaryDomain(node+n2w off)%w /\ordinaryDomain(node+n2w(off+8))%w /\
YuY h(theWord(m(node+n2w off)%w))(theWord(m(node+n2w(off+8))%w)).
Lemma Yesj h base live kinds kind before after:
YjG(w2n base)live kinds ->holds(Y2u h kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->YjNu h kind after base ->
holds(Y2u h(Yg6 kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Blocks V Keep New.
assert(V':holds(Y2u h kinds live)after).
{ eapply(holds_local _ before after);[|exact V];intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & In & -> & Limit & _).
pose proof(proj1 Blocks n In);pose proof(w2n_lt base);apply Keep;rewrite Yq;lia. }
intros n off[In| ->]Kind.
- assert(D:n<>base)by(intro Eq;subst n;pose proof(proj1 Blocks base In);destruct(kinds base);cbn[Yde]in *;lia).
unfold Yg6 in Kind;destruct(decide _)in Kind;[contradiction|];exact(V' n off In Kind).
- unfold Yg6 in Kind;destruct(decide _)in Kind;[exact(New off Kind)|contradiction].
Qed.


Lemma YiAV h:YuY h(n2w 0)(n2w 0).
Proof. split;[vm_compute;discriminate|discriminate]. Qed.
End QcUD.

Module Qcgv.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import QcUD QaAe Qfh QwB QbmO QaL Qad Qdr QAb.
Theorem YjLW {F}(s t:state 64 F)h hp live kinds ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->
YjG(w2n hp)live kinds ->holds(Y2u h kinds live)(memory s) ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\holds(Y2u h(Yg6 kinds hp branch_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H(Lo & Cap)Al Blocks V Run.
destruct(Yaqk s t hp ret(proj1 M)H Cap Al Run)as(R & Room & Fit & G & Keep).
destruct(Ycs1 s t hp ret(proj1 M)H Cap Al Run)as(_ & Zero).
split;[exact R|apply(Yesj h hp live kinds branch_block(memory s)(memory t)Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;injection Eq as <-;change(ordinaryDomain(hp+n2w 160)%w /\ordinaryDomain(hp+n2w 168)%w /\
YuY h(theWord(memory t(hp+n2w 160)%w))(theWord(memory t(hp+n2w 168)%w))).
assert(D:forall j,0<j<22 ->ordinaryDomain(hp+n2w(8*j))%w).
{ intros j J;change(w2n Yy)with 2952790016 in Fit;assert(P:w2n(hp+n2w(8*j))%w=w2n hp+8*j)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply Y5E;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;change((w2n hp+8*j)mod 8=0);lia]. }
split;[exact(D 20 ltac:(lia))|split;[exact(D 21 ltac:(lia))|]].
change(160)with(8*20);change(168)with(8*21);rewrite(Zero 20 ltac:(lia)),(Zero 21 ltac:(lia));apply YiAV.
Qed.
Theorem YjLZ {F}(s t:state 64 F)h hp live kinds nib len child ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YjG(w2n hp)live kinds ->
holds(Y2u h kinds live)(memory s) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\holds(Y2u h(Yg6 kinds hp extension_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H Cap Blocks V Ni Nl Ch Run.
assert(Sc:YBo(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaNP s t hp ret(proj1 M)H Cap Sc Run)as(R & Room & Fit & G & Keep).
split;[exact R|apply(Yesj h hp live kinds extension_block(memory s)(memory t)Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;discriminate Eq.
Qed.
End Qcgv.

Module Qcqr.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Import QAb Qdr Qcgv QbmO.
Import Parameters SourceSemantics.
Import alignment.
Lemma fresh_cache_domain(hp:word 64):sourceBase<=w2n hp ->w2n hp+24<=w2n Yy ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w.
Proof.
intros Lo Cap Al;change(w2n Yy)with 2952790016 in Cap.
assert(P:w2n(hp+n2w 16)%w=w2n hp+16)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply Y5E;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;change((w2n hp+16)mod 8=0);lia].
Qed.
Theorem Yevl {F}(s t:state 64 F)h hp live kinds k:
YjG(w2n hp)live kinds ->Ymw s h live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
holds(Y2u h(Yg6 kinds hp k)(fun x=>live x \/x=hp))(memory t) ->
aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w ->w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->
(match k with hashed_block=>False|leaf_block=>True|extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp
|branch_block=>forall i,i<16 ->YmR(memory t)hp i<>hp end) ->
Ymw t h(fun x=>live x \/x=hp)(Yg6 kinds hp k).
Proof.
intros Blocks(_ & Cache & Edges)W V Al D Len Fresh;split;[exact V|].
assert(Old:forall n,live n ->Yg6 kinds hp k n=kinds n).
{ intros n I;unfold Yg6;destruct(decide _)as[->|];[pose proof(proj1 Blocks hp I);pose proof(Yoo(kinds hp));lia|reflexivity]. }
assert(Fit:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);apply W;rewrite Yq;pose proof(w2n_lt hp);lia. }
split.
- intros n[I| ->];[|auto]. destruct(Cache n I)as(A & Dom & Bound).
rewrite Fit;[auto|exact I|pose proof(Yoo(kinds n));lia].
- intros n[I| ->];[|unfold Yg6;destruct(decide _);congruence].
rewrite Old by exact I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+ rewrite Fit;[exact Edges|exact I|rewrite K;cbn;lia].
+ intros i B;unfold YmR,Qtq.slot_address;rewrite Fit;[exact(Edges i B)|exact I|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem Yf1v {F}(s t:state 64 F)h hp live kinds ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->
YjG(w2n hp)live kinds ->Ymw s h live kinds ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\Ymw t h(fun x=>live x \/x=hp)(Yg6 kinds hp branch_block).
Proof.
intros M H(Lo & Cap)Al Blocks Data Run.
destruct(YjLW s t h hp live kinds ret M H(conj Lo Cap)Al Blocks(proj1 Data)Run)as(R & V).
destruct(Yaqk s t hp ret(proj1 M)H Cap Al Run)as(_ & Room & Fit & _ & Keep).
destruct(Ycs1 s t hp ret(proj1 M)H Cap Al Run)as(_ & Zero).
split;[exact R|apply(Yevl s t h hp live kinds branch_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- change 16 with(8*2);rewrite(Zero 2 ltac:(lia));vm_compute;discriminate.
- intros i B;unfold YmR,Qtq.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite(Zero(4+i)ltac:(lia)).
change(n2w 0<>hp);intro Eq;subst hp;change(w2n(n2w 0:word64))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
End Qcqr.

Module QdkE.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import QcUD QaAe Qfh QwB Qb1N QaL Qad Qpt QK5.
Lemma YjrK {F}(s t:state 64 F)hp nib nlen ptr len ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 48)%w=Word ptr /\memory t(hp+n2w 56)%w=Word len.
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "vptr")ptr /\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & P & L);destruct(YdDp entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind & Field & Length).
split;assumption.
Qed.
Theorem YjL4 {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n h<=w2n hp ->
YjG(w2n hp)live kinds ->holds(Y2u h kinds live)(memory s) ->YuY h ptr len ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\holds(Y2u h(Yg6 kinds hp leaf_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H Cap Floor Blocks V Range Nib Nlen Ptr Len Run.
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Yado s t hp ret(proj1 M)H Cap Sc Run)as(R & Fit & Bound & G & Keep).
destruct(YjrK s t hp nib nlen ptr len ret(proj1 M)H Nib Nlen Ptr Len Run)as(P & L).
destruct(YiSf s t hp nib nlen ptr len ret M H Cap Nib Nlen Ptr Len(proj1 Range)
ltac:(intro Pos;destruct(proj2 Range Pos)as(D & _ & End);rewrite(proj2 M);split;[exact D|lia])Run)
as(_ & v & n & f & _ & _ & _ & _ & Pd & Ld & _).
split;[exact R|apply(Yesj h hp live kinds leaf_block(memory s)(memory t)Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;injection Eq as <-;change(ordinaryDomain(hp+n2w 48)%w /\ordinaryDomain(hp+n2w 56)%w /\
YuY h(theWord(memory t(hp+n2w 48)%w))(theWord(memory t(hp+n2w 56)%w))).
rewrite P,L;rewrite(proj2(YP _ _ _ _ Run M))in Pd,Ld;auto.
Qed.
End QdkE.

Module QdkF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qb1N QWG Qae Qad.
Lemma leaf_tail_cache {F} (s t:state 64 F)base nib nlen ptr len ret:
Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yan4 guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)Yawv ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YbEx(strlit "nd")Yawv s t base ret Base V Run)as W.
unfold Ya in *.

match goal with |-memory t ?a=_=>specialize(W a);cbn[Yawv Yau0 field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem Yjq7 {F}(s t:state 64 F)hp nib nlen ptr len ret:
code s=Yi ->Yo s hp ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C H Ni0 Nl0 P0 L0 Run;unfold Yo in H.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "vptr")ptr /\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & Ptr & Len);exact(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl Ptr Len Tail).
Qed.
Lemma YiGT {F} (s t:state 64 F)base nib nlen child ret:
Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->
Ya s(strlit "child")child ->
evaluate(Yan4 guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0) /\memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)Ycmx ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YbEx(strlit "nd")Ycmx s t base ret Base V Run)as W.
unfold Ya in *.
split;
match goal with |-memory t ?a=_=>specialize(W a);cbn[Ycmx Yau0 field_value]in W;rewrite Nib,Nlen,Ch in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YiGB {F}(s t:state 64 F)hp nib nlen child ret:
code s=Yi ->Yo s hp ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C H Ni0 Nl0 Ch0 Run;unfold Yo in H.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 56)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & Child);exact(YiGT entry u hp nib nlen child ret Nd Ni Nl Child Tail).
Qed.
End QdkF.

Module QbWr.
Import QaQX.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Import QAb Qdr Qcgv QbmO.
Import Parameters SourceSemantics.
Import alignment.
Import Qcqr QdkE QdkF Qfh QeF Qfr.
Lemma YbRK `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp arr n size ret:
YZs s t hp size ret ->Yng s arr h n ->w2n arr+16*n<=w2n h ->w2n h<=w2n hp ->Yng t arr h n.
Proof.
intros(_ & _ & _ & _ & Keep)V Fit Low j J;destruct(V j J)as(ptr & len & P & L & R);exists ptr,len;unfold YpN in *.
rewrite !Keep by(left;rewrite Yq;pose proof(w2n_lt hp);lia);auto.
Qed.


Theorem YdwT {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->w2n h<=w2n hp ->
YjG(w2n hp)live kinds ->Ymw s h live kinds ->YuY h ptr len ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\Ymw t h(fun x=>live x \/x=hp)(Yg6 kinds hp leaf_block).
Proof.
intros M H(Lo & Cap)Al Low Blocks Data Range Ni Nl P L Run.
destruct(YjL4 s t h hp live kinds nib nlen ptr len ret M H Cap Low Blocks(proj1 Data)Range Ni Nl P L Run)as(R & V).
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Yado s t hp ret(proj1 M)H Cap Sc Run)as(_ & Room & Fit & _ & Keep).
pose proof(Yjq7 s t hp nib nlen ptr len ret(proj1 M)H Ni Nl P L Run)as Z.
split;[exact R|apply(Yevl s t h hp live kinds leaf_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- exact Logic.I.
Qed.
Theorem Yf1w {F}(s t:state 64 F)h hp live kinds nib nlen child ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->
YjG(w2n hp)live kinds ->Ymw s h live kinds ->child<>hp ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\Ymw t h(fun x=>live x \/x=hp)(Yg6 kinds hp extension_block).
Proof.
intros M H(Lo & Cap)Al Blocks Data Old Ni Nl Ch Run.
destruct(YjLZ s t h hp live kinds nib nlen child ret M H Cap Blocks(proj1 Data)Ni Nl Ch Run)as(R & V).
assert(Sc:YBo(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaNP s t hp ret(proj1 M)H Cap Sc Run)as(_ & Room & Fit & _ & Keep).
destruct(YiGB s t hp nib nlen child ret(proj1 M)H Ni Nl Ch Run)as(Z & Edge).
split;[exact R|apply(Yevl s t h hp live kinds extension_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- rewrite Edge;exact Old.
Qed.
End QbWr.

Module QdkG.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import Qcf3 QbWq QbWr Qfh QeF Qak5 QaUs QbqS Qad QWw Qab.
Local Opaque guestAst evaluate Yi.
Theorem YlAx `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h nib nlen ptr len ret arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->
Ycpo s h nib nlen ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
YuY h ptr len ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\Yaue t h r /\Yng t arr h count.
Proof.
intros M B At Buf Ni Nl Ptr Len Range Descs Room Run.
destruct(YgBS start s t h nib nlen ptr len ret M B At Buf Ni Nl Ptr Len Run)as(r & R & Struct).
destruct(YSf start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp & H & Low & Cap & Al).
destruct Buf as(hp0 & out & dst & old & sec & live & kinds & (P & _ & _ & Head & _) & _);rewrite H in P;injection P as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(empty:=fun _:word64=>False);set(tags:=fun _:word64=>leaf_block).
assert(Blocks:YjG(w2n hp)empty tags)by(split;[intros n[]|intros a b[]]).
assert(Data:Ymw s h empty tags)by(split;[intros n off[]|split;intros n[]]).
destruct(YdwT s t h hp empty tags nib nlen ptr len ret Ms H(conj Low Cap)Al ltac:(lia)Blocks Data Range Ni Nl Ptr Len Run)as(R' & More).
rewrite R in R';injection R' as <-.
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Yado s t r ret(proj1 Ms)H Cap Sc Run)as Fresh.
exists r;split;[exact R|split;[apply(YeCB t h r Struct)|exact(YbRK s t h r arr count 64 ret Fresh Descs Room ltac:(lia))]].
exists(fun x=>empty x \/x=r),(Yg6 tags r leaf_block);split;[right;right;reflexivity|split;[|exact More]].
intros x[[]| ->];unfold Yg6;destruct(decide(r=r))as[_|No];[|congruence].
split;[|exact Logic.I].
rewrite(YcV1 s t r nib nlen ptr len ret(proj1 Ms)H Ni Nl Ptr Len Run);reflexivity.
Qed.
End QdkG.

Module QdkH.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.
Import Qaae Q14 Qcf3 QzW.
Import asm.
Import QdkG QbfD QbqS QeF Qfh.
Theorem Ylz3 `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h dst vp vl arr n:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YaIJ)s ->
Yaya s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YuY h vp vl ->Yng s arr h n ->w2n arr+16*n<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YaIJ,s)=(None,t) ->
exists r,Ya t dst r /\Yaue t h r /\Yng t arr h n.
Proof.
intros M B Site(key & len & level & K & L & Lv & Bound & Buffer)P0 L0 Range V Room E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
unfold YaIJ in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite P0,L0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord vp;ValWord vl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w /\Ya entry(strlit "nlen")(len-level)%w)
by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Pt:Ya entry(strlit "vptr")vp /\Ya entry(strlit "vlen")vl)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
pose proof(Yf9f s h key len(w2n level)Buffer Bound)as Suffix;rewrite n2w_w2n in Suffix.
rewrite <-(word_sub_w2n len level)in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(YlAx start entry z h(key+level)%w(len-level)%w vp vl v arr n M B At Suffix(proj1 Ni) (proj2 Ni) (proj1 Pt) (proj2 Pt)Range V Room Leaf)as(r & -> & Ready).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End QdkH.

Module Qcqs.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QbfD Qaae QOc Q14.
Import QbbP QdkH QbWq QbqS QeF Qak5 Qfh QL0.
Lemma YgVP {F}(s:state 64 F)h r:Yaue s h r ->YaRk s h r.
Proof.
intros(hp & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _) & Data & Ch).
exists live,kinds;auto.
Qed.
Lemma YkNU {F}(s t:state 64 F)h r:memory t=memory s ->YaRk s h r ->YaRk t h r.
Proof.
intros W(nodes & tags & Child & Graph & V & Cache & E);exists nodes,tags;split;[exact Child|split;[rewrite W;exact Graph|]].
split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold Yc2K in *;rewrite W;exact E]].
Qed.
Definition Ybl1 `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h arr count:=exists ptr len,Ya s(strlit "vptr")ptr /\Ya s(strlit "vlen")len /\YuY h ptr len /\Yng s arr h count /\w2n arr+16*count<=w2n h.


Lemma YfeJ `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h arr count k v:k<>strlit "vptr" ->k<>strlit "vlen" ->Ybl1 s h arr count ->Ybl1(set_var k v s)h arr count.
Proof. intros P L(ptr & len & A & B & R);exists ptr,len;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;tauto. Qed.


Definition YdcZ `{pair_check : DescriptorPairCheck} {F}(t:state 64 F)h arr count:=exists r,Ya t(strlit "result")r /\(YaRk t h r /\Yng t arr h count) /\inactive(strlit "go")t.


Lemma YhiN `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h arr count r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->
(YaRk s h r /\Yng s arr h count) ->inactive(strlit "go")s ->evaluate(YXN,s)=(None,t) ->YdcZ t h arr count.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya3 _ _ _ _ E)as(u & Write & Rotate).
unfold Y2x in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrz _ _ _ _ G)in Write;rewrite(YMQ _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in * end.
pose proof(Yf6 no_reads(@YgZ F)Y8Z eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybl(strlit "result")Y8Z eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split.
{ destruct Ready as(Fields & V);split;[exact(YkNU en t h r(f_equal fst Obs)Fields)|].
unfold Yng in *;assert(W:memory t=memory en)by exact(f_equal fst Obs);rewrite W;exact V. }
unfold inactive,Ya;rewrite(Ybl(strlit "go")Y8Z eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.


Definition YfeN `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h arr count p:=forall s t,reached QG.entry_call start p s ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Yaya s h ->Ybl1 s h arr count ->
evaluate(p,s)=(None,t) ->YdcZ t h arr count.


Lemma YlAw `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h arr count k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "vptr" ->k<>strlit "vlen" ->
YfeN start h arr count p ->YfeN start h arr count(Dec k sh e p).
Proof.
intros N S G R K L V A B Next s t At Node Slot Own Source E;destruct(YxH _ _ _ _ _ _ _ _ At E)as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (Ybkj _ _ _ v K L V Own) (YfeJ _ _ _ _ _ v A B Source)Run)as(r & Res & Ready & Off).
exists r;split;[now apply YcI|split;[exact Ready|apply YcI;assumption]].
Qed.


Theorem YlAv `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->YfeN start h arr count Yeq.
Proof.
intros M B;unfold Yeq,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply YlAw;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own Source E;destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);
destruct(Ya3 _ _ _ _ Rest)as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrz _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
assert(Ref:Yaya en h)by(eapply Ybkj;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ybl1 en h arr count)by(unfold en;apply YfeJ;[discriminate|discriminate|exact Source]).
destruct Src as(ptr & len & Ptr & Len & Good & V & Room).
destruct(Ylz3 start en last h(strlit "r")ptr len arr count M B Leaf Ref Ptr Len Good V Room Choice)as(r & R & Typed & Vlast).
pose proof(conj(YgVP last h r Typed)Vlast)as Ready.
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(YhiN last t h arr count r);[rewrite Code;exact(YN _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybl(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybl(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qcqs.

Module QdkI.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QbfD QbbP Q14.
Import Qcqs QbWq QeF.
Lemma YlAa `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While Yff Yeq)s ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->
Yaya s h ->Ybl1 s h arr count ->evaluate(While Yff Yeq,s)=(None,t) ->YdcZ t h arr count.
Proof.
intros M B At Nd Slot Go Own Source E;assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YlAv start h arr count M B(dec_clock s)u Site Nd Slot Own Source Row)as(r & R & Ready & Off).
assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.


Theorem YlAm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Ya s(strlit "node")(n2w 0) ->Yaya s h ->Ybl1 s h arr count ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\YaRk t h r /\Yng t arr h count.
Proof.
intros M B At Nd Own Source Run;rewrite insertion_prologue_checked in Run,At;unfold YaBW,YaBT in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
unfold Yanw in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yff Yeq,entry))as[[o|]u]eqn:Loop.
- injection Run as -> _;exact(False_rect _(YfQ(While Yff Yeq)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:Yaya entry h)by(unfold entry;apply Ybkj;[discriminate|discriminate|discriminate|];apply Ybkj;[discriminate|discriminate|discriminate|];apply Ybkj;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ybl1 entry h arr count)by(unfold entry;repeat(apply YfeJ;[discriminate|discriminate|]);exact Source).
destruct(YlAa start entry u h arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Buf Src Loop)as(r & R & Ready & Off).
destruct(Yly u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QdkI.

Module QcUE.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QaqJ.

Import QUO.
Import Q14 Q8n Qbk2 QbWg.
Import Qaae QbfD QbCb QaRI QdkI Qcqs QbWq QbqS Qfh QeF.
Lemma YlAl `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCc s ->
Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Y03 s h ->Ybl1 s h arr count ->
evaluate(YCc,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\YaRk t h r /\Yng t arr h count.
Proof.
intros M B At H Old Own(vp & vl & P & L & Good & V & Room)E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(Ya3W s h Own)as(key & len & Pair & Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P,L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:Yaya entry h).
{ exists key,len,(n2w 0);unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
assert(Src:Ybl1 entry h arr count).
{ exists vp,vl;split;[|split;[|exact(conj Good(conj V Room))]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(YlAm start entry z h arr count v M B Visit N Key Src Run)as(r & -> & Fields & Keep).
exists r;split;[|split;[|exact(conj Fields Keep)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.


Lemma YlAk `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBp s ->
Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Yng s arr h count ->
evaluate(YBp,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\YaRk t h r /\Yng t arr h count.
Proof.
intros M B At H Old Own E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
change(OPT_MMAP(eval s)Y26=Some vs)in Args;unfold Y26 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_ =>
cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yeqn entry z v(YN _ _(proj1 M)_ _ Visit)N Run)as(-> & Mem & G).
exists(n2w 0);split;[|split];try solve[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity] || assumption || reflexivity].
split;[apply YjPC|change(Yng z arr h count);unfold Yng;rewrite Mem;exact Own].
Qed.


Lemma YhiJ `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Y2g s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->
Y03 s h ->Ybl1 s h arr count ->evaluate(Y2g,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\Yaue t h r /\Yng t arr h count.
Proof.
intros M B Site Handle Root Forest Src E.
pose proof(YfS9 start s t h M B Site Handle Root Forest E)as(q & Hw & Q & Tree).
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in * end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YBp YCc)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YBp YCc s w G))as At.
assert(Fields:exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\YaRk t h r /\Yng t arr h count).
{ destruct(negb _)eqn:Side.
- destruct Src as(ptr & len & _ & _ & _ & V & _);exact(YlAk start s t h arr count M B At Handle Root V E).
- exact(YlAl start s t h arr count M B At Handle Root Forest Src E). }
destruct Fields as(r & _ & R & Data & V);unfold Ya in R,Q;rewrite Q in R;injection R as <-.
exists q;exact(conj Hw(conj Q(conj(YeCB t h q Tree Data)V))).
Qed.
End QcUE.

Module QbtB.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import QaIg QbWi QaTy.
Import QahE QbWj QaMe.
Import QbWr Qakw Qfh QeF Qak5 Qab.
Definition YabP `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds r kind arr count:=
exists next more ks,YdT t h next more ks /\Ymw t h more ks /\Yng t arr h count /\more r /\ks r=kind /\
(forall n,live n ->more n /\ks n=kinds n) /\(forall key len,YeN s h hp live kinds key len ->YeN t h next more ks key len).




Theorem YlAg `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds x y z nib len child arr count ret:
let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib len ->Ygq live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\YabP s t h hp live kinds hp extension_block arr count.
Proof.
intros args call M B At Pool Buf Valid X Y Z Data Descs RoomD E.
destruct(YaDP s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(N:Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")len /\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(YSf start entry(Yh guestFn_node_new_ext)M B eq_refl Site)as(base & PH & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(Yoo(kinds hp));lia]. }
destruct(Yf1w entry u h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_ & More).
assert(Sc:YBo(List.map strlit["nib";"nlen";"child"])entry)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaNP entry u hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(YbRK entry u h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(Ydad start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
rewrite End;split;[exact R|exists(Yaa hp(n2w 56)),(fun x=>live x \/x=hp),(Yg6 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yg6;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yg6;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(Yoo(kinds hp));lia|reflexivity]].
Qed.
End QbtB.

Module QcUF.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qfh QaAe QwB QaL QbyE QAJ QaVQ.
Lemma Yjiv {F}(s t:state 64 F)(hp h killed:word64)live kinds:
code s=Yi ->YjG(w2n hp)live kinds ->live killed ->Ya s(strlit "node")killed ->
holds(Y2u h kinds live)(memory s) ->evaluate(YV4,s)=(None,t) ->holds(Y2u h kinds live)(memory t).
Proof.
intros C Blocks In Node V E;apply(holds_local _(memory s)(memory t));[|exact V].
intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & Nn & -> & Room & Kind).
pose proof(proj1 Blocks n Nn)as Fn;pose proof(proj1 Blocks killed In)as Fk;pose proof(w2n_lt hp)as Dim.
assert(Sz:32<=Yde(kinds killed))by(destruct(kinds killed);cbn[Yde];lia).
apply(YgcO s t killed n(Yde(kinds n))off C Node E);try lia.
- destruct(decide(killed=n))as[Eq|D];[left;exact Eq|right;unfold Yajr;destruct(proj2 Blocks killed n In Nn D);lia].
Qed.
Lemma YlGF {F}(s t:state 64 F)(hp h addr:word64)live kinds:
YjG(w2n hp)live kinds ->YaeC kinds live addr ->
(forall a,a<>addr ->memory t a=memory s a) ->holds(Y2u h kinds live)(memory s) ->holds(Y2u h kinds live)(memory t).
Proof.
intros Blocks Link Frame V;apply(holds_local _(memory s)(memory t));[|exact V].
intros a Cell;apply Frame;intro Eq;subst a;exact(Yf33 hp live kinds h Blocks addr Link Cell).
Qed.
End QcUF.

Module QcCT.
Import QaQX.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Import QAb Qdr Qcgv QbmO.
Import Parameters SourceSemantics.
Import alignment.
Import QcUF QeF Qfr.
Theorem YfeO `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds owner off child arr count:
YjG(w2n hp)live kinds ->live owner ->32<=off ->off+8<=Yde(kinds owner) ->
YaeC kinds live(owner+n2w off)%w ->child<>owner ->
(forall a,memory t a=if decide(a=(owner+n2w off)%w)then Word child else memory s a) ->
Ymw s h live kinds ->Yng s arr h count ->
w2n arr+16*count<=w2n h ->w2n h<=w2n owner ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros Blocks I Lo B Link Ne W(V & Cache & E)Descs Size Low.
pose proof(w2n_lt hp)as Dim;pose proof(proj1 Blocks owner I)as Fo.
assert(Other:forall a,a<>(owner+n2w off)%w ->memory t a=memory s a)by(intros;rewrite W;destruct(decide _);congruence).
assert(Same:forall n k,live n ->k+8<=Yde(kinds n) ->(n+n2w k)%w=(owner+n2w off)%w ->n=owner /\k=off).
{ intros n k J Bound Eq;pose proof(proj1 Blocks n J);apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia.
destruct(decide(n=owner))as[->|Away];[split;[reflexivity|lia]|destruct(proj2 Blocks n owner J I Away);lia]. }
split.
- split;[exact(YlGF s t hp h(owner+n2w off)%w live kinds Blocks Link Other V)|split].
+ intros n J;destruct(Cache n J)as(A & D & Bound);split;[exact A|split;[exact D|]];rewrite Other;[exact Bound|].
intro Eq;destruct(Same n 16 J ltac:(pose proof(Yoo(kinds n));lia)Eq);lia.
+ intros n J;specialize(E n J);destruct(kinds n)eqn:K;try exact E.
* rewrite W;destruct(decide _)as[Eq|_];[destruct(Same n 48 J ltac:(rewrite K;cbn;lia)Eq)as[-> _];exact Ne|exact E].
* intros i Small;unfold YmR,Qtq.slot_address;rewrite W;destruct(decide _)as[Eq|_];[|exact(E i Small)].
destruct(Same n(32+i*8)J ltac:(rewrite K;change(32+i*8+8<=176);lia)Eq)as[-> _];exact Ne.
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Bound;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
intros j J;destruct(Descs j J)as(p & l & P & L & R);exists p,l;unfold YpN in *.
rewrite !Older by(rewrite Yq;pose proof(w2n_lt h);lia);auto.
Qed.
End QcCT.

Module QbqT.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qfh QaAe QwB QaL QaF QiQ.
Lemma YaSx kind off:YRi kind=Some off ->off+16<=Yde kind.
Proof. destruct kind;intro K;try discriminate K;injection K as <-;cbn[Yde];lia. Qed.
Theorem YkG9 {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len:
YjG(w2n hp)live kinds ->live node ->YRi(kinds node)=Some off ->
holds(Y2u h kinds live)(memory s) ->YuY h ptr len ->
Ya s key node ->Ya s vk ptr ->Ya s lk len ->
evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->
holds(Y2u h kinds live)(memory t).
Proof.
intros(Fit & Sep)In Kind V Range N P L A B.
destruct(header_store s u key node off(Var Local vk)ptr N P A)as(Lu & Gu & W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact N).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_ & _ & W2).
intros m k Im Km;destruct(V m k Im Km)as(Pd & Ld & Old);split;[exact Pd|split;[exact Ld|]].
pose proof(Fit node In)as Fn;pose proof(Fit m Im)as Fm;pose proof(YaSx _ _ Kind);pose proof(YaSx _ _ Km);pose proof(w2n_lt hp).
destruct(decide(m=node))as[->|Ne].
- rewrite Kind in Km;injection Km as <-.
assert(D:(node+n2w off)%w<>(node+n2w(off+8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia).
rewrite !W2;repeat destruct(decide _);try congruence;rewrite W1;destruct(decide _);[exact Range|contradiction].
- assert(Away:forall i j,i<=k+8 ->j<=off+8 ->(m+n2w i)%w<>(node+n2w j)%w).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;destruct(Sep m node Im In Ne);lia. }
assert(Keep:forall i,i<=k+8 ->memory t(m+n2w i)%w=memory s(m+n2w i)%w).
{ intros i Bound;rewrite W2;destruct(decide _)as[Eq|];[exfalso;exact(Away i(off+8)Bound ltac:(lia)Eq)|].
rewrite W1;destruct(decide _)as[Eq|];[exfalso;exact(Away i off Bound ltac:(lia)Eq)|reflexivity]. }
rewrite !Keep by lia;exact Old.
Qed.
End QbqT.

Module QcCU.
Import QaQX.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Import QAb Qdr Qcgv QbmO.
Import Parameters SourceSemantics.
Import alignment.
Import QbqT QaF QiQ QeF Qfr.
Lemma YhTb(hp:word64)live kinds:
YjG(w2n hp)live kinds ->forall n,live n ->~YbRW kinds live(n+n2w 16)%w.
Proof.
intros(Fit & Sep)n I Cell;destruct(Yay7 _ _ _ Cell)as(m & k & J & Eq & Room & Bound).
pose proof(Fit n I);pose proof(Fit m J);pose proof(Yoo(kinds n));pose proof(w2n_lt hp).
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia.
destruct(decide(n=m))as[->|Ne];[destruct Bound as[[_ B]|[_ B]];lia|destruct(Sep n m I J Ne);lia].
Qed.
Theorem YfeM `{pair_check : DescriptorPairCheck} {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len arr count:
YjG(w2n hp)live kinds ->live node ->YRi(kinds node)=Some off ->
Ymw s h live kinds ->YuY h ptr len ->
Ya s key node ->Ya s vk ptr ->Ya s lk len ->
Yng s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->
evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros Blocks I Kind(V & Cache & E)Range Node P L Descs Size Low A B.
pose proof(YkG9 s u t h hp live kinds node off key vk lk ptr len Blocks I Kind V Range Node P L A B)as New.
destruct(header_store s u key node off(Var Local vk)ptr Node P A)as(Lu & _ & W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_ & _ & W2).
assert(W:forall a,~YbRW kinds live a ->memory t a=memory s a).
{ intros a No;rewrite W2;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|].
rewrite W1;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|reflexivity]. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a)by(intros a Cell;apply W;exact(Yf33 hp live kinds h Blocks a Cell)).
split.
- split;[exact New|split].
+ intros n In;destruct(Cache n In)as(Al & D & Sz);rewrite W;[auto|exact(YhTb hp live kinds Blocks n In)].
+ intros n In;specialize(E n In);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact In|right;rewrite K;reflexivity]].
* intros i Lim;unfold YmR;rewrite G;[exact(E i Lim)|exists n;split;[exact In|right;rewrite K;exists i;auto]].
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Hi;pose proof(proj1 Blocks node I);pose proof(YaSx _ _ Kind);pose proof(w2n_lt hp).
rewrite W2;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia|].
rewrite W1;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia|reflexivity]. }
intros j J;destruct(Descs j J)as(p & l & Pj & Lj & Good);exists p,l;unfold YpN in *.
rewrite !Older by(rewrite Yq;pose proof(w2n_lt h);lia);auto.
Qed.
End QcCU.

Module QcUG.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import QbWr Qcqr QcCT QcCU QaF QeF Qfh Qak5 Qakw Qab.
Definition Yd2p `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br arr count:=exists next more ks,
YdT t h next more ks /\Ymw t h more ks /\Yng t arr h count /\more br /\ks br=branch_block /\locals t=locals s /\
(forall n,live n ->more n /\ks n=kinds n) /\
forall k l,YeN s h hp live kinds k l ->YeN t h next more ks k l.


Theorem YhiO `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br v vl ptr size arr count:
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YblW(strlit "br")v vl,s)=(None,t) ->Yd2p s t h hp live kinds br arr count.
Proof.
intros Pool In Kind Br V L Data Range Descs Size Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
destruct(Ya3 _ _ _ _ Run)as(u & A & B).
destruct(YfdZ s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post & G & Loc & Away).
assert(W:QaL.Yva(QaZJ.YadC br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off[160;168] ->off+8<=Yde(kinds br) /\(YtN(kinds br)->off<>32 /\off<>40)).
{ intros off[<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(YcvQ s t h hp live kinds br[160;168]_ Pool In Off Run G Post W)as(End & Keep).
destruct(YfeM s u t h hp live kinds br 160(strlit "br")v vl ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range Br V L Descs Size ltac:(specialize(Above br In);lia)A B)as(New & KeepD).
exists hp,live,kinds;split;[exact End|split;[exact New|split;[exact KeepD|]]];split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]].
Qed.


Theorem YlAi `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ya9S lf k l v vl)s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->YeN s h hp live kinds key len ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Ya9S lf k l v vl,s)=(None,t) ->Yd2p s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Data Range Descs Size Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn[YbQB extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w /\Ya en(strlit "nlen")(len-n2w 1)%w /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
pose proof Pool as(_ & _ & _ & H & _ & _ & Room & _ & _ & Above & _ & Blocks & _).
destruct(YSf start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base & H0 & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in H0;rewrite H in H0;injection H0 as <-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YdwT en z h hp live kinds _ _ ptr size ret Me H(conj Lo Cap)Al ltac:(lia)Blocks Data Range Ni Ln Pt Sz Alloc)as(_ & More).
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros name[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Yado en z hp ret(proj1 Me)H Cap Sc Alloc)as Fresh.
pose proof(YbRK en z h hp arr count 64 ret Fresh Descs Size ltac:(lia))as Dz.
destruct(Ybzk start en z h hp live kinds _ _ ptr size ret M B Enter Pool(Ye9y s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Keys:Ya after lf hp /\Ya after(strlit "br")br /\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf)as((Alt & _) & _);destruct Alt as[Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(Ybzd after key Bytes)as(i & I & Byte).
pose proof(Ydai after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->Yg6 kinds hp leaf_block n=kinds n).
{ intros n Hn;unfold Yg6;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ Hn);destruct(kinds hp);cbn in FitOld;lia. }
destruct(Yc1W after u h(Yaa hp(n2w 64))(fun x=>live x \/x=hp)(Yg6 kinds hp leaf_block)br i hp _(Var Local lf)New(or_introl In) (eq_trans(Old br In)Kind)I(or_intror(or_intror eq_refl))Addr Leaf Write)as(Post & Frame).
pose proof New as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks' & _).
pose proof(YbE after u _(Var Local lf)_ hp Addr Leaf Write)as(_ & Stored & Else).
assert(Cells:forall a,memory u a=if decide(a=Qtq.slot_address br i)then Word hp else memory after a)by(intros;destruct(decide _)as[->|Ne];[exact Stored|apply Else;exact Ne]).
pose proof(Old br In)as BrKind;rewrite Kind in BrKind.
destruct(YfeO after u h(Yaa hp(n2w 64))(fun x=>live x \/x=hp)(Yg6 kinds hp leaf_block)br(32+i*8)hp arr count Blocks' (or_introl In)
ltac:(lia)ltac:(rewrite BrKind;change(32+i*8+8<=176);lia)
ltac:(exists br;split;[left;exact In|right;rewrite BrKind;exists i;auto])ltac:(intro Eq;subst br;specialize(FitOld hp In);rewrite Kind in FitOld;change(w2n hp+176<=w2n hp)in FitOld;lia)
Cells More Dz Size ltac:(specialize(Above br In);lia))as(Final & Dend).
exists(Yaa hp(n2w 64)),(fun x=>live x \/x=hp),(Yg6 kinds hp leaf_block).
split;[exact Post|split;[exact Final|split;[exact Dend|]]];split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]].
- destruct(Ybi _ _ _ _ Write)as(Loc & _);unfold YcP;cbn[locals set_locals];rewrite Loc;unfold after;cbn[set_var set_locals locals];apply YbjV.
- split;[intros n Hn;split;[left|apply Old];exact Hn|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.


Theorem YlAy `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Y6J lf k l v vl)s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->
lf<>strlit "br" ->lf<>k ->YeN s h hp live kinds key len ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Y6J lf k l v vl,s)=(None,t) ->Yd2p s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Data Range Descs Size Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold Y6J in At,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrz _ _ _ _ G)in Run;exact(YhiO s t h hp live kinds br v vl ptr size arr count Pool In Kind Br V VL Data Range Descs Size Run).
- rewrite(Yn1 _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Side.
eapply(YlAi start s t h hp live kinds br lf k l v vl key len ptr size arr count);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
End QcUG.

Module QdkJ.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QcUG Qfh Qak5 QbWr Qcqr QeF Qab.
Definition Ybma {F}(s:state 64 F)h hp live kinds k l v vl:=exists key len ptr size,
Ya s k key /\Ya s l len /\Ya s v ptr /\Ya s vl size /\YeN s h hp live kinds key len /\YuY h ptr size.
Lemma YhiM `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Y6J lf k l v vl)s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->Ybma s h hp live kinds k l v vl ->
Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Y6J lf k l v vl,s)=(None,t) ->Yd2p s t h hp live kinds br arr count.
Proof.
intros M B Site P In Kind Br FB FK(key & len & ptr & size & K & L & V & VL & Buf & Range)Data Desc Size Run.
exact(YlAy start s t h hp live kinds br lf k l v vl key len ptr size arr count M B Site P In Kind Br K L V VL FB FK Buf Data Range Desc Size Run).
Qed.


Lemma Yffu {F}(s t:state 64 F)h hp live kinds next more ks k l v vl:
Ybma s h hp live kinds k l v vl ->
(forall name w,List.In name[k;l;v;vl] ->Ya s name w ->Ya t name w) ->
(forall key len,YeN s h hp live kinds key len ->YeN t h next more ks key len) ->
Ybma t h next more ks k l v vl.
Proof.
intros(key & len & ptr & size & K & L & V & VL & Buf & Range)Loc Keep;exists key,len,ptr,size.
split;[apply Loc;[cbn;auto|exact K]|split;[apply Loc;[cbn;auto|exact L]|split;[apply Loc;[cbn;auto|exact V]|split;[apply Loc;[cbn;auto|exact VL]|exact(conj(Keep key len Buf)Range)]]]].
Qed.
Theorem YlAh `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
YdT s h hp live kinds ->
Ybma s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
Ybma s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\exists next more ks,YdT t h next more ks /\Ymw t h more ks /\Yng t arr h count /\more hp /\ks hp=branch_block /\
(forall n,live n ->more n /\ks n=kinds n) /\forall key len,YeN s h hp live kinds key len ->YeN t h next more ks key len.
Proof.
intros M B At Pool First Second Data Descs Size Run.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(YSf start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base & PH & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Yf1v en z h hp live kinds val Me Heap(conj Lo Cap)Al Blocks Data Alloc)as(_ & NewData).
pose proof(Yaqk en z hp val(proj1 Me)Heap Cap Al Alloc)as Fresh.
pose proof(YbRK en z h hp arr count 176 val Fresh Descs Size ltac:(lia))as Dz.
destruct(Ydac start en z h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=Y6J(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=Y6J(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaB one _ entry u ret eq_refl Tail)as(x & A & T1).
destruct(YaB two _ x u ret eq_refl T1)as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yaa hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yg6 kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yg6;destruct(decide _);congruence).
assert(F1:Ybma entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply Yffu;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:Ybma entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply Yffu;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(YhiM start entry x h h0 live0 ks0 hp _ _ _ _ _ arr count M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 NewData Dz Size A)as(h1 & live1 & ks1 & P1 & Data1 & Desc1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:Ybma x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply Yffu;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
destruct(YhiM start x y h h1 live1 ks1 hp _ _ _ _ _ arr count M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Data1 Desc1 Size B2)as(h2 & live2 & ks2 & P2 & Data2 & Desc2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact Data2|split;[exact Desc2|]]];split;[exact R2|split;[exact T2|split]]].
- intros n H;destruct(Old1 n(or_introl H))as(I & K);destruct(Old2 n I)as(J & L);split;[exact J|rewrite L,K].
unfold ks0,Yg6;destruct(decide _)as[->|];[|reflexivity].
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (Fit & _) & _);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len(Keep1 key len(Keep key len Buf))).
Qed.
End QdkJ.

Module QdkK.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QamG QabW QagV QcJ.
Import Qaj8 QaMe.
Import QaIg QcUc QaTy Qfk QbtB QdkJ QbWr Qfh Qak5 QeF.
Theorem YlAt `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib pl child arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1l s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->
Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Y1l,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\(r=child \/r=hp) /\YabP s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Buf Valid X Y Z Data Descs Room E.
let p:=eval hnf in Y1l in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\(r=child \/r=hp) /\YabP s t h hp live kinds r k arr count).
{ intro R;destruct(Yly s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|split;[left;reflexivity|]];exists hp,live,kinds;split;[exact Pool|split;[exact Data|split;[exact Descs|split;[exact Valid|auto 6]]]]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(YccE s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YlAg start s t h hp live kinds _ _ _ nib pl child arr count ret M B Side Pool Buf(or_intror Valid)X Y Z Data Descs Room Tail)as(R & P);exists hp,extension_block;exact(conj R(conj(or_intror eq_refl)P)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.


Theorem YlAs `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size node arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YanK s ->
YdT s h hp live kinds ->YeN s h hp live kinds ek el ->YeN s h hp live kinds rk rl ->
Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YanK,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\w2n hp<=w2n r /\YabP s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 In Kind Node Data Range Desc Room E.
let p:=eval hnf in YanK in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y1l,s)=(Some(panSem.Return ret),t))in E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;
cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];
destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yhm _ _ _ P)as(oldp & ->);destruct(Yhm _ _ _ Sz)as(oldsz & ->).
assert(LoadedValue:forall off val,eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some(ValWord val) ->val=theWord(memory s(node+n2w off)%w)).
{ intros off word Read;destruct(memory s(node+n2w off)%w)as[w]eqn:Cell;pose proof(Yyq s node off w(ValWord word)Node Cell Read)as Eq;injection Eq as <-;reflexivity. }
pose proof(LoadedValue 48 oldp P)as OldP;pose proof(LoadedValue 56 oldsz Sz)as OldL.
assert(OldRange:YuY h oldp oldsz).
{ rewrite OldP,OldL;exact(proj2(proj2(proj1 Data node 48 In ltac:(rewrite Kind;reflexivity)))). }
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(F1:Ybma en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Yapi s h hp live kinds ek el pl Old B1)OldRange)]]]]. }
assert(F2:Ybma en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Yapi s h hp live kinds rk rl pl Incoming B2)Range)]]]]. }
destruct(YlAh start en z h hp live kinds arr count val M B Enter Pool F1 F2 Data Desc Room Run)as(-> & next & more & ks & Post & MoreData & MoreDesc & Live & ChildKind & Grow & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "ek")ek /\Ya after(strlit "pl")pl /\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
destruct(YlAt start after u h next more ks ek pl hp arr count ret M B Site Post(Keep ek pl(YcB0 s h hp live kinds ek el pl Old B1))Live X Y Z MoreData MoreDesc Room End)as(r & k & R & Age & nh & final & tags & Pf & Df & Vf & Member & Kr & Grow2 & Keep2).
assert(Bound:w2n hp<=w2n r)by(destruct Age as[->| ->];[lia|destruct Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks hp Live);lia]).
exists r,k;split;[exact R|split;[exact Bound|]];exists nh,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split]].
- intros n Member0;destruct(Grow n Member0)as(V1 & K1);destruct(Grow2 n V1)as(V2 & K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QdkK.

Module Qb8y.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque guestAst evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Import QwB QiQ QaX Qfk QaB.
Import Qat6 QoF Qat QaC.
Import QaXH Qq9.
Import Q14 QaZJ.
Import QcUe QaMe QL0.
Import QcCU QbtB QeF Qak5 Qfh QcCf.
Lemma Ybl3 `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h live kinds arr count:memory t=memory s ->Ymw s h live kinds ->
Yng s arr h count ->Ymw t h live kinds /\Yng t arr h count.
Proof.
intros W(V & Cache & E)D;split;[split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold Yc2K in *;rewrite W;exact E]]|unfold Yng;rewrite W;exact D].
Qed.


Theorem YlAe `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds n ptr len arr count ret:
code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
YjG(w2n hp)live kinds ->live n ->kinds n=leaf_block ->Ymw s h live kinds ->
YuY h ptr len ->Yng s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n n ->
evaluate(YTr,s)=(Some(panSem.Return ret),t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros C Nd P L Blocks In Kind Data Range Descs Room Low Run;apply YaoU in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply YaoU in Tail;rewrite C in Look.
pose proof(YNZ(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(Ybl3 s entry h live kinds arr count Gz Data Descs)as(De & Ve).
unfold YbjK in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q entry u ret eq_refl Tail)as(m & A & Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q m u ret eq_refl Rest)as(fin & B & End)end.
apply return_state in End;subst u.
exact(YfeM entry m fin h hp live kinds n 48(strlit "node")(strlit "vptr")(strlit "vlen")ptr len arr count Blocks In ltac:(rewrite Kind;reflexivity)De Range(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Ve Room Low A B).
Qed.


Theorem YlAu `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds n ptr len arr count ret:
code s=Yi ->YdT s h hp live kinds ->live n ->kinds n=leaf_block ->
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
Ymw s h live kinds ->YuY h ptr len ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YTr,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\YabP s t h hp live kinds n leaf_block arr count.
Proof.
intros C Pool In K Nd P L Data Range Descs Room E;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yde]in Fit.
destruct(Ye1W s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R & G & Post).
destruct(YdSZ s t n ptr len ret C Nd P L E)as(_ & _ & Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=Yde(kinds n) /\(QWH.YtN(kinds n) ->off<>32 /\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaL.Yva(YadC n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(YgDS s t h hp live kinds n[48;56]YTr _ Pool In Offs E G Post W)as(Pt & Keep).
destruct(YlAe s t h hp live kinds n ptr len arr count ret C Nd P L Blocks In K Data Range Descs Room ltac:(specialize(Above n In);lia)E)as(New & Ds).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact New|split;[exact Ds|]]];split;[exact In|split;[exact K|auto]]].
Qed.
End Qb8y.

Module QdkL.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import QcUd QcUf QaMe.
Import QdkK QbtB Qb8y QeF Qak5 Qfh.
Theorem YlAp `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size node arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y5S s ->
YdT s h hp live kinds ->YeN s h hp live kinds ek el ->YeN s h hp live kinds rk rl ->
Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Y5S,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\w2n hp<=w2n r /\YabP s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Live Knd Node Data Range Descs Room E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YNZ(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Q89.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Al:Ya en(strlit "al")el /\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YbcL en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(YTU s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P & K).
assert(Params:Ya after(strlit "ek")ek /\Ya after(strlit "el")el /\Ya after(strlit "rk")rk /\Ya after(strlit "rl")rl /\Ya after(strlit "pl")pl /\Ya after(strlit "vptr")ptr /\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X & Y & U & V0 & Z & P0 & L0).
assert(Nd:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(Ybl3 s after h live kinds arr count(f_equal fst Obs)Data Descs)as(Da & Va).
destruct(YlAs start after u h hp live kinds ek el rk rl pl ptr size node arr count ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 Live Knd Nd Da Range Va Room End)as(r & kind & R & Age & nh & more & ks & Pf & Df & Vf & In & Kind & Grow & Keep).
exists r,kind;split;[exact R|split;[exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]].
Qed.


Theorem Ylz7 `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->
YdT s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
YeN s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\(r=node \/w2n hp<=w2n r) /\YabP s t h hp live kinds r k arr count.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Data Range Descs Room E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:YtN(kinds node))by(left;exact Kind).
assert(Old:YeN s h hp live kinds ek el)by(split;[eapply Yd0o;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & u & A & _ & At1 & E1 & ->).
pose proof(Yyq s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in *.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v & z & A2 & _ & Site & Run & ->).
pose proof(Yyq a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ls:Ya en(strlit "node")node /\Ya en(strlit "ek")ek /\Ya en(strlit "el")el /\Ya en(strlit "rk")rk /\Ya en(strlit "rl")rl /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq YTr Y5S,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YTr Y5S)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YTr,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;destruct(YlAu en mid h hp live kinds node ptr size arr count ret C Pool In Kind Nd P Ln Data Range Descs Room Probe)as(R & New);exact(conj R(conj(or_introl eq_refl)New)).
- destruct(Ycje en mid C Probe)as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D & _ & BE & _).
destruct(YTU en mid h hp live kinds Mem G D BE)as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek /\Ya mid(strlit "el")el /\Ya mid(strlit "rk")rk /\Ya mid(strlit "rl")rl /\Ya mid(strlit "vptr")ptr /\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1 & Y1 & X2 & Y2 & V1 & V2).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(Ybl3 en mid h live kinds arr count Mem Data Descs)as(Dm & Vm).
destruct(YlAp start mid z h hp live kinds ek el rk rl ptr size node arr count ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 In Kind Nm Dm Range Vm Room Run)as(r & tag & R & Age & nh & more & ks & Pf & Df & Vf & Member & Kr & Grow & Keep).
exists r,tag;split;[exact R|split;[right;exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]].
Qed.
End QdkL.

Module QcCV.
Import QaQX.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs Qa30 Qak5 Qakw Qfh QaAe QwB Qat6 QaL Qtq Qm2 QL0 Qad.
Import QAb Qdr Qcgv QbmO.
Import Parameters SourceSemantics.
Import alignment.
Import QcUF QbyE QEe QAJ QaVQ QeF Qfr.
Theorem YeBR {F}(s t:state 64 F)h(hp:word64)live kinds node:
code s=Yi ->YjG(w2n hp)live kinds ->live node ->Ya s(strlit "node")node ->
Ymw s h live kinds ->evaluate(YV4,s)=(None,t) ->Ymw t h live kinds.
Proof.
intros C Blocks In N(Val & Cache & Edges)Run;split;[exact(Yjiv s t hp h node live kinds C Blocks In N Val Run)|].
split.
- intros n I;destruct(Cache n I)as(A & D & Len);split;[exact A|split;[exact D|]].
rewrite(proj2(YaHV s t node C N Run));destruct(decide _);[vm_compute;discriminate|exact Len].
- assert(W:forall n off,live n ->32<=off ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Lo Hi;pose proof(proj1 Blocks node In);pose proof(proj1 Blocks n I);pose proof(Yoo(kinds node));pose proof(w2n_lt hp).
apply(YgcO s t node n(Yde(kinds n))off C N Run);try lia.
destruct(decide(node=n))as[Eq|Ne];[left;exact Eq|right;unfold Yajr;destruct(proj2 Blocks node n In I Ne);lia]. }
intros n I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+ rewrite W;[exact Edges|exact I|lia|rewrite K;cbn;lia].
+ intros i B;unfold YmR,Qtq.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem YfeL `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h arr count node:
code s=Yi ->Ya s(strlit "node")node ->Yng s arr h count ->
w2n arr+16*count<=w2n h ->w2n h<=w2n node ->w2n node+32<dimword 64 ->
evaluate(YV4,s)=(None,t) ->Yng t arr h count.
Proof.
intros C N V Room Above Cap Run;destruct(Yagg s t node C N Run)as(_ & Away).
assert(W:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
intros j J;destruct(V j J)as(ptr & len & P & L & Good);exists ptr,len;unfold YpN in *.
rewrite !W by(rewrite Yq;lia);auto.
Qed.
End QcCV.

Module QcUH.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import Qbjn Qa5e QOW Qfe QadM QJ2 Qol QaZJ.
Import QcUg QaMe QaPL.
Import QdkL QcCV QbtB QeF Qak5 Qfh Qakw.
Lemma Ylz2 `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size arr count:
let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
YdT s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeN s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r /\(r=node \/w2n hp<=w2n r) /\YabP s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YE6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Params:Ya en(strlit "node")node /\Ya en(strlit "rk")rk /\Ya en(strlit "rl")rl /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd & K & Ln & P & Sz).
destruct(Ylz7 start en z h hp live kinds node rk rl ptr size arr count v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Data Range Descs Room Run)as(r & tag & -> & Age & Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Age Post)].
Qed.


Theorem YhiK `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysp s ->
YdT s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeN s h hp live kinds(key+level)%w(len-level)%w ->YnW s key len level ptr size ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysp,s)=(None,t) ->exists r tag,Ya t(strlit "r")r /\(r=node \/w2n hp<=w2n r) /\YabP s t h hp live kinds r tag arr count /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky & Ln & Le & V & VL)Data Range Descs Room E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Ysp in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Yn1 _ _ _ _ G)in E;destruct(YxH _ _ _ _ _ _ _ _ AtK E)as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yyq s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Run)as(x & Reject & Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YaJ2 en x(n2w 1)C K Reject)as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybgh en u h hp live kinds node C Pool In Ne W)as(Post & Loc & KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrz _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:YnW u key len level ptr size).
{ unfold YnW,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk & Ul & Ue & Uv & Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
pose proof(YeBR en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(Yoo(kinds node))as Minimum;pose proof(w2n_lt hp)as Limit.
pose proof(YfeL en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
destruct(Ylz2 start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size arr count M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Du Range Vu Room Choice)as(r & tag & R & Age & nh & more & ks & Pf & Df & Vf & Member & KindR & Grow & Bf).
exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[exact Age|split]].
{ exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]. }
intros k w Kr Kk H;apply YcI;[congruence|].
destruct(YqM _ _ _ _ _ Choice)as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QcUH.

Module QcUI.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import Qbjn Qa5e QOW Qfe QJ2 Qol QaZJ.
Import QaPL QbbP.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QabW.
Import Qcf5.
Import QcUH QbtB Qcqs QbWq QeF Qak5 Qfh.
Theorem YlAr `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeq s ->
Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YdT s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
YeN s h hp live kinds(key+level)%w(len-level)%w ->YnW s key len level ptr size ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yeq,s)=(None,t) ->YdcZ t h arr count.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K & L & Lv & V & VL)Data Range Descs Room E.
unfold Yeq,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(v & u & _ & Next & Body & ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcU _ _ _ _ Reset)as(vr & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Params:Ya en(strlit "node")node /\Ya en(strlit "slot")(n2w 0) /\YnW en key len level ptr size).
{ unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd & Slot & Keys).
destruct(YhiK start en last h hp live kinds node key len level ptr size arr count M B ChoSite Pool In Kind Nz Nd Buf Keys Data Range Descs Room Choice)as(r & tag & R & _ & (next & more & ks & Pnew & Dnew & Vnew & Member & _) & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
assert(Ready:YaRk last h r /\Yng last arr h count)by(split;[apply YgVP;exists next,more,ks;exact(conj Pnew(conj Dnew(or_intror Member)))|exact Vnew]).
destruct(YhiN last _ h arr count r ltac:(rewrite Code;exact(YN _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Ready(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root & Res & Post & Off).
exists root;split;[repeat apply YcI;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply YcI;try discriminate;exact Off]].
Qed.


Lemma YlAb `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While Yff Yeq)s ->
Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->
YdT s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeN s h hp live kinds(key+level)%w(len-level)%w ->YnW s key len level ptr size ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yff Yeq,s)=(None,t) ->YdcZ t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YlAr start(dec_clock s)u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row)as(r & R & Ready & Off).
assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.


Theorem YlAq `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Ya s(strlit "node")node ->YdT s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeN s h hp live kinds(key+level)%w(len-level)%w ->YnW s key len level ptr size ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\YaRk t h r /\Yng t arr h count.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Data Range Descs Room Run;rewrite insertion_prologue_checked in Run,At;unfold YaBW,YaBT in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
unfold Yanw in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yff Yeq,entry))as[[o|]u]eqn:Loop.
- injection Run as -> _;exact(False_rect _(YfQ(While Yff Yeq)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YnW entry key len level ptr size)by(unfold entry,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(YlAb start entry u h hp live kinds node key len level ptr size arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Data Range Descs Room Loop)as(r & R & Ready & Off).
destruct(Yly u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QcUI.

Module QcCW.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaUs QOc QwB Qfh Qakw QO8 Qnk QaL Qm2 QWH QUO.
Import QbqS Q14.
Import Qaae Q8n QaaK QL0 Qak5 Qa30.
Theorem YfxQ {F}(s:state 64 F)h root:
Y03 s h ->YHr s h ->memory s h=Word root ->
exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
YdT s h hp live kinds /\(Ymw s h live kinds /\Ygq live root) /\YeN s h hp live kinds key len.
Proof.
intros Enc(hp1 & r1 & nodes & tags & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TypedGraph & _) & (Value & Cache & Edges) & Cell1 & Vr)Cell.
destruct(Ya3W s h Enc)as(key & len & Pair & hp & out & dst & r & sec & live & kinds & (Hp & Out & Dst & Room & Low & Dlow & High & (Cr & Sec) & Blocks & Graph & Valid & Paths & Height) & (Slice & Away) & Upper).
rewrite Cell in Cr,Cell1;injection Cr as <-;injection Cell1 as <-;clear Cell.
set(both:=fun n=>live n /\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A & B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yli kinds both)(memory s)).
{ intros n I;destruct I as(A & B);destruct(Graph n A)as(Tag & L);destruct(TypedGraph n B)as(_ & R).
split;[exact Tag|];rewrite <-(K n(conj A B))in R;unfold YGP in *;destruct(kinds n);try exact Logic.I.
- apply Yby4;assumption.
- intros i LT;apply Yby4;auto. }
exists key,len,hp,both,kinds;split;[exact Pair|split;[|split]].
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+ intros n I;apply High,I.
+ split;[exact Sec|split].
* split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
* split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(pk & pl & Ptr & Len & V & Apart).
exists pk,pl;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c & C & Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split.
+ split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
* intros n I;exact(Cache n(proj2 I)).
* intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
+ exact(Yby4 live nodes root Valid Vr).
- split;[split;[exact Slice|]|exact Upper].
intros a Cell(n & I & Bound);apply(Away a Cell);exists n;exact(conj(proj1 I)Bound).
Qed.
End QcCW.

Module Qcqt.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QeS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QanQ QawH QauC.
Import Qa3V.

Import QLd.
Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Import QUO Qbec Q28 Qat6 QwB.
Import QOc Q8n QWH QO8.

Import Qb8n QbCc QbFN Qb1V Qb1U QcF QaS.
Import QbfE QboM Qai.
Import Qb8x QaUs Qa30 QbqS QcCS QbWp Qfh QeF QL0 Qak5 QyT.
Local Opaque guestAst Yi evaluate.
Lemma structural_typed_handle {F}(s:state 64 F)h:YHr s h ->Y7X s h.
Proof.
intros(hp & root & live & kinds & (out & dst & sec & Hp & O & D & Room & Low & Key & Above & Sec & Blocks & Graph & Paths & High) & _ & Cell & In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
End Qcqt.

Module QcUJ.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9.
Import Qbjn Qa5e QOW Qfe QadM QJ2 Qol QaZJ.
Import Qb8o QbvW QcF QaPL.
Import Qcgk Qtq QaAa QAJ.
Import Qbk1 Qcv QbN Qb8y QcCU QcCV Qak5 Qakw Qfh QeF QcUb.
Lemma YlAj `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds node key len level ptr size arr count:
code s=Yi ->YdT s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->
YnW s key len level ptr size ->Ymw s h live kinds ->YuY h ptr size ->
Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YaHS,s)=(None,t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros C Pool In Kind N(K & Len & Lv & P & V)Data Range Desc Room E.
let p:=eval hnf in YaHS in change(evaluate(p,s)=(None,t))in E.
pose proof(YbcM s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yrz _ _ _ _ G)in E;destruct(Ya3 _ _ _ _ E)as(u & A & Tail);destruct(Ya3 _ _ _ _ Tail)as(z & B & Save).
destruct Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
destruct(YcU _ _ _ _ Save)as(x & _ & ->).
exact(YfeM s u z h hp live kinds node 160(strlit "node")(strlit "vptr")(strlit "vlen")ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range N P V Desc Room ltac:(specialize(Above node In);lia)A B).
- rewrite(Yn1 _ _ _ _ G)in E;change(evaluate(YcgX,s)=(None,t))in E.
pose proof(Yf6 no_reads(@YgZ F)YcgX eq_refl s t None C E)as Obs.
exact(Ybl3 s t h live kinds arr count(f_equal fst Obs)Data Desc).
Qed.


Theorem Yf0Z(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:
mapped start ->reached QG.entry_call start Ysp s ->
YdT s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeN s h hp live kinds key len ->YnW s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysp,s)=(None,t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros M At Pool In Kind Nz N Buf(Ky & Ln & Le & V & VL)Bound Go Low Table Data Range Descs Room E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Ysp in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Yn1 _ _ _ _ G)in E;destruct(YxH _ _ _ _ _ _ _ _ AtK E)as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yyq s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Run)as(x & Reject & Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YaJ2 en x(n2w 3)C K Reject)as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y36;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((Ycnu track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(Ybgh en u h hp live kinds node C Pool In Ne W)as(Post & Loc & KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Yn1 _ _ _ _ T1),(Yn1 _ _ _ _ T2)in Choice.
assert(Args:YnW u key len level ptr size)by(unfold YnW,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
pose proof(YeBR en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(Yoo(kinds node))as Min;pose proof(w2n_lt hp)as Lim.
pose proof(YfeL en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
exact(YlAj u z h hp live kinds node key len level ptr size arr count Cu Post In Kind Nu Args Du Range Vu Room Choice).
Qed.
End QcUJ.

Module QdkM.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QcUJ Qb8y Qfh QeF Qak5.
Theorem YiRo(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:
mapped start ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yeq,s)=(None,t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YnW en key len level ptr size)by(unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YdwE track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz & Tz & Bz & R & Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybl(strlit "slot")Ysp eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(YdTz z fin node C Zero R Tail)as(Res & Mem & Gl & Select).
destruct((Yf0Z track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Descs Room Choice)as(Dz & Vz).
exact(Ybl3 z fin h live kinds arr count Mem Dz Vz).
Qed.
End QdkM.

Module Qcqu.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import Qaxm QOW QaMK Qkk.

Import Qay0 Qmg QaO0 Qwe Qh2 QcE Qav Qkr Qak4.
Import Qa73 Qa9k QboN QbyJ QbvX Qkn.
Import QbfF Qbtw QafX QamR QaQk Qag Qcv.
Import QcCT Qak5 QeF QbFP Qakw.
Definition Yb5X(k:trie_block_kind)(parent slot:word64):=
(k=extension_block /\slot=(parent+n2w 48)%w) \/(k=branch_block /\exists i,i<16 /\slot=Qtq.slot_address parent i).
Theorem YdwH(track:bool) `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr parent slot r arr count:
code s=Yi ->YdT s h hp live kinds ->(YmN track)s hdr ->w2n hdr<=w2n h ->
live parent ->Yb5X(kinds parent)parent slot ->Ygq live r ->r<>parent ->
Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->Ymw s h live kinds ->
Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXN,s)=(None,t) ->
YdT t h hp live kinds /\Ymw t h live kinds /\Yng t arr h count /\(YmN track)t hdr /\
(forall k l,YeN s h hp live kinds k l ->YeN t h hp live kinds k l) /\
(forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\memory t slot=Word r /\
forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next /\Ya t(strlit "node")child.
Proof.
intros C P T Low In Link Child Ne Sl R Data Descs Size E.
assert(Slot:Y7V live kinds slot)by(exists parent;exact(conj In Link)).
destruct((YdwF track)s t h hp live kinds hdr slot r C P T Low Slot Child Sl R E)as(Pt & Tt & Buf & Res & Cell & Away & Next).
assert(W:forall a,memory t a=if decide(a=slot)then Word r else memory s a)by(intros;destruct(decide _)as[->|D];[exact Cell|exact(Away _ D)]).
destruct P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
assert(Off:exists off,slot=(parent+n2w off)%w /\32<=off /\off+8<=Yde(kinds parent)).
{ destruct Link as[(K & ->)|(K & i & L & ->)];[exists 48;split;[reflexivity|rewrite K;change(32<=48 /\48+8<=56);lia]|exists(32+i*8);split;[reflexivity|rewrite K;change(32<=32+i*8 /\32+i*8+8<=176);lia]]. }
destruct Off as(off & Eq & Lo & Hi);assert(S:YaeC kinds live slot).
{ exists parent;split;[exact In|right];destruct Link as[(K & L)|(K & i & Lim & L)];rewrite K;[exact L|exists i;auto]. }
rewrite Eq in S,W.
destruct(YfeO s t h hp live kinds parent off r arr count Blocks In Lo Hi S Ne W Data Descs Size ltac:(specialize(Above parent In);lia))as(Dt & Vt).
exact(conj Pt(conj Dt(conj Vt(conj Tt(conj Buf(conj Res(conj Cell Next))))))).
Qed.
End Qcqu.

Module QdkN.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qm2 Qcqu QcUJ Qak5 Qfh QeF Qcgm.
Lemma Yjv7 {F}(s:state 64 F)h live kinds parent slot child:Ymw s h live kinds ->live parent ->
Yb5X(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_ & _ & E)In[(K & ->)|(K & i & B & ->)]Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold YmR in E;rewrite Cell in E;exact E.
Qed.
Theorem YiRh(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:
mapped start ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->Y7V live kinds oldslot ->memory s oldslot=Word node ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yeq,s)=(None,t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YnW en key len level ptr size)by(unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YdwE track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz & Tz & Bz & R & Action).
destruct((Yf0Z track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as(Dz & Vz).
assert(Sz:Ya z(strlit "slot")oldslot /\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybl(strlit "slot")Ysp eq_refl _ _ _ Choice I)|rewrite(Ybl(strlit "result")Ysp eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct Parent as(parent & Ip & Link).
pose proof(Yjv7 s h live kinds parent oldslot node Data Ip Link Old)as Ne.
destruct((YdwH track)z fin h hp live kinds hdr parent oldslot node arr count C Pz Tz Low Ip Link(or_intror In)Ne(proj1 Sz)R Dz Vz Room Tail)as(_ & Df & Vf & _).
exact(conj Df Vf).
Qed.
End QdkN.

Module QdkO.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.
Import Qaae Q14 Qcf3 QzW.
Import asm.
Import QbfD QwB QbWi QaMe Qaj8 QahE QL0 QcF.
Import QbWr Qak5 Qfh QeF QbtB Qab.
Theorem YiQ8(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr key len level dst p l arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YaIJ)s ->
YdT s h hp live kinds ->YeN s h hp live kinds key len ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->Ya s(strlit "vptr")p ->Ya s(strlit "vlen")l ->YuY h p l ->Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YaIJ,s)=(None,t) ->
Ya t dst hp /\YabP s t h hp live kinds hp leaf_block arr count /\(YmN track)t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
unfold YaIJ in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite Pt0,Vl0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord p;ValWord l]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w /\Ya entry(strlit "nlen")(len-level)%w)
by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(P2:Ya entry(strlit "vptr")p /\Ya entry(strlit "vlen")l)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct P2 as(Pt & Vl).
pose proof(Yapi s h hp live kinds key len level Buffer Bound)as Suffix.
destruct((Yeu4 track)start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R & _ & Tab & _).
destruct(Ybzk start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_ & Pz & Bz).
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Fit & _ & _ & _ & _ & Blocks & _).
destruct(YSf start entry(Yh guestFn_node_new_leaf)M B eq_refl At)as(base & PH & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdwT entry z h hp live kinds _ _ p l v Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_ & New).
assert(SC:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])entry)by(intros name Hit;destruct(Sc name Hit)as(w & Val);eexists;exact Val).
pose proof(Yado entry z hp v(proj1 Me)Heap Cap SC Leaf)as Fresh.
pose proof(YbRK entry z h hp arr count 64 v Fresh Descs Room ltac:(lia))as Dz.
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[|exact Tab]].
exists(Yaa hp(n2w 64)),(fun x=>live x \/x=hp),(Yg6 kinds hp leaf_block).
split;[exact Pz|split;[exact New|split;[exact Dz|split;[right;reflexivity|split]]]].
- unfold Yg6;destruct(decide _);congruence.
- split;[|exact Bz];intros n In;split;[left;exact In|unfold Yg6;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);destruct(kinds hp);cbn[Yde]in *;lia|reflexivity]].
Qed.
End QdkO.

Module QcUK.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qb8t QaMe QbfD Q14.
Import QbqS Qcqu QdkO QbtB QeF Qak5 Qfh Qakw Qcqs QbWq.
Theorem YiRj(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live root ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y7V live kinds slot ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yeq,s)=(None,t) ->
Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root /\Yaue t h root /\Yng t arr h count /\(YmN track)t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YnW en key len level ptr size)by(unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrz _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K & Len & Lv & V & VL).
destruct((YiQ8 track)start en z h hp live kinds hdr key len level(strlit "r")ptr size arr count M Base Leaf Pool Buf Low Table K Len Lv Bound V VL Range Data Descs Room Choice)as(R & (nh & more & ks & Pz & Dz & Vz & Fresh & _ & Grow & _) & Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YaIJ)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybl k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot /\Ya z(strlit "result")root /\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct Parent as(parent & ParentIn & Cases).
assert(Link:Yb5X(ks parent)parent slot)by(unfold Yb5X;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:hp<>parent)by(intro Eq;subst parent;pose proof(proj1 Blocks hp ParentIn);pose proof(Yoo(kinds hp));lia).
destruct((YdwH track)z fin h nh more ks hdr parent slot hp arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf & Df & Vf & Tf & _ & Result & _).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybl(strlit "go")YXN eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcI;[discriminate|]);exact Done|split;[repeat(apply YcI;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End QcUK.

Module QcUL.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qb8t QaMe QbfD Q14.
Import Qcgo Qcqj Qcgd Qaj8.
Import Qcqu QcUH QbtB QeF Qak5 Qfh Qakw QbqS.
Theorem YiRi(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y7V live kinds slot ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yeq,s)=(None,t) ->
Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root /\Yaue t h root /\Yng t arr h count /\(YmN track)t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YnW en key len level ptr size)by(unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Yapi s h hp live kinds key len level Buf Bound)as Suffix.
destruct(YhiK start en z h hp live kinds node key len level ptr size arr count M Base Site Pool Member Kind Nz Nd Suffix Args Data Range Desc Room Choice)as(r & tag & R & Age & (nh & more & ks & Pz & Dz & Vz & Fresh & _ & Grow & _) & Loc).
pose proof((Yf0V track)start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot /\Ya z(strlit "result")root /\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct Parent as(parent & ParentIn & Cases).
assert(Link:Yb5X(ks parent)parent slot)by(unfold Yb5X;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:r<>parent).
{ intro Eq;subst parent;destruct Age as[->|Age].
- destruct Cases as[(Bad & _)|(Bad & _)];congruence.
- pose proof(proj1 Blocks r ParentIn);pose proof(Yoo(kinds r));lia. }
destruct((YdwH track)z fin h nh more ks hdr parent slot r arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf & Df & Vf & Tf & _ & Result & _).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybl(strlit "go")YXN eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcI;[discriminate|]);exact Done|split;[repeat(apply YcI;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End QcUL.

Module QcCX.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qb8t QaMe QbfD Q14.
Import Qcgo Qcqj Qcgd Qaj8.
Import QcUh Qcgm QcCN QcCi QbNb.
Import QdkM QdkN QcUK QcUL Qcqm Qcgl Qcqk QbqS QeF Qak5 Qfh.
Definition YiRe(track:bool) `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h hdr arr count:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r /\Yaue s h r /\Yng s arr h count /\(YmN track)s hdr.





Definition YdwI(track:bool) `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:=
(YiRe track)s h hdr arr count \/((Yf0N track)s h hp live kinds hdr key len /\Ymw s h live kinds /\Yng s arr h count).





Definition YcRk(track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,
reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->
insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yeq,s)=(None,t) ->(YdwI track)t h hp live kinds hdr key len arr count.





Theorem YiQ9(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->
(slot=n2w 0 \/(live root /\Y7V live kinds slot /\memory s slot=Word node)) ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yeq,s)=(None,t) ->(YdwI track)t h hp live kinds hdr key len arr count.
Proof.
intros M At Pool In Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E.
assert(Result:exists pub,live pub /\YdT t h hp live kinds /\(YmN track)t hdr /\YeN t h hp live kinds key len /\Ya t(strlit "result")pub /\
(Ya t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot /\Ya t(strlit "node")child /\Ygq live child) /\Ymw t h live kinds /\Yng t arr h count).
{ destruct Parent as[->|(Live & Par & Cell)].
- destruct((Yf0X track)start s t h hp live kinds hdr node key len level ptr size M At Pool In Kind Nz N Sl Buf Keys Bound Low T E)as(Pf & Tf & Bf & Rf & Act).
pose proof((YiRo track)start s t h hp live kinds hdr node key len level ptr size arr count M At Pool In Kind Nz N Sl Buf Keys Bound Low T Data Range V Room E)as(Df & Vf).
exists node;auto 9.
- destruct((Yf0O track)start s t h hp live kinds hdr root slot node key len level ptr size M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T E)as(Pf & Tf & Bf & Rf & Act).
pose proof((YiRh track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T Data Range V Room E)as(Df & Vf).
exists root;auto 9. }
destruct Result as(pub & Live & Pf & Tf & Bf & Rf & [Off|(i & I & On & Slot & Nd & Ch)] & Dt & Vt).
- left;exists pub;split;[exact Off|split;[exact Rf|split;[exists hp,live,kinds;exact(conj Pf(conj Dt(or_intror Live)))|auto]]].
- right;split;[|auto];set(next:=slot_address node i)in *;set(child:=theWord(memory t next))in *;exists pub,next,child.
split;[exact Live|split;[exact Rf|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Ch|split;[exact Nd|split;[unfold child;destruct(memory t next);reflexivity|exact(conj On(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End QcCX.

Module QcCY.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import QaIg QbWi QaTy.
Import QahE QbWj QaMe.
Import QbWr Qakw Qak5 Qab.
Import Qbee QbtB QbWk QcCT QeF Qfh.
Theorem Ylz1 `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib len ->YuY h vp vl ->Ymw s h live kinds ->
Yng s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\YabP s t h hp live kinds hp leaf_block arr count.
Proof.
intros M B Site Pool Buf Range Data Descs RoomD N Len Ptr Size Run.
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(YSf start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base & PH & Lo & Cap & Al).
rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YdwT s t h hp live kinds nib len vp vl ret Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range N Len Ptr Size Run)as(_ & More).
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Yado s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(YbRK s t h hp arr count 64 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(Ybzk start s t h hp live kinds nib len vp vl ret M B Site Pool Buf N Len Ptr Size Run)as(R & P & Buf1).
split;[exact R|exists(Yaa hp(n2w 64)),(fun x=>live x \/x=hp),(Yg6 kinds hp leaf_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yg6;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yg6;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(Yoo(kinds hp));lia|reflexivity]].
Qed.


Theorem YhiB `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len child arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
YdT s h hp live kinds ->YeN s h hp live kinds nib len ->Ygq live child ->Ymw s h live kinds ->
Yng s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->
Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\YabP s t h hp live kinds hp extension_block arr count.
Proof.
intros M B Site Pool Buf Valid Data Descs RoomD N Len Ch Run.
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(YSf start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base & PH & Lo & Cap & Al).
rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(Yoo(kinds hp));lia]. }
destruct(Yf1w s t h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_ & More).
assert(Sc:YBo(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaNP s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(YbRK s t h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(Ydad start s t h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
split;[exact R|exists(Yaa hp(n2w 56)),(fun x=>live x \/x=hp),(Yg6 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yg6;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yg6;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(Yoo(kinds hp));lia|reflexivity]].
Qed.


Theorem Yeu7(track:bool) `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr br child i idx name arr count:
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ygq live child ->(YmN track)s hdr ->w2n hdr<=w2n h ->
i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->child<>br ->Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ya0m idx name,s)=(None,t) ->
Ymw t h live kinds /\Yng t arr h count.
Proof.
intros P In Kind V T Low Small I Br Ch Ne Data Desc Room E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbE s t addr(Var Local name)(slot_address br i)child A Ch E)as(_ & Cell & Away).
destruct P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
assert(W:forall a,memory t a=if decide(a=slot_address br i)then Word child else memory s a)by(intros;destruct(decide _)as[->|N];[exact Cell|exact(Away _ N)]).
exact(YfeO s t h hp live kinds br(32+i*8)child arr count Blocks In ltac:(lia)ltac:(rewrite Kind;change(32+i*8+8<=176);lia)
ltac:(exists br;split;[exact In|right;rewrite Kind;exists i;auto])Ne W Data Desc Room ltac:(specialize(Above br In);lia)).
Qed.
End QcCY.

Module QdkP.
Import QaSn.
Import QaQX.
Import Qfk Qfx QbWk Q1f.
Import QaB.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import Qbee.
Import QAg QbWk QbWj Qb8l Qaj8 QaMe QwB QL0 QcF.
Import QbWi QahE.
Import QcCY QcUG QbtB Qfh Qak5 Qakw QeF QcCM Qcqa.
Theorem YiRn(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcB4 s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ygq live child ->YeN s h hp live kinds seg sl ->
w2n pl<w2n sl ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->
Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->
Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YcB4,s)=(None,t) ->YabP s t h hp live kinds br branch_block arr count /\(YmN track)t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Data Desc Room Run.
let q:=eval hnf in YcB4 in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ya0m(Ya0C(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeN s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Yapi _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w /\Ya en(strlit "nlen")(sl-off)%w /\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & C).
pose proof((YdwD track)start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(YhiB start en u h hp live kinds(seg+off)%w(sl-off)%w child arr count val M B Enter Pool Suf Valid Data Desc Room N L C Alloc)as(-> & nh & more & ks & P2 & Du & Vu & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "br")br /\Ya after(strlit "ex")hp /\Ya after(strlit "seg")seg /\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Ex & Seg2 & Pl2);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(YcCZ after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i & Small & Idx).
destruct((YdwG track)after fin h nh more ks hdr br hp i(Ya0C(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf & Tf & Last & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(Yoo(kinds hp));lia).
destruct((Yeu7 track)after fin h nh more ks hdr br hp i(Ya0C(strlit "seg"))(strlit "ex")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Ne Du Vu Room Store)as(Df & Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.





Theorem YiRm(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcB3 s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->YeN s h hp live kinds rk rl ->
w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->
Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YcB3,s)=(None,t) ->YabP s t h hp live kinds br branch_block arr count /\(YmN track)t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Data Range Desc Room Run.
let q:=eval hnf in YcB3 in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ya0m(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeN s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Yapi _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w /\Ya en(strlit "nlen")(rl-off)%w /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & P & Len).
destruct((Yeu4 track)start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_ & _ & Tu & _).
destruct(Ylz1 start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size arr count val M B Enter Pool Suf Range Data Desc Room N L P Len Alloc)as(-> & nh & more & ks & P2 & Du & Vu & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "br")br /\Ya after(strlit "lf")hp /\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Lf & Id);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct((YdwG track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf & Tf & Last & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(Yoo(kinds hp));lia).
destruct((Yeu7 track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Ne Du Vu Room Store)as(Df & Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.





Theorem YiRl(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydag s ->YdT s h hp live kinds ->live br ->kinds br=branch_block ->
YeN s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ya s(strlit "br")br ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Ydag,s)=(Some(panSem.Return ret),t) ->ret=ValWord br /\YabP s t h hp live kinds br branch_block arr count /\(YmN track)t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V Data Range Descs Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Body)as(u & Choice & Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE & Pe & Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybl(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Yly u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk /\Ya en(strlit "pl")pl /\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K & PlE & Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrz _ _ _ _ G)in Choice.
destruct(YhiO en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size arr count Pool In Kind BrE Pe Ve Data Range Descs Room Choice)as(nh & more & ks & Pf & Du & Vu & Member & Kbr & _ & Grow & Keep).
split;[exists nh,more,ks;auto 9|exact((Yeu5 track)en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Yn1 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite <-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YxH _ _ _ _ _ _ _ _ AtDec Choice)as(iw & last & ReadI & AtSeq & Run & ->).
destruct(YcCZ en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i & Small & I);change(eval en(Ya0C(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as <-.
destruct(Ya3 _ _ _ _ Run)as(z & Check & Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in * end.
pose proof(YMq _ _ inner z(YN _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br /\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk /\Ya inner(strlit "kal")(rl-pl)%w /\Ya inner(strlit "pl")pl /\Ya inner(strlit "vptr")ptr /\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI & Id & Ki & Ka & PlI & Pi & Vi);exact((YiRm track)start inner last h hp live kinds hdr br rk rl pl i ptr size arr count M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Data Range Descs Room Alloc).
Qed.
End QdkP.

Module QdkQ.
Import QaSn.
Import QaQX.
Import QbNa.
Import QahE.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import QAg Qbee Q1f QaB QtR Qfk.
Import QbyG.
Import Qb8u QcUp QcCM QbWk QaMe QwB QL0 QcF.
Import QcCY QdkP QbtB Qak5 Qfh Qakw QbWr Qcqr QeF Qab.
Definition YiRq(track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached QG.entry_call start YcB7 s ->YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ygq live child ->
YeN s h hp live kinds seg sl ->YeN s h hp live kinds rk rl ->(YmN track)s hdr ->
Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->child<>br ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcB7,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br /\YabP s t h hp live kinds br branch_block arr count /\(YmN track)t hdr.





Theorem YiRr(track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(YiRq track)start h hdr arr count.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem Ne Data Range Desc Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Body)as(u & Direct & Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Rest)as(z & Wrap & Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br /\Ya en(strlit "child")child /\Ya en(strlit "seg")seg /\Ya en(strlit "pl")pl /\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be & Ce & Seg & PlE & Sal).
assert(First:YdT u h hp live kinds /\Ymw u h live kinds /\Yng u arr h count /\(YmN track)u hdr /\forall k l,YeN s h hp live kinds k l ->YeN u h hp live kinds k l).
{ destruct(YdVX start en u _ _ _ DirAt Direct)as[(_ & Put)|(_ & Skip)].
- destruct(YcCZ en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i & Small & Id).
destruct((YdwG track)en u h hp live kinds hdr br child i(Ya0C(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu & Tu & Keep & _).
destruct((Yeu7 track)en u h hp live kinds hdr br child i(Ya0C(strlit "seg"))(strlit "child")arr count Pool Live Kind Valid Tab Low Small Id Be Ce Ne Data Desc Room Put)as(Du & Vu);auto 6.
- rewrite evaluate_eqn in Skip;injection Skip as <-;auto 6. }
destruct First as(Pu & Du & Vu & Tu & KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in * end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in * end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybl k direct Fd _ _ _ Direct I);exact H).
assert(Second:YabP u z h hp live kinds br branch_block arr count /\(YmN track)z hdr).
{ destruct(YdVX start u z _ _ _ WrapAt Wrap)as[(Act & Alloc)|(_ & Skip)].
- exact((YiRn track)start u z h hp live kinds hdr br child seg sl pl arr count M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Du Vu Room Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as <-;split;[exists hp,live,kinds;auto 9|exact Tu]. }
destruct Second as((nh & more & ks & Pz & Dz & Vz & Bz & Kz & Grow & KeepZ) & Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Different H;unfold Ya;rewrite(Ybl k wrap Fw _ _ _ Wrap I),(Ybl k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct((YiRl track)start z fin h nh more ks hdr br rk rl pl ptr size arr count ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Dz Range Vz Room Last)as(R & (nh2 & final & tags & Pf & Df & Vf & Bf & Kf & Grow2 & KeepF) & Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Bf|split;[exact Kf|split]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1 & X);destruct(Grow2 n H1)as(H2 & Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.




Theorem YiRd(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Ycbo s ->YdT s h hp live kinds ->live node ->kinds node=extension_block ->
YeN s h hp live kinds rk rl ->(YmN track)s hdr ->w2n hdr<=w2n h ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Ycbo,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\YabP s t h hp live kinds hp branch_block arr count /\(YmN track)t hdr.
Proof.
intros M B At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem Data Range Desc RoomD E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x & last & Read & _ & At1 & Run1 & ->).
pose proof(Yyq s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y & end2 & Read2 & _ & At2 & Run2 & ->).
pose proof(Yyq a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in *.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z & end3 & Read3 & _ & At3 & Run3 & ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yyq b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in *.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & Shape & Site & Tail & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YN _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof Pool as(_ & _ & _ & H0 & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(YSf start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base & Ptr & Lo & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(Yf1v en u h hp live kinds val(path_mapped _ _ _ _ M Enter)H0(conj Lo Cap)Al Blocks Data Alloc)as(_ & Du).
pose proof(Yaqk en u hp val Code H0 Cap Al Alloc)as Fresh0.
pose proof(YbRK en u h hp arr count 176 val Fresh0 Desc RoomD ltac:(lia))as Vu.
destruct(Yaqk en u hp val Code H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tu:(YmN track)u hdr)by(apply((YabQ track)en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(Ydac start en u h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "br")hp /\Ya after(strlit "child")child /\Ya after(strlit "seg")seg /\Ya after(strlit "sl")sl /\Ya after(strlit "rk")rk /\Ya after(strlit "rl")rl /\Ya after(strlit "pl")pl /\Ya after(strlit "vptr")ptr /\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br & Ch & Se & Sl & K & L & Pf & Pt & Sz).
pose proof(Ybir s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(Ygq live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(Ygq live child)in Edge.
set(nh:=Yaa hp(n2w 176));set(more:=fun x=>live x \/x=hp);set(ks:=Yg6 kinds hp branch_block).
assert(Pu:YdT after h nh more ks)by exact New.
assert(BrLive:more hp)by(right;reflexivity).
assert(BrKind:ks hp=branch_block)by(unfold ks,Yg6;destruct(decide _);congruence).
assert(Grow:forall x,live x ->more x /\ks x=kinds x).
{ intros x X;split;[left;exact X|unfold ks,Yg6;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp X);pose proof(Yoo(kinds hp));lia|reflexivity]]. }
pose proof Keep as Preserve.
assert(Ne:child<>hp)by(intro Eq;subst child;destruct Edge as[Z0|I0];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp I0);pose proof(Yoo(kinds hp));lia]).
assert(NewChild:Ygq more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct((YiRr track)start h hdr arr count M B Low after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Ne Du Range Vu RoomD Tail)as(R & (endhp & finlive & finks & Pfin & Dfin & Vfin & Mem & Rkind & Grow2 & Last) & Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|]]];split;[exact Mem|split;[exact Rkind|split]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2 & K2);destruct(Grow2 n V2)as(V3 & K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QdkQ.

Module QdkR.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y QaMe QbWj Qb8l QwB QL0 QcF.
Import QcCY QbtB Qak5 QeF Qfh.
Theorem YiRp(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr seg pl br arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YbeB s ->
YdT s h hp live kinds ->YeN s h hp live kinds seg pl ->live br ->(YmN track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->
Ymw s h live kinds ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YbeB,s)=(None,t) ->exists r k,Ya t(strlit "r")r /\(r=br \/ r=hp) /\YabP s t h hp live kinds r k arr count /\(YmN track)t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br Data Desc Room E.
let p:=eval hnf in YbeB in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(YqM _ _ _ _ _ Choice)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(A:Ya en(strlit "nib")seg /\Ya en(strlit "nlen")pl /\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N & L & C).
pose proof((YdwD track)start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(YhiB start en z h hp live kinds seg pl br arr count v M B Enter Pool Buf(or_intror In)Data Desc Room N L C Run)as(-> & Post).
exists hp,extension_block;split;[reflexivity|split;[right;reflexivity|exact(conj Post Tz)]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMQ _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[left;reflexivity|split;[exists hp,live,kinds;auto 9|exact Tab]]].
Qed.
End QdkR.

Module QdkS.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax Qb8u QcUj QaMe Qaj8 QbNa QL0 QcF QwB.
Import QdkQ QdkR QbtB Qak5 Qfh QeF.
Theorem YiRc(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ya38 s ->
YdT s h hp live kinds ->live node ->kinds node=extension_block ->YeN s h hp live kinds key len ->(YmN track)s hdr ->w2n hdr<=w2n h ->
Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Ya38,s)=(None,t) ->exists r tag,Ya t(strlit "r")r /\w2n hp<=w2n r /\YabP s t h hp live kinds r tag arr count /\(YmN track)t hdr.
Proof.
intros M B At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining Data Range Desc Room E.
let p:=eval hnf in Ya38 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YbeB,s)=(None,t))in E.
pose proof(YIA _ _ _ _ _ s t E)as Tick.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & fin & Args & Look & Run & Wrap & ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(Ycbo,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(A:Ya en(strlit "node")node /\Ya en(strlit "rk")(key+level)%w /\Ya en(strlit "rl")(len-level)%w /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size /\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd & Rk & Rl & Pt & Sz & Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct((YiRd track)start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size arr count v M B Site Pool In Kind(Yapi s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Data Range Desc Room Run)as(-> & (nh & more & ks & Pz & Dz & Vz & BrIn & BrK & Grow & Keep) & Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(End:reached QG.entry_call start YbeB after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg /\Ya after(strlit "pl")pl /\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(Ybir s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((YiRp track)start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(YcB0 s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r & tag & R & Age & (endhp & final & tags & Pfin & Dfin & Vfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End QdkS.

Module QdkT.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import Qaxm QOW QaMK Qkk.

Import Qay0 Qmg QaO0 Qwe Qh2 QcE Qav Qkr Qak4.
Import Qa73 Qa9k QboN QbyJ QbvX Qkn.
Import QcUi QcUk Qb8u QaPL Qa0Q Qa5d QbfF Qth Qbl QaMe QaAa.
Import QdkS QbtB Qb8y Qfh Qak5 QeF.
Theorem YiRf(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yanv s ->
YdT s h hp live kinds ->live node ->kinds node=extension_block ->YeN s h hp live kinds key len ->
Ya s(strlit "node")node ->YnW s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yanv,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r /\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r /\YabP s t h hp live kinds r tag arr count /\(YmN track)t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node /\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot /\Ya t(strlit "next_node")child /\Ygq live child /\memory t=memory s /\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N(K & Len & Lv & P & V)Off Bound Low T Data Range Desc Room E.
destruct(YgLE start s t node key level len M At N K Lv Len Bound E)as(en & fin & seg & sl & pl & Site & Run & _ & Mem & Gl & RetMem & RetGl & Keep & Exit & Se & Sl & Pl & Seg & Size & A & Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbN _ _ _ _ Site),(YbN _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qth.reached_byte_order _ _ _ _ Site),(Qth.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YTU s en h hp live kinds Mem Gl D BE)as(Pen & Ben).
assert(Te:(YmN track)en hdr)by(apply((YabQ track)s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct((Yf0W track)en fin h hp live kinds hdr node(YN _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_ & _ & _ & R & On & Ns & Nc & Valid & _ & M1 & G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(Ybl3 s en h live kinds arr count Mem Data Desc)as(De & Ve).
destruct((YiRc track)start en fin h hp live kinds hdr node key len level seg sl pl ptr size arr count M B Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne
(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len)
(Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen De Range Ve Room Run)as(r & tag & R & Age & (nh & more & ks & Pf & Dfin & Vfin & Hit & Kr & Grow & Buff) & Tf).
destruct(YTU fin t h nh more ks RetMem RetGl D2 B2)as(Pt & Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybl(strlit "go")Ya38 eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split;[exact Age|split]]].
+ destruct(Ybl3 fin t h more ks arr count RetMem Dfin Vfin)as(Dend & Vend).
exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Dend|split;[exact Vend|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]]]].
+ apply((YabQ track)fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QdkT.

Module QdkU.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9.
Import Qbjn Qa5e QOW Qfe QadM QJ2 Qol QaZJ.
Import Qb8o QbvW QcF QaPL.
Import Qcgk Qtq QaAa QAJ.
Import QcUo QcUq QbFQ QbfF Qcf2 QaSW QaMe.
Import QdkT QbtB Qb8y Qfh Qak5 QeF QcCV QwB.
Theorem YiRb(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysp s ->
YdT s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeN s h hp live kinds key len ->YnW s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(YmN track)s hdr ->Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysp,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r /\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r /\YabP s t h hp live kinds r tag arr count /\(YmN track)t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
YdT t h hp live kinds /\(YmN track)t hdr /\YeN t h hp live kinds key len /\Ya t(strlit "r")node /\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot /\Ya t(strlit "next_node")child /\Ygq live child /\
Ymw t h live kinds /\Yng t arr h count /\forall a,Y7V live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky & Ln & Le & V & VL)Bound Go Low Table Data Range Desc Room E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Ysp in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Yn1 _ _ _ _ G)in E;destruct(YxH _ _ _ _ _ _ _ _ AtK E)as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yyq s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Run)as(x & Reject & Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YaJ2 en x(n2w 2)C K Reject)as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y36;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((Ycnu track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(Ybgh en u h hp live kinds node C Pool In Ne W)as(Post & Loc & KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Yn1 _ _ _ _ T1),(Yrz _ _ _ _ T2)in Choice.
assert(Args:YnW u key len level ptr size)by(unfold YnW,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
pose proof(YeBR en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Hi;pose proof(w2n_lt hp)as Cap.
pose proof(YfeL en u h arr count node C Ne Desc Room ltac:(specialize(Above node In);lia)ltac:(rewrite Kind in Hi;change(w2n node+56<=w2n hp)in Hi;lia)W)as Vu.
destruct((YiRf track)start u z h hp live kinds hdr node key len level ptr size arr count M B Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Du Range Vu Room Choice)as[(r & tag & R & Done & Age & (nh & more & ks & Pf & Dz & Vz & Hit & Kr & Grow & Bf) & Tf)|(R & On & Ns & Nc & Valid & Mem & Gl)].
- left;exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact Done]|split;[exact Age|split;[exists nh,more,ks;split;[exact Pf|split;[exact Dz|split;[exact Vz|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]]]|exact Tf]]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D & _ & BE & _);destruct(YTU u z h hp live kinds Mem Gl D BE)as(Pz & Bz).
assert(Tz:(YmN track)z hdr)by(apply((YabQ track)u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
destruct(Ybl3 u z h live kinds arr count Mem Du Vu)as(Dz & Vz).
right;cbv zeta;change(memory(YcP s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact On]|split;[apply YcI;[discriminate|exact Ns]|split;[apply YcI;[discriminate|exact Nc]|split;[exact Valid|split;[exact Dz|split;[exact Vz|]]]]]]]]]].
intros a Hit;destruct(Yagg en u node C Ne W)as(_ & Away).

pose proof(YeF6(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(Yez4 _ _ _ Hit))as Out;apply Away;unfold Yaqm in Out;tauto.
Qed.
End QdkU.

Module QcUM.
Import QaSn.
Import QaQX.
Import Qakw.
Import QeF QwB.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qcqk QcUr Q14 QaMe.
Import Logic.FunctionalExtensionality.
Import QcCX QdkU Qcqu Qb8y Qbtw Qcqm QbtB Qak5.
Theorem Yf00(track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->(YcRk track)start h hdr arr count.
Proof.
intros M Base s t hp live kinds root oldslot node key len level ptr size At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YnW en key len level ptr size)by(unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof((YiRb track)start en z h hp live kinds node key len level ptr size hdr arr count M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot /\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybl(strlit "slot")Ysp eq_refl _ _ _ Choice I)|rewrite(Ybl(strlit "result")Ysp eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybl(strlit "go")YXN eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r & tag & R & Off & Age & (nh & more & ks & Pz & Dz & Vz & Hit & Kr & Grow & Bz) & Tz)|(Pz & Tz & Bz & R & On & Ns & Nc & Valid & Dz & Vz & OldCells)].
- destruct((Yeu6 track)z fin h nh more ks hdr root oldslot r C Pz Tz Low(Ygb0 _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & _).
assert(EndData: Ymw fin h more ks /\ Yng fin arr h count).
{ destruct Parent as[Zero|(_ & parent & Pin & Link)].
- subst oldslot;destruct(YdTz z fin r C(proj1 Sz)R Tail)as(_ & Mem & _);exact(Ybl3 z fin h more ks arr count Mem Dz Vz).
- destruct(Grow parent Pin)as(LiveP & Kp);assert(Apart:r<>parent).
{ intro Eq;subst r;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks parent Pin);pose proof(Yoo(kinds parent));lia. }
assert(Link2:Yb5X(ks parent)parent oldslot)by(rewrite Kp;exact Link).
destruct((YdwH track)z fin h nh more ks hdr parent oldslot r arr count C Pz Tz Low LiveP Link2(or_intror Hit)Apart(proj1 Sz)R Dz Vz Room Tail)as(_ & Df & Vf & _);exact(conj Df Vf). }
destruct EndData as(Df & Vf).
left;exists pub;split;[repeat(apply YcI;[discriminate|]);exact(Go _ Off)|split;[repeat(apply YcI;[discriminate|]);exact Res|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror Live)))|exact(conj Vf Tf)]]].
- destruct((Yeu6 track)z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & Bf & Mem & Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_ & Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf & Cf).
assert(EqMem:memory fin=memory z)by(apply functional_extensionality;exact Same).
destruct(Ybl3 z fin h live kinds arr count EqMem Dz Vz)as(Df & Vf).
right;split;[|exact(conj Df Vf)];set(next:=(node+n2w 48)%w)in *;set(child:=theWord(memory z next))in *.
exists pub,next,child;split;[exact Live|split;[repeat(apply YcI;[discriminate|]);exact Res|split;[exists node;split;[exact In|left;auto]|split;[repeat(apply YcI;[discriminate|]);exact Sf|split;[exact Valid|split;[repeat(apply YcI;[discriminate|]);exact Cf|split]]]]]].
+ change(memory fin next=Word child);rewrite Same;unfold child;destruct(memory z next);reflexivity.
+ split;[repeat(apply YcI;[discriminate|]);exact(Go _ On)|exact(conj Pf(conj Tf(Bf _ _ Bz)))].
Qed.
Definition YlAn `{pair_check : DescriptorPairCheck} {F} := @Yf00 true pair_check F.
End QcUM.

Module QcCZ.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB.
Import QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import Qbjn Qa5e QJ2 Qol QaZJ.
Import QaPL QbbP QaNL Qdf QtR QaX Qfk.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QaqJ QUO.
Import Qaae Q8n QbfD Qb1Q.
Import Qcf6 QbWg Qbk2 Q14.
Import QcF QaS QcUI QcCW Qb8i Qcqt QeF Qak5 Qfh QaUs QbWq QbqS.
Local Opaque guestAst Yi evaluate.
Theorem YhiL `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCc s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Y03 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
YHr s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YuY h vp vl ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YCc,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\Yaue t h r /\Yng t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(YgBP start s t h node M B At H Old Own Cell Nz Tag E)as(q & Hq & Q & Tree).
destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YfxQ s h node Own Typed Cell)as(key & len & hp & live & kinds & Pair & Pool & (Data & [Z|In]) & Buf);[contradiction|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YnW entry key len(n2w 0)vp vl)by(unfold entry,YnW,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:YeN entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(YlAq start entry z h hp live kinds node key len(n2w 0)vp vl arr count v M B Visit N Pool In Kind Nz Buf0 Keys Data Range Descs Room Run)as(r & -> & Flds & Vz).
assert(R:Ya(set_var(strlit "root")(ValWord r)(set_locals(locals s)z))(strlit "root")r)by reflexivity.
unfold Ya in Q,R;rewrite R in Q;injection Q as <-.
exists r;exact(conj Hq(conj R(conj(YeCB _ h r Tree Flds)Vz))).
Qed.
End QcCZ.

Module QdkV.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QabW.

Import QbfC.
Import Qcgl QbfF QaPL QL0 QcF Qcqi Qb1Z Qtq Q14 QwB.
Import Qcgm Qcgn.
Import Qcqm.
Import QcCX QcUK QcUL QeF QbqS Qak5 Qfh Qcqk.
Definition Yhlf {F}(s:state 64 F)(live:word64->Prop)(kinds:word64->trie_block_kind)(root slot node:word64):=
(slot=n2w 0 /\live node /\node<>n2w 0 /\(kinds node=extension_block \/kinds node=branch_block)) \/
(live root /\Y7V live kinds slot /\memory s slot=Word node /\Ygq live node).
Theorem YiRa(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->(YcRk track)start h hdr arr count ->reached QG.entry_call start Yeq s ->
YdT s h hp live kinds ->Yhlf s live kinds root slot node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->
YeN s h hp live kinds key len ->YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YmN track)s hdr ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yeq,s)=(None,t) ->(YdwI track)t h hp live kinds hdr key len arr count.
Proof.
intros M B Ext At Pool Cursor N Sl R Buf Keys Bound Low T Data Range V Room E.
assert(Par:slot=n2w 0 \/(live root /\Y7V live kinds slot /\memory s slot=Word node))by(destruct Cursor as[(Z & _)|(Live & P & Cell & _)];auto).
assert(ExtPar:insertion_parent live kinds root slot /\(slot=n2w 0 \/memory s slot=Word node))by(unfold insertion_parent;tauto).
assert(Non:live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->(YdwI track)t h hp live kinds hdr key len arr count).
{ intros I Nz[K|K].
- exact(Ext s t hp live kinds root slot node key len level ptr size At Pool I K Nz N Sl R(proj1 ExtPar)(proj2 ExtPar)Buf Keys Bound Low T Data Range V Room E).
- exact((YiQ9 track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool I K Nz N Sl R Par Buf Keys Bound Low T Data Range V Room E). }
destruct Cursor as[(_ & I & Nz & K)|(Live & Parent & Cell & Ch)];[exact(Non I Nz K)|].
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact((YiRj track)start s t h hp live kinds hdr root slot key len level ptr size arr count M B At Pool Live N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
- destruct Ch as[Z|I];[contradiction|];destruct(kinds node)eqn:Kind.
+ destruct Data as(_ & _ & Edges);specialize(Edges node I);rewrite Kind in Edges;contradiction.
+ left;exists root;exact((YiRi track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M B At Pool Live I Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
+ apply Non;auto.
+ apply Non;auto.
Qed.




Theorem YiRg(track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(YcRk track)start h hdr arr count ->
forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start(While Yff Yeq)s ->
Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->
YdT s h hp live kinds ->(YmN track)s hdr ->Yhlf s live kinds root slot node ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->Ymw s h live kinds ->YuY h ptr size ->
Yng s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yff Yeq,s)=(None,t) ->
exists r,Ya t(strlit "result")r /\Yaue t h r /\Yng t arr h count /\(YmN track)t hdr.
Proof.
intros M B Low Ext s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds root slot node key len level ptr size At Go Res Sl N Pool Table Cursor Buf Keys Bound Data Range Desc Room E.
assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((YiRa track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)
as[(r & Off & R & Pr & Du & Tt)|((pub & next & child & Vpub & Result & Slot & Sl0 & Ch & Nd & Link & On & P & T & KeyB) & Du & Vu)].
+ assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached QG.entry_call start(While Yff Yeq)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YdOW start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name Yeq=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybl name Yeq Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as <-;rewrite Size in SU;injection SU as <-.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd P T(or_intror(conj Vpub(conj Slot(conj Link Ch))))KeyB(conj K(conj L(conj Lv(conj V Size))))Fit Du Range Vu Room E).
Qed.
End QdkV.

Module QcUN.
Import QaSn.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import Qbjn Qa5e QOW Qfe QJ2 Qol QaZJ.
Import QaPL QbbP.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QabW.
Import Qcf5.
Import QcF Qai.
Import QcCZ QdkV QcCX QbqS QeF Qak5 Qfh QcCW QaUs.
Theorem YiRk(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len ptr size arr count ret hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(YcRk track)start h hdr arr count ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Ya s(strlit "node")node ->YdT s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->YeN s h hp live kinds key len ->YnW s key len(n2w 0)ptr size ->(YmN track)s hdr ->
Ymw s h live kinds ->YuY h ptr size ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\Yaue t h r /\Yng t arr h count /\(YmN track)t hdr.
Proof.
intros M B Low Ext At Nd Pool In Nz Kind Buf Keys Table Data Range Desc Room Run;rewrite insertion_prologue_checked in Run,At;unfold YaBW,YaBT in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
unfold Yanw in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yff Yeq,entry))as[[o|]u]eqn:Loop.
- injection Run as -> _;exact(False_rect _(YfQ(While Yff Yeq)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YnW entry key len(n2w 0)ptr size)by(unfold entry,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YiRg track)start h hdr arr count M B Low Ext entry u hp live kinds(n2w 0)(n2w 0)node key len(n2w 0)ptr size Site eq_refl eq_refl eq_refl N Pool Table(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Loop)as(r & R & Ready & Vz & Tab).
destruct(Yly u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.




Import QaqJ Qb8i Qaae Q8n.
Local Opaque guestAst Yi evaluate.
Theorem Yf01(track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCc s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Y03 s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
YHr s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YuY h vp vl ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
w2n hdr<=w2n h ->(YmN track)s hdr ->(YcRk track)start h hdr arr count ->
evaluate(YCc,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\Yaue t h r /\Yng t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YfxQ s h node Own Typed Cell)as(key & len & hp & live & kinds & Pair & Pool & (Data & [Z|In]) & Buf);[contradiction|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as T;destruct Tag as[Z|Z];rewrite Z in T;destruct(kinds node);try discriminate T;auto).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YnW entry key len(n2w 0)vp vl)by(unfold entry,YnW,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:YeN entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct((YiRk track)start entry z h hp live kinds node key len vp vl arr count v hdr M B Low Ext Visit N Pool In Nz Kind Buf Keys Table Data Range Descs Room Run)as(r & -> & TypedR & Vz & _).
exists r;split;[|split;[|exact(conj TypedR Vz)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Definition YlAo `{pair_check : DescriptorPairCheck} {F} := @Yf01 true pair_check F.
End QcUN.

Module QdkW.
Import QaQX.
Import QcUE QbY.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB.
Import QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import Qbjn Qa5e QJ2 Qol QaZJ.
Import QaPL QbbP QaNL Qdf QtR QaX Qfk.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QaqJ QUO.
Import Qaae Q8n QbfD Qb1Q.
Import Qcf6 QbWg Qbk2 Q14.
Import QcF QaS QcUI QcCW Qb8i Qcqt QeF Qak5 Qfh QaUs QbWq QbqS.
Local Opaque guestAst Yi evaluate.
Import QcUM QcUN QcCZ Qcqt.
Theorem YlAc `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y2g s ->
Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->Y03 s h ->YHr s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YuY h ptr len ->len<>n2w 0 ->
Yng s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->Ycw s hdr ->
evaluate(Y2g,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\Yaue t h r /\Yng t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Low Table Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(YhiJ start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite <-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_ & Lo & _);change(w2n YF<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Yn1 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(YhiL start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp & r & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) & (_ & _ & Edges) & Stored & Member).
rewrite Cell in Stored;injection Stored as <-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YnA]in Tag;intuition congruence. }
exact(YlAo start s t h old ptr len arr n hdr M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Low Table(YlAn start h hdr arr n M B)Run).
Qed.
End QdkW.

Module QbI5.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QeS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QanQ QawH QauC.
Import Qa3V.

Import QLd.
Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Import QUO Qbec Q28 Qat6 QwB.
Import QOc Q8n QWH QO8.

Import Qb8n QbCc QbFN Qb1V Qb1U QcF QaS.
Import QbfE QboM Qai.
Import Qb8x QaUs Qa30 QbqS QcCS QbWp Qfh QeF QL0 Qak5 QyT.
Local Opaque guestAst Yi evaluate.
Lemma structural_typed_handle {F}(s:state 64 F)h:YHr s h ->Y7X s h.
Proof.
intros(hp & root & live & kinds & (out & dst & sec & Hp & O & D & Room & Low & Key & Above & Sec & Blocks & Graph & Paths & High) & _ & Cell & In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import QdkW.
Theorem YhiG `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YhiE start lower.
Proof.
intros M B s t h hdr arr n ptr len ret At H Typed Ptr Len(Valid & Nz)V Size Below(out & dst & O & D & OL & DL)Order Table E Time.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YaZo _ _ _ _ _ _ _ _ E)as(en & last & Edge & Tail & ->).
pose proof(YezY start s en h M B At H Own Edge)as(Hm & Data).
pose proof(Yg5e start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Ygm out<=w2n arr)by(unfold Ygm;apply N.max_lub;lia).
destruct(YhiI start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields & Ven).
assert(Args:Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")len).
{ destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc & ls & rt & val & z & _ & _ & ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YaYG start s M B At)as(hp & argn & P & Cap & _).
assert(Credit:YaG(w2n hdr)(globals s)).
{ destruct Own as(p & o0 & d0 & root & sec & live & kinds & Ptr0 & _ & _ & Room & _);rewrite P in Ptr0;injection Ptr0 as <-;exists hp;split;[exact P|lia]. }
pose proof(Yf9d start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(Yf9C start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & end_ & Read & Rest & ->).
destruct(YES _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(YaEa en v Read)as(handle & old & Handle & Cell & ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaB p q st end_ ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':Y03(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & o0 & d0 & root & sec & live & kinds & key & sz & Graph & Pair & More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct Args as(PtrE & LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in *.
assert(Args':Ya row(strlit "vptr")ptr /\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(YlAc start row before h hdr arr n old ptr len M B Site HH RR Cell Data' (YaBY row h(YeqD row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Below T Step)as(r & Hafter & Rafter & Node & Vafter).
exact(YhiH before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
Definition YgEy {F} := @YhiG YeR6 F.
End QbI5.

Module QbWs.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14 QOc.
Import QaVU Qb1W QboM Qai.

Import Qf6 Qau Qaj Qad QaM Qa30 Qgc QbFS Qbjs QeF Qfh Qak5 Qa3Z QapS QwB Qdz.
Import QbI4 Qb8x QbI5.
Theorem YcET input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(Yir7 input ctxt s0 k hdr lower D Prior Saved).
apply(YfOO input ctxt s0 k hdr lower D);apply YgEy.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)].
- exact(Yad _ _ _ D).
Qed.
End QbWs.

Module QgI.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QaW.
Import Qf6 Qbjs Qgc QeF.
Import QdkB QbFS QbWs Qgu.
Theorem YlHe input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
YaG(w2n hdr)(globals pre) ->Ycw pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->
Yo pre mark ->eval pre(YkL(strlit "pl")32)=Some(ValWord arr) ->eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->Yw9 start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->exists b,reached indexed_transactions pre Yv8 b /\
evaluate(Yv8,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd /\YaG(w2n hdr)(globals b) /\Ycw b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved EndTime;eapply(YlEN input ctxt s0 k pre last hdr dst wd arr n mark ret lower D);try eassumption.
exact(YcET input ctxt s0 k hdr lower D Prior Saved).
Qed.
Theorem YlHf input ctxt s0 k s t hdr wd(n:N)ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yv8 s ->YaG(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycw s hdr ->
eval s(YkL(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached Yv8 s YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\Ycw u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved E Cut;eapply(YlEP input ctxt s0 k s t hdr wd n ret lower D);try eassumption.
exact(YcET input ctxt s0 k hdr lower D Prior Saved).
Qed.
End QgI.

Module Qg2.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Theorem YkQb input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists b last wd,reached YfU en Yv8 b /\evaluate(Yv8,b)=(Some(panSem.Return ret),last) /\
Ya b(strlit "wr")wd /\w2n hdr<=w2n wd /\w2n wd+32<=w2n Yy /\YaG(w2n hdr)(globals b) /\Ycw b hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yb56 start en M(Yad _ _ _ D)Site)as Layout.
destruct(YeQv en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(YcSC en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(YeMm p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(Yn _ _ _ _ _ _ At Next)as To;pose proof(Yn _ _ _ _ _ _ Site To)as Here.
destruct(Yd2r en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(Yd5v en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & B).
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YdyX en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ye17 pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:Yod pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold YpN in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YbsR hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaN _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
destruct(YlHe input ctxt s0 k pre last hdr dst wd arr n mark ret lower D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved ltac:(lia))as(b & Path & Rest & Out & CreditB & Tab).
exists b,last,wd;split;[exact(Yn _ _ _ _ _ _ To Path)|auto 8].
Qed.
End Qg2.

Module QdkX.
Import QaP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QRB Qb3 Qay.
Import Qaxk Qib QaY.
Import string.
Import mlstring.
Import Ast.
Import QT QN.
Import QHX Qdf QU Qae QZ Qg1 Qd3.
Theorem YkQk {F}(s t:state 64 F)arr n:
mapped s ->w2n arr<=w2n Yy ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")n ->Ya s(strlit "i")(n2w 0) ->
evaluate(While(fst YbaD)YkH,s)=(None,t) ->w2n n<=2147483648.
Proof.
intros M Cap Ar Nn I Run;destruct(N.le_gt_cases(w2n n)2147483648)as[Ok|Big];[exact Ok|exfalso].
assert(No:forall fuel(st:state 64 F)i,clock st=fuel ->i<=2147483648 ->mapped st ->Ya st(strlit "slice_arr")arr ->
Ya st(strlit "n")n ->Ya st(strlit "i")(n2w i) ->evaluate(While(fst YbaD)YkH,st)=(None,t) ->False).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i <- Small Map A N J E.
assert(G:eval st(fst YbaD)=Some(ValWord(n2w 1))).
{ change(eval st(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 1)));cbn[eval];rewrite J,N;cbn[asm.word_cmp ValWord].
assert(L:((n2w i:word 64)<+n)%w=true)by(apply WORD_LO;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]);rewrite L;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(YkH,dec_clock st))as[[o|]u]eqn:Row;[pose proof(YfQ YkH eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E|].
destruct(N.eq_dec i 2147483648)as[->|Less].
- destruct(YffG(dec_clock st)u Map Row)as(w & Read & Range).
unfold Ya0Z,dec_clock in Read;rewrite eval_set_clock in Read;rewrite(Yud _ _ _ _ _ 16 A J)in Read;injection Read as <-.
unfold Ygh in Range;rewrite word_mul_n2w,Yq in Range;change heapEnd with 33806089704 in Range;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia.
- pose proof(YhS(strlit "i")YkH 1 eq_refl(dec_clock st)(n2w i)J)as Step;rewrite Row,word_add_n2w in Step.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock st-1)in Drop.
apply(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(YP _ _ _ _ Row Map));try assumption.
+ unfold Ya;rewrite(Ybl(strlit "slice_arr")YkH eq_refl _ _ _ Row Logic.I);exact A.
+ unfold Ya;rewrite(Ybl(strlit "n")YkH eq_refl _ _ _ Row Logic.I);exact N. }
exact(No(clock s)s 0 eq_refl ltac:(lia)M Ar Nn I Run).
Qed.
End QdkX.

Module QcUO.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QdkX QEE.
Theorem YgWK {F}(s t:state 64 F)arr n ret:
mapped s ->w2n arr<=w2n Yy ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")n ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->w2n n<=2147483648.
Proof.
intros M Cap A N Run;pose proof(reached_root(Yh guestFn_build_mpt_indexed)s)as At.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & z & last & _ & _ & _ & _ & _ & Site & Tail & _).
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs2 & body2 & ls2 & rt2 & val2 & z2 & last2 & _ & _ & _ & _ & _ & Init & Body & _).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & [= <-] & _ & To & Phase & _).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in * end.
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
destruct(Qav.Ydl Yur _ head final ret(fun x y v X=>YfQ Yur eq_refl x y _ X)Phase)as(post & Loop & _).
assert(Args:Ya head(strlit "slice_arr")arr /\Ya head(strlit "n")n).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(YkQk head post arr n(path_mapped _ _ _ _ M To)Cap(proj1 Args)(proj2 Args)eq_refl Loop).
Qed.
End QcUO.

Module Qg4.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Import QaNP Qb8v.
Import Qgu QbRQ QbCg QaW.
Import Qf6 Qbjs Qgc Qcgu.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y7W entry mark arr n ->(0<n ->Yw9 start hdr arr) ->YdFR entry hdr lower.
Import QcUO QbRQ QgI.
Theorem YkRT input ctxt s0 k s t hdr wd ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yv8 s ->YaG(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycw s hdr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached Yv8 s YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\Ycw u hdr.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcSL s t hdr wd ret Ms Floor W E)as(base & top & count & b & last & Hit & Phase & Read & Arr & Nn & Wb & Hp & Range & Limit & _).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")args)YI2 b last ret eq_refl Phase)as(u & Call & Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Args:Ya entry(strlit "slice_arr")base /\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(YgWK entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(YlHf input ctxt s0 k s t hdr wd(w2n count)ret lower D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End Qg4.

Module QbaG.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Theorem YiY5 input(start s t:state 64 HostMemory)base scratch hash ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists fin,Yo t fin /\w2n fin<=w2n Yy /\ret=ValWord si /\YaP5(memory t)si fin hash.
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaB Y6e YXM s t ret eq_refl E)as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start YXM a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(Yi68 input start a t base scratch hash ret M Ra ltac:(unfold Yo;rewrite(YaOB s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(YaOB s a _(proj1 Ms)Pre);exact Sc)Gap Low Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YjBe input(start s t:state 64 HostMemory)base scratch hash:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(Ygc,s)=(None,t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists fin,Yo t fin /\w2n fin<=w2n Yy /\Ya t(strlit "si")si /\YaP5(memory t)si fin hash.
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(YiY5 input start en u base scratch hash rv M At Hp Sc Gap Low Fit Al O H Dom Run)as(fin & Hz & Bound & Eq & Layout);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply YaS|exact Layout].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
End QbaG.

Module QbbR.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Local Opaque guestAst evaluate_decls.
Theorem YaWh input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
exists base scratch fin,Yo s base /\w2n scratch+32<=w2n base /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\Yo t fin /\w2n fin<=w2n Yy /\
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si /\YaP5(memory t)si fin scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YckH start s Ygc M Base(Yb1c _ _ D)eq_refl At)as(scratch & Sc & base & Hp & Low & Fit).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybq5 _ _ _ D))).
destruct(Yinr start s Ygc M Base(Ygaa _ _ D)eq_refl At)as(hash & Sh & h & Hh & Floor & _).
rewrite Hp in Hh;injection Hh as <-.
destruct(YjBe input start s t base scratch hash M At Hp Sc Low Floor Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run)as(fin & Ht & Bound & Si & Hash).
destruct length_path_checks as(_ & Post & _).
assert(Keep:FLOOKUP(globals t)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk"))by(exact(Yao _ _ Post(Ygc,s) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)).
exists base,hash,fin;split;[exact Hp|];split;[exact Floor|];split;[exact(eq_trans Keep Sh)|];auto.
Qed.
End QbbR.

Module QbaH.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qa2 QaY.
Import QayH QaJF Qa7W Qat5 Qbe QrR QawY Qav Qag.
Lemma YaZb mem si lo hi scratch:w2n lo<=w2n hi ->YaP5 mem si lo scratch ->YaP5 mem si hi scratch.
Proof. intros Gap(S & H & pl & rq & n & Ptr & V & N & R & Sr & Gr & Counts & P);split;[exact S|];split;[lia|].
exists pl,rq,n;split;[exact Ptr|];split;[exact V|];split;[exact N|];split;[exact R|];split;[exact Sr|];split;[lia|];split;[exact Counts|];exact(YeQA _ _ _ _ _ Gap P).
Qed.
Lemma YgTo(si out:word 64)pc ls rt:lookup_code Yi(strlit "htr_new_payload_request")[ValWord si;ValWord out]=Some(pc,(ls,rt)) ->
pc=Y5B /\ls=(FEMPTY |+ (strlit "si",ValWord si) |+ (strlit "out",ValWord out)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Y5B,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem Ya6a {F}(s t:state 64 F)si out hp scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaP5(memory s)si hp scratch ->evaluate(payload_hash_call,s)=(None,t) ->Yag7 s t hp scratch out.
Proof.
intros M H Hi Si O Sc Fit I E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YgTo _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yjhk en z hp si out scratch val M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End QbaH.

Module Qbc2.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qlb QkR Qk0 QbO Qf1 QfC Qct Qax Qao.
Definition YhmZ(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "verify_stateless_new_payload")|_=>false end.
Example verify_writer_check:forallb(YaE YhmZ Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaf8 {F}(s t:state 64 F)low:
mapped s ->YaG low(globals s) ->evaluate(payload_hash_call,s)=(None,t) ->YaG low(globals t).
Proof.
intros M Floor Hash.
assert(Path:reached hash_then_verify s Yazi t)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Hash)]).
refine(Ym0 hash_then_verify s low(proj1 M)_ YhmZ verify_writer_check
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Floor Yazi t Path eq_refl).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)hash_then_verify s q y(proj1 M)
ltac:(vm_compute;reflexivity)Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qbc2.

Module QcC0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 QahC.
Import QcS Qjv Q9K Qs0 QbP Qau QkY Qaw QiZ Qaf Qbz QoM.
Definition decoder_entry_arenas p:=forall F(s u:state 64 F),mapped s ->Y7 s ->
reached p s Ygc u ->Y7 u.
Definition YdJW f:=negb(bool_decide(f=strlit "main")).
Example decoder_only_main:forallb(YaE YL9 YdJW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded p:excludes_site YL9 YdJW p=true ->decoder_entry_arenas p.
Proof.
intros Q F s u M P R;pose proof(YaT _ _ decoder_only_main p s Ygc u(proj1 M)Q R)as X;discriminate X.
Qed.
Lemma Ying:decoder_entry_arenas Ygc.
Proof.
intros F s u M P R;destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(q & z & Edge & Tail)];[exact P|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ decoder_only_main _ _ _ _ _ _(proj1 M)H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail)end.
- exfalso;lazymatch type of Tail with reached ?b ?en _ _=>pose proof(YaT _ _ decoder_only_main b en Ygc _(Ye5 _ _ _ _(proj1 M)Edge)eq_refl Tail)as Bad;discriminate Bad end.
Qed.
Lemma YinA a b:@decoder_entry_arenas a ->(forall F,@YaFp F a) ->decoder_entry_arenas b ->decoder_entry_arenas(Seq a b).
Proof.
intros L Keep R F s u M P Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;[eapply L;eassumption|].
match goal with E:evaluate(a,_)=_|-_=>exact(R F _ u(YP _ _ _ _ E M)(Keep F _ _ _ M P E Logic.I)Tail)end.
Qed.
Lemma Yinz a b:decoder_entry_arenas a ->excludes_site YL9 YdJW b=true ->decoder_entry_arenas(Seq a b).
Proof.
intros L Ex F s u M P Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & z & Edge & Tail)];[discriminate Bad|].
assert(Cz:code z=Yi)by(eapply Ye5;[exact(proj1 M)|exact Edge]).
inversion Edge;subst;[eapply L;eassumption|];pose proof(YaT _ _ decoder_only_main _ _ Ygc _ Cz Ex Tail)as Bad;discriminate Bad.
Qed.
Lemma Yiny k sh e p:decoder_entry_arenas p ->decoder_entry_arenas(Dec k sh e p).
Proof.
intros Next F s u M P Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u M P Tail)end.
Qed.
Lemma Yinx k sh args q:decoder_entry_arenas q ->decoder_entry_arenas(DecCall k sh(strlit "alloc")args q).
Proof.
intros Next F s u M P Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ decoder_only_main _ _ _ _ _ _(proj1 M)H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail)end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & L & _)end;rewrite(proj1 M)in L.
match goal with E:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>lazymatch type of Tail with reached _ ?bound _ _=>
exact(Next F bound u(YP _ en _ _ E M) (YbTH _ _ _ _ L(dec_clock s)mid _ M P E)Tail)end end.
Qed.
Lemma YjBm:decoder_entry_arenas YpC.
Proof.
unfold YpC,YoD;cbn[guestFn_main body].
repeat first[apply Yinz;[exact Ying|vm_compute;reflexivity]
|apply Yiny|apply Yinx|apply YinA;[apply decoder_excluded;vm_compute;reflexivity|intro F;apply(YvL _ YHz);vm_compute;reflexivity|]].
Qed.
Theorem YeBy {F}(start d:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Ygc d ->Y7 d.
Proof.
intros M Base Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>change(reached(Seq Yf2 YpC)en Ygc d)in Tail;
destruct(Ya0e Yf2 YpC en d Ygc(proj1 M)eq_refl eq_refl Tail)as(a & Init & Rest);
exact(YjBm F a d(YP _ en _ _ Init M)(Yyi en a M Base Init)Rest)end.
Qed.
End QcC0.

Module QdkY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 QahC.
Theorem YinB {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YL9 p=true ->reached QG.entry_call s p u ->YbY u Yc3 Yc2 YF /\YaG(w2n YF)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ya0e Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ya0e Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ya0e YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
split;[exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3)|].
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF)Cc _ YL9 ltac:(vm_compute;reflexivity)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QdkY.

Module Qbc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq.
Import QFQ Qam QaS Qlb QcI.
Import Qf1 QahC.
Import QcS Qjv Q9K Qs0 QbP Qau QkY Qaw QiZ Qaf Qbz QoM.
Import QcC0 QdkY Qdy QbY Qjr Qan Qah QayH Qab.
Definition Yi0E:=invokes_name(strlit "htr_new_payload_request").
Example payload_hash_unique_call:forallb(YaE Yi0E YdJW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yf5V {F}(c h:state 64 F):mapped c ->Y7 c ->reached Yns c payload_hash_call h ->Y7 h.
Proof.
intros M A R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & z & E & Tail)];[discriminate Bad|].
unfold Yns in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ payload_hash_unique_call _ _ _ _ _ _(proj1 M)H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ payload_hash_unique_call _ en _ _(proj1 M)Ex Tail)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & L & _)end;rewrite(proj1 M)in L.
match goal with Call:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>pose proof(YbTH _ _ _ _ L(dec_clock c)mid _ M A Call)as Az;pose proof(YP _ en _ _ Call M)as Mz end.
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & v & Step & More)];[discriminate Bad|].
inversion Step;subst.
+ destruct(Ya5 _ _ _ _ More)as[(_ & <-)|(pc2 & u2 & Edge & Later)];[exact Az|].
inversion Edge;subst.
match goal with H:QJ.entry_call ?source _ _ _ _ _|-_=>pose proof(Yeh _ _ payload_hash_unique_call source _ _ _ _ _(proj1 Mz)H eq_refl)as Ex end.
lazymatch type of Later with reached _ ?en _ _=>pose proof(YaT _ _ payload_hash_unique_call _ en _ _(proj1 Mz)Ex Later)as Bad;discriminate Bad end.
+ assert(Cv:code v=Yi)by(lazymatch type of Step with child_run ?src ?st ?dst ?v=>exact(Ye5 src st dst v(proj1 Mz)Step)end).
pose proof(YaT _ _ payload_hash_unique_call Yazi v payload_hash_call h Cv eq_refl More)as Bad;discriminate Bad.
Qed.
Local Opaque guestAst Yi evaluate functions.
Lemma Yjfh {F}(d c h t:state 64 F)key:
mapped d ->evaluate(Ygc,d)=(None,c) ->reached Yns c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
Yc8o key=true ->keeps_key key YRw Ygc=true ->keeps_key key YRw Yns=true ->
keeps_key key YRw payload_hash_call=true ->FLOOKUP(globals t)key=FLOOKUP(globals d)key.
Proof.
intros Md Dec Path Hash T Q1 Q2 Q3;pose proof(YP _ _ _ _ Dec Md)as Mc;pose proof(path_mapped _ _ _ _ Mc Path)as Mh.
exact(eq_trans(Yao key YRw T(payload_hash_call,h) (proj1 Mh)Q3 _ _ Hash) (eq_trans(proj2(Yam key YRw T Yns c payload_hash_call h(proj1 Mc)Q2 Path)) (Yao key YRw T(Ygc,d) (proj1 Md)Q1 _ _ Dec))).
Qed.
Example input_hash_key_checks:forallb(fun k=>keeps_key k YRw Ygc &&keeps_key k YRw Yns &&keeps_key k YRw payload_hash_call)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjaZ {F}(d c h t:state 64 F)st pad frontier:
mapped d ->evaluate(Ygc,d)=(None,c) ->reached Yns c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
YbY d st pad frontier ->YbY t st pad frontier.
Proof.
intros Md Dec Path Hash(St & Pad & Layout);pose proof(YP _ _ _ _ Dec Md)as Mc;pose proof(path_mapped _ _ _ _ Mc Path)as Mh.
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ss & Sp).
assert(L:forall key,Yc8o key=true ->In key(map strlit["keccak_st";"keccak_pad"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals d)key).
{ intros key T Incl;pose proof((proj1(forallb_forall _ _)input_hash_key_checks)key Incl)as Q;apply andb_true_iff in Q as(Q & C);apply andb_true_iff in Q as(A & B).
exact(Yjfh d c h t key Md Dec Path Hash T A B C). }
split;[exact(eq_trans(L(strlit "keccak_st")Ss ltac:(cbn;auto))St)|];split;[exact(eq_trans(L(strlit "keccak_pad")Sp ltac:(cbn;auto))Pad)|exact Layout].
Qed.
Theorem Ya3A {F}(start d c h t:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygc d ->
evaluate(Ygc,d)=(None,c) ->reached Yns c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
Yo d base ->Y7 t /\YbY t Yc3 Yc2 YF /\
w2n YF<=w2n base<=w2n Yy.
Proof.
intros M Base Site Dec Path Hash Hp;pose proof(path_mapped _ _ _ _ M Site)as Md.
pose proof(YP _ _ _ _ Dec Md)as Mc;pose proof(path_mapped _ _ _ _ Mc Path)as Mh.
pose proof(YeBy start d M Base Site)as Ad.
pose proof(Qau.YdqR d c Md Ad Dec)as Ac.
pose proof(Yf5V _ _ Mc Ac Path)as Ah.
split;[exact(YvL _ YHz payload_hash_call ltac:(change(Yye(strlit "htr_new_payload_request")=true);apply(proj1(forallb_forall _ _)Yh0I);cbn[Yehz map List.In];tauto)h t None Mh Ah Hash Logic.I)|].
destruct(YinB start d Ygc M Base eq_refl Site)as((St & Pad & Layout) & hp & Ptr & Low & Cap).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-;split;[|auto].
apply(YjaZ d c h t _ _ _ Md Dec Path Hash);unfold YbY;auto.
Qed.
End Qbc3.

Module Qcqv.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat QaM QJ QaX.
Import QbmQ Qak QaJ QaF QcN.
Definition witness_binding name:=match find_binding name(Yh guestFn_decode_stateless_input)with
|Some b=>b|None=>panLang.Skip end.
Definition YdD9(p:prog 64):=match p with DecCall _ _ _ args _=>args|_=>[]end.
Definition Yce8(p:prog 64):=match p with DecCall _ _ _ _(Seq _(Seq _ b))=>b|_=>panLang.Skip end.
Definition YaWK name idx off:=panLang.Store(increment(strlit "si")(n2w off))(RField idx(Var Local name)).
Definition YcWl name off args tail:=DecCall name(Comb[One;One])(strlit "decode_bytes_list")args
(Seq(YaWK name 0 off)(Seq(YaWK name 1(off+8))tail)).
Lemma YlPW {F} root(start s t:state 64 F)name off args tail si ret(Gprop:fmap varname(v 64)->Prop):
(forall(entry z:state 64 F)val,code entry=Yi ->memaddrs entry=memaddrs s ->Gprop(globals entry) ->
evaluate(Yh guestFn_decode_bytes_list,entry)=(Some(panSem.Return val),z) ->Gprop(globals z)) ->
Gprop(globals s) ->name<>strlit "si" ->code s=Yi ->Ya s(strlit "si")si ->
reached root start(YcWl name off args tail)s ->
evaluate(YcWl name off args tail,s)=(Some(panSem.Return ret),t) ->
exists u last n,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory u(si+n2w(off+8))%w=panSem.Word(n2w n) /\2*n+2<dimword 64 /\Gprop(globals u) /\Ya u(strlit "si")si /\memory t=memory last /\n<1073741824.
Proof.
intros Keep Init Ne C Si Path E;destruct(YAU _ _ _ _ _ _ _ _ _ _ Path E)as(vs & b & ls & rt & val & z & last & Args & Look & Visit & Call & Cont & Body).
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(YgUu _ _ _ _ _ _ _ _ Fn Look)as Eq;subst b.
destruct(Yim9(set_locals ls(dec_clock s))z val C Call)as(a & n & -> & Small).
assert(Fit:2*n+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YcM _ _ _ _ _ _ Body)as(mid & First & Next).
destruct(YcM _ _ _ _ _ _ Next)as(u & Second & Tail).
destruct(Ybi _ _ _ _ First)as(L & G).
assert(P:Ya mid(strlit "si")si)by(unfold Ya;rewrite L;apply Yav;assumption).
assert(V:FLOOKUP(locals mid)name=Some(panSem.RStruct[a;ValWord(n2w n)]))by(rewrite L;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Q:eval mid(RField 1(Var Local name))=Some(ValWord(n2w n)))by(cbn[eval];rewrite V;reflexivity).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w(off+8))P)Q Second)as(_ & Saved & _).
destruct(Ybi _ _ _ _ Second)as(L2 & G2).
assert(Gu:Gprop(globals u))by(rewrite G2,G;exact(Keep(set_locals ls(dec_clock s))z _ C eq_refl Init Call)).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite L2;exact P).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs2 & b2 & ls2 & rt2 & val2 & z2 & last2 & A2 & Lk & C2 & B2 & ->).
rewrite Args in A2;injection A2 as <-;rewrite C,Look in Lk;injection Lk as Be Le Re;subst b2 ls2 rt2.
change(evaluate(Yh guestFn_decode_bytes_list,set_locals ls(dec_clock s))=(Some(panSem.Return val2),z2))in C2;rewrite Call in C2;injection C2 as <- <-;unfold bound in Body;rewrite Body in B2;injection B2 as <-.
exists u,last,n;split;[eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)]|repeat first[assumption|split|reflexivity]].
Qed.


Example witness_store_sites:
witness_binding(strlit "st0")=YcWl(strlit "st0")40(YdD9(witness_binding(strlit "st0")))(Yce8(witness_binding(strlit "st0"))) /\
witness_binding(strlit "cd")=YcWl(strlit "cd")56(YdD9(witness_binding(strlit "cd")))(Yce8(witness_binding(strlit "cd"))).
Proof. split;reflexivity. Qed.
End Qcqv.

Module QcC1.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat QaM QJ QaX.
Import QbmQ Qak QaJ QaF QcN.
Import Qcqv QbkS QbkT QEE QcfR Qb1J Qa1H Qa1I QaS QdK Qaw QbP QQ QG Qab Qa2 Qah QZ.
Definition Ycwf floor(scratch:word 64)gs:=YaG floor gs /\FLOOKUP gs(strlit "ssz_offs")=Some(ValWord scratch).
Lemma YlPi {F} floor scratch(s t:state 64 F)ret:
mapped s ->Ycwf floor scratch(globals s) ->
evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
Ycwf floor scratch(globals t).
Proof.
intros M(Floor & Sc)Call;split.
- pose proof(Yp8(F:=F)_(Ytr floor)_(decoder_heap_sound floor)
(Yh guestFn_decode_bytes_list)ltac:(vm_compute;reflexivity))as K.
exact(K s t _ M Floor Call Logic.I).
- rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)
(Yh guestFn_decode_bytes_list)eq_refl s t _(proj1 M)Call);exact Sc.
Qed.
Lemma Yjpf first name:
(first=56 /\name=strlit "st0") \/ (first=72 /\name=strlit "cd") ->
Yawi first[] (Yce8(witness_binding name)).
Proof. intros[(-> & ->)|(-> & ->)];verify_input_tail. Qed.
Theorem YkOA {F}(start s t:state 64 F)name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->reached QG.entry_call start(witness_binding name)s ->Ya s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
Ycwf(w2n si+off+16)scratch(globals s) ->
evaluate(witness_binding name,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M At P Fits Low G E;pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Shape:witness_binding name=YcWl name off(YdD9(witness_binding name))(Yce8(witness_binding name)))
by(destruct Choice as[(-> & ->)|(-> & ->)];apply witness_store_sites).
rewrite Shape in At,E.
destruct(YlPW QG.entry_call start s t name off(YdD9(witness_binding name))(Yce8(witness_binding name))si ret(Ycwf(w2n si+off+16)scratch)
ltac:(intros en z val C Dom;apply YlPi;split;[exact C|rewrite Dom;apply Ms])
G ltac:(destruct Choice as[(-> & _)|(-> & _)];discriminate) (proj1 Ms)P At E)
as(u & last & n & R & Tail & Cell & Small & (Floor & Scratch) & Si & End & Width).
set(a:=(si+n2w(off+8))%w)in *.
assert(A:w2n a=w2n si+(off+8))by(unfold a;apply Yq;destruct Choice as[(_ & ->)|(_ & ->)];lia).
assert(Frame:Yawi(off+16) [] (Yce8(witness_binding name)))by
(apply Yjpf;destruct Choice as[(-> & ->)|(-> & ->)];auto).
exists n;split;[|exact Width];rewrite End.
rewrite(Frame F start u last si a scratch ret M R);[exact Cell| |exact Fits|lia|left;lia|exact Tail].
split;[exact Si|];split;[intros k sh Bad;discriminate Bad|];split;[exact Scratch|replace(w2n a+8)with(w2n si+off+16)by lia;exact Floor].
Qed.
End QcC1.

Module QcUP.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat QaM QJ QaX.
Import QbmQ Qak QaJ QaF QcN.
Import Qcqv QbkS QbkT QEE QcfR Qb1J Qa1H Qa1I QaS QdK Qaw QbP QQ QG Qab Qa2 Qah QZ.
Import QcC1 QahB Qci Qe7 Qbu.
Definition Yd5M name(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=name)|_=>false end.
Theorem YlQf {F}(start s t:state 64 F)p name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
prefix_target(Yd5M name)[strlit "si"]p=Some(witness_binding name) ->
arena_check YdqW(before_mark(Yd5M name)p)=true ->
call_global_check(strlit "ssz_offs")(preserves_key(strlit "ssz_offs")6)(before_mark(Yd5M name)p)=true ->
mapped start ->reached QG.entry_call start p s ->Ya s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
Ycwf(w2n si+off+16)scratch(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice P Credit Safe M At Si Fits Low(Floor & Sc)E.
destruct(YgP _ _ _ _ P _ _ _ _ _ At E)as(b & last & Path & R & Slots & Body).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Gl).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(prefix:=before_mark(Yd5M name)p)in *.
pose proof(Yp8 _(Ytr _)_(decoder_heap_sound _)prefix Credit s pre _ Ms Floor Cut Logic.I)as Bound.
pose proof(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)prefix Safe s pre _(proj1 Ms)Cut)as CC.
pose proof(f_equal snd Gl)as G;change(globals pre=globals b)in G.
destruct(YkOA start b last name off si scratch ret Choice M R
ltac:(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Si)Fits Low ltac:(split;rewrite <-G;[exact Bound|rewrite CC;exact Sc])Body)as(n & Cell & Small).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(z & Out & Keep);rewrite E in Out;injection Out as <-.
exists n;split;[rewrite(f_equal fst Keep:memory t=memory last);exact Cell|exact Small].
Qed.
End QcUP.
