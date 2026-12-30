From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0032 ProofBatch0031 ProofBatch0033 ProofBatch0023 ProofBatch0028 ProofBatch0017 ProofBatch0025 ProofBatch0021.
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
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QaXA.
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
Import Qmj Qee Qa0.
Definition Yexw(src:exp 64):prog 64:=
Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 160)))
(Seq(discard "memcpy"[increment(strlit "dst")(n2w 1);src;panLang.Const(n2w 32)])(panLang.Return(panLang.Const(n2w 33)))).
Theorem YfPO {F} (s t:state 64 F)dst src ret:
code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
evaluate(Yexw src,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\YdA s t(w2n dst)33.
Proof.
intros C Dst Room Run;unfold Yexw in Run;
destruct(Y9I _ _ _ _ _ _ Run)as(u & Lead & Tail).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Tail)as(v & Copy & Ret)end.
destruct(YDQ(Var Local(strlit "dst"))_ s u dst(w2n dst)1 Dst ltac:(lia)Lead)as(Loc & _ & Frame).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Loc;exact Dst).
assert(Offset:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
pose proof(Qee.copy_call_range u v(increment(strlit "dst")(n2w 1))src(panLang.Const(n2w 32)) (dst+n2w 1)%w 32(eq_trans(evaluate_code_invariant _ _ _ _ Lead)C)
(Ybc _ _ _ _ Du)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Offset;lia)Copy)as Bytes.
destruct(Yly v t(panLang.Const(n2w 33)) (n2w 33)ret eq_refl Ret)as[-> ->];split;[reflexivity|].
intros a Away;change(memory v a=memory s a);rewrite Bytes by(rewrite Offset;lia);apply Frame;lia.
Qed.
Theorem YiAH {F} (s t:state 64 F)dst ret:
Ya s(strlit "child")(n2w 0) ->Ya s(strlit "dst")dst ->
evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 1) /\YdA s t(w2n dst)1.
Proof.
intros Child Dst Run;cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y3u s t g p q ret eq_refl Run)as(w & G & Out)end.
rewrite(YcGa _ _ _ _ Child G)in Out;cbn[bool_decide negb]in Out.
change(evaluate(Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 128)))(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in Out.
destruct(Y9I _ _ _ _ _ _ Out)as(u & Store & Done).
destruct(YDQ(Var Local(strlit "dst"))_ s u dst(w2n dst)1 Dst ltac:(lia)Store)as(_ & _ & Frame).
destruct(Yly u t(panLang.Const(n2w 1)) (n2w 1)ret eq_refl Done)as[-> ->];split;[reflexivity|exact Frame].
Qed.
End QaXA.

Module QaZC.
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
Import Qmj Qee Qa0.
Import Q1f QaXA Qna Qm0 Qol.
Theorem Ylcv {F} (s t:state 64 F)child tag len dst ret:code s=Yi ->
Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->
evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(Y6q child tag len) /\YdA s t(w2n dst)(w2n(Y6q child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(Yhsz s t child tag len ret C Child Tag Len Run)|].
unfold Y6q;destruct(bool_decide(child=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(YiAH s t dst ret Child Dst Run)).
- cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y3u s t g p q _ eq_refl Run)as(w1 & G1 & R1)end.
rewrite(YcGa _ _ _ _ Child G1),Z in R1;cbn[negb]in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y3u s t g p q _ eq_refl R1)as(w2 & G2 & R2)end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(YfkU s _ child 0 tag w2 Child Tag0 G2)in R2.
unfold Ycym;destruct(bool_decide(tag=n2w 0))eqn:Hash;cbn[negb]in R2.
+ exact(proj2(YfPO s t dst(panLang.Load One(increment(strlit "child")(n2w 24)))ret C Dst Room R2)).
+ destruct Small as[Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(Ydl p q _ _ _(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)R2)as(mid & Guard & Rest)end.
apply YMq in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in * end.
assert(Ch:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(Yhm _ _ _ Read)as(got & ->);pose proof(YbGP saved _ child 16 len got Ch Len Read)as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in *;
destruct(Y3u entry _ g p q _ eq_refl Choice)as(w & G & Out)end.
assert(Keys:Ya entry(strlit "rl")len /\Ya entry(strlit "dst")dst).
{ unfold entry,saved,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn[eval]in G;rewrite(proj1 Keys)in G;cbn[ValWord asm.word_cmp]in G;rewrite Inline in G;injection G as <-.
lazymatch type of Out with context[evaluate(Seq ?p(panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p(panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last))in Out;
destruct(YaB p _ _ _ _ eq_refl Out)as(z & Copy & Ret)end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len))))by(rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32)in Inline.
pose proof(Qee.copy_call_range entry z(Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl"))dst(w2n len)
C(proj2 Keys)L ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Range.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval z _)as[rv|];[|discriminate];destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate].
exact Range.
Qed.
End QaZC.

Module QaZD.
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
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Q1f Qna.
Import QaYv QaXA.
Definition Ygf3:=DecCall(strlit "h")One(strlit "node_hash_cached")[Var Local(strlit "child")]
(Yexw(Var Local(strlit "h"))).
Theorem YjnY {F} (s t:state 64 F)child dst hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
memory s(child+n2w 16)%w=panSem.Word(n2w n) ->memaddrs s(child+n2w 16)%w ->n+136<dimword 64 ->
evaluate(Ygf3,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\forall frame,(w2n hp+32<=w2n Yy ->YxZ frame st pad hp) ->~cells frame(child+n2w 24)%w ->
Yh8(cells frame)(YnM(w2n dst)33) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Ch Dst Room Cell Dom Size Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & fin & A & L & Hash & Write & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(Yh guestFn_node_hash_cached,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(a & [= <-] & Arg & ->).
lazymatch type of Hash with evaluate(_,?st)=_=>set(entry:=st)in Hash end.
assert(Len:eval entry(Yle 16)=Some(ValWord(n2w n))).
{ unfold Yle;cbn[eval];rewrite(Ybc entry _ _(n2w 16)Arg).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
pose proof(evaluate_code_invariant _ _ _ _ Hash)as Cz.
destruct(YhTe entry z child hp st pad n v Map Hp Fit St Pad As Ap Rs Rp Arg Len Size Hash)as(h & -> & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(out:=st)in Write end.
assert(D:Ya out(strlit "dst")dst)by(unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dst).
destruct(YfPO out fin dst(Var Local(strlit "h"))ret(eq_trans Cz(proj1 Map))D Room Write)as(-> & Area).
split;[reflexivity|];intros frame Perm Sep Apart Own;exact(YaHj out fin _ _ Area frame Apart(Keep frame Perm Sep Own)).
Qed.
End QaZD.

Module QawD.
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
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Definition YX5(child tag len:word 64):=child<>n2w 0 /\tag<>n2w 0 /\(len<+n2w 32)%w=false.
Definition YaUT {F} (s:state 64 F) (child len:word 64)frame:=
exists hp st pad,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
memaddrs s(child+n2w 16)%w /\w2n len+136<dimword 64 /\(w2n hp+32<=w2n Yy ->YxZ frame st pad hp) /\~cells frame(child+n2w 24)%w.
Theorem YkBf {F} (s t:state 64 F)child tag len dst ret:
mapped s ->Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
w2n dst+33<=dimword 64 ->evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(Y6q child tag len) /\forall frame,
Yh8(cells frame)(YnM(w2n dst)(w2n(Y6q child tag len))) ->
(YX5 child tag len ->YaUT s child len frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Child Dst Tag Len Room Run;pose proof(proj1 Map)as C.
split;[exact(Yhsz s t child tag len ret C Child Tag Len Run)|].
intros frame Apart Writable Own;destruct(classical_dec(child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true))as[Simple|Hard].
{ apply(YaHj s t _ _(proj2(Ylcv s t child tag len dst ret C Child Dst Tag Len Simple Room Run))frame Apart Own). }
assert(Z:bool_decide(child=n2w 0)=false)by(destruct(bool_decide(child=n2w 0))eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(T:bool_decide(tag=n2w 0)=false)by(destruct(bool_decide(tag=n2w 0))eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(Long:(len<+n2w 32)%w=false)by(destruct((len<+n2w 32)%w)eqn:B;[tauto|reflexivity]).
destruct(Writable ltac:(unfold YX5;tauto))as(hp & st & pad & Hp & Fit & St & Pad & As & Ap & Rs & Rp & Dom & Size & Perm & Sep).
unfold Y6q,Ycym in Apart;rewrite Z,T,Long in Apart.
cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y3u s t g p q _ eq_refl Run)as(w1 & G1 & R1)end.
rewrite(YcGa _ _ _ _ Child G1),Z in R1;cbn[negb]in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y3u s t g p q _ eq_refl R1)as(w2 & G2 & R2)end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(YfkU s _ child 0 tag w2 Child Tag0 G2),T in R2;cbn[negb]in R2.
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(Ydl p q _ _ _(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)R2)as(mid & Guard & Rest)end.
apply YMq in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in * end.
assert(Ch:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(Yhm _ _ _ Read)as(got & ->);pose proof(YbGP saved _ child 16 len got Ch Len Read)as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in *;
destruct(Y3u entry _ g p q _ eq_refl Choice)as(w & G & Out)end.
assert(Keys:Ya entry(strlit "rl")len /\Ya entry(strlit "dst")dst /\Ya entry(strlit "child")child).
{ unfold entry,saved,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(W & DstE & ChildE).
cbn[eval]in G;rewrite W in G;cbn[ValWord asm.word_cmp]in G;rewrite Long in G;injection G as <-.
change(evaluate(Ygf3,entry)=(Some(panSem.Return ret),last))in Out.
assert(Cell:memory entry(child+n2w 16)%w=panSem.Word(n2w(w2n len)))by(rewrite n2w_w2n;exact Len).
exact(proj2(YjnY entry last child dst hp st pad(w2n len)ret Map Hp Fit St Pad As Ap Rs Rp
ChildE DstE Room Cell Dom Size Out)frame Perm Sep Apart Own).
Qed.
End QawD.

Module QaBe.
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
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Definition Yai1 {F} (s:state 64 F)child:=theWord(memory s child).
Definition child_length {F} (s:state 64 F)child:=theWord(memory s(child+n2w 16)%w).
Definition Y8N {F} (s:state 64 F)child:=Y6q child(Yai1 s child)(child_length s child).
Lemma Yann(v:word_lab 64):v=panSem.Word(theWord v).
Proof. destruct v;reflexivity. Qed.

Theorem YgP3 {F} (s t:state 64 F)key child_expr dst_expr tail child dst:
mapped s ->eval s child_expr=Some(ValWord child) ->eval s dst_expr=Some(ValWord dst) ->w2n dst+33<=dimword 64 ->
evaluate(DecCall key One(strlit "node_write_ref")[child_expr;dst_expr]tail,s)=(None,t) ->
exists mid last,evaluate(tail,mid)=(None,last) /\t=YcP s last key /\
locals mid=locals s |+ (key,ValWord(Y8N s child)) /\mapped mid /\
(Y7 s ->Y7 mid) /\
forall frame,Yh8(cells frame)(YnM(w2n dst)(w2n(Y8N s child))) ->
(YX5 child(Yai1 s child)(child_length s child) ->YaUT s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory mid).
Proof.
intros M Ch Out Room E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & fin & A & L & Call & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite Ch,Out in A;injection A as <-;rewrite(proj1 M)in L.
assert(Fn:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)))by(vm_compute;reflexivity).
assert(Safe:Y7 s ->Y7 z).
{ intro H;exact(Ydej(strlit "node_write_ref")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z v M H Call). }
destruct(YaLH _ _ _ _ _ _ _ _ _ _ Fn L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "child")child /\Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct(YkBf entry z child(Yai1 s child)(child_length s child)dst v M(proj1 Keys)(proj2 Keys)
(Yann _) (Yann _)Room Call)as(-> & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,fin end.
split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(YP _ entry z _ Call M)|split;[exact Safe|exact Keep]]]]].
Qed.
End QaBe.

Module Qa3N.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Definition YdkB:=match YaYY with DecCall _ _ _(child::_)_=>child|_=>panLang.Const(n2w 0)end.
Definition Yhy6:=match YaYY with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Theorem YhPh {F} (s t:state 64 F)child buf off i:
mapped s ->Ya s(strlit "buf")buf ->Ya s YLv(n2w off) ->Ya s(strlit "j")(n2w i) ->
eval s YdkB=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->
evaluate(YaYY,s)=(None,t) ->
let width:=w2n(Y8N s child)in
Ya t YLv(n2w(off+width)) /\Ya t(strlit "j")(n2w(i+1)) /\(Y7 s ->Y7 t) /\
forall frame,Yh8(cells frame)(YnM(w2n buf+off)width) ->
(YX5 child(Yai1 s child)(child_length s child) ->YaUT s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O J Ch Room E width.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(YgP3 s t(strlit "w4")YdkB YbrA Yhy6
child(buf+n2w off)%w M Ch(YcNk s buf off B O)ltac:(rewrite Pos;lia)E)
as(mid & last & Body & -> & L & _ & Safe & Keep).
destruct(Ya3 _ _ _ _ Body)as(adv & Update & Inc).
assert(Keys:Ya mid YLv(n2w off) /\Ya mid(strlit "w4")(n2w width) /\Ya mid(strlit "j")(n2w i)).
{ unfold Ya,width,YLv;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
destruct Keys as(Om & W & Jm);pose proof(offset_add mid adv _ off width Om W Update)as New.
destruct(YcU _ _ _ _ Update)as(v & _ & ->).
lazymatch type of Inc with evaluate(?p,?st)=_=>set(cur:=st)in *;assert(Ju:Ya cur(strlit "j")(n2w i))
by(unfold cur,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Jm);
pose proof(Yor(strlit "j")p 1 eq_refl cur _ Ju)as Adv;
rewrite Inc in Adv;cbn[Yuo]in Adv;rewrite word_add_n2w in Adv end.
destruct(YcU _ _ _ _ Inc)as(v2 & _ & ->).
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact New]|].
split;[apply YcI;[discriminate|exact Adv]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qa3N.

Module QaS.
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
Import Qaoo.
Definition YaG(low:N)(gs:fmap varname(v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\low<=w2n hp<=w2n Yy.
Lemma Ytr low gs k v:YaZF Global k=true ->YaG low gs ->YaG low(gs |+ (k,v)).
Proof.
intros Safe(hp & H & B);exists hp;split;[|exact B];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma YazF {F} low:@YtB(YaG low)F YK9.
Proof.
intros f OK vs pc ls sh L s t value M(hp & Hp & Below & Upper)E;apply bool_decide_spec in OK;subst f.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(n & _ & Arg & ->).
destruct(YdK(set_locals ls s)t n value(proj1 M)Arg E)as(p & G & Room & Fit & _ & _ & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in G;rewrite Hp in G;injection G as <-.
exists(Yaa hp n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
Qed.
Lemma YaHI {F} low:@YtB(YaG low)F Yeth.
Proof. exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)YcQd YK9(YazF low)). Qed.
Definition Yaul {F} (s:state 64 F)floor st pad:=YaG floor(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad).
Example reference_preserves_workspaces key:In key[strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 16)YaYY=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Example reference_step_checked:arena_check Yeth YaYY=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkBg {F} (s t:state 64 F)floor st pad:mapped s ->Yaul s floor st pad ->
evaluate(YaYY,s)=(None,t) ->Yaul t floor st pad.
Proof.
intros M(H & S & P)E;split.
- exact(Yp8 _(Ytr floor)_(YaHI floor)YaYY reference_step_checked s t None M H E Logic.I).
- assert(G:forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by
(intros key InK;exact(YbD _ _(Ybw _ 16)_(reference_preserves_workspaces key InK)s t None(proj1 M)E)).
split;rewrite G by(cbn;auto);assumption.
Qed.
End QaS.

Module Qa43.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Definition YcJN {F} frame floor st pad node buf(offset:N->N) :=
forall(s:state 64 F)i,i<16 ->mapped s ->Y7 s ->Yaul s floor st pad ->holds frame(memory s) ->
Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->
exists child,eval s YdkB=Some(ValWord child) /\
offset(i+1)=offset i+w2n(Y8N s child) /\w2n buf+offset i+33<=dimword 64 /\
Yh8(cells frame)(YnM(w2n buf+offset i)(w2n(Y8N s child))) /\
(YX5 child(Yai1 s child)(child_length s child) ->YaUT s child(child_length s child)frame).

Theorem YhAj {F} (s t:state 64 F)frame floor st pad node buf offset i:
@YcJN F frame floor st pad node buf offset ->mapped s ->Y7 s ->Yaul s floor st pad ->holds frame(memory s) ->i<=16 ->
Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->
Ya s YLv(n2w(offset i)) ->evaluate(Yc4S,s)=(None,t) ->
Ya t YLv(n2w(offset 16)) /\Y7 t /\Yaul t floor st pad /\holds frame(memory t).
Proof.
remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Layout M Arena Work Own Bound N B J O Run;change(evaluate(While write_guard YaYY,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold write_guard,named;cbn[eval];rewrite J;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(YaYY,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Ywh YaYY eq_refl _ _ _ Step)as Exit;destruct r;contradiction || discriminate Run. }
destruct(Layout(dec_clock s)i Small M Arena Work Own N B J)as(child & Ch & Eq & Room & Apart & Perm).
destruct(YhPh(dec_clock s)u child buf(offset i)i M B O J Ch Room Step)as(Ou & Ju & Au & Keep).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")YaYY eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybl(strlit "buf")YaYY eq_refl _ _ _ Step Logic.I);exact B).
rewrite <-Eq in Ou;exact(IH(16-(i+1))ltac:(lia)u t(i+1)eq_refl Layout(YP _ _ _ _ Step M)
(Au Arena) (YkBg(dec_clock s)u floor st pad M Work Step) (Keep frame Apart Perm Own)ltac:(lia)Nu Bu Ju Ou Run).
- apply N.ltb_ge in Active;assert(i=16)by lia;subst i;injection Run as <-;auto 5.
Qed.
End Qa43.

Module Qtq.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Definition slot_address(node:word 64)i:=(node+n2w(32+i*8))%w.
Lemma YhPm {F} (s:state 64 F)node i child:
Ya s(strlit "node")node ->Ya s(strlit "j")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s YdkB=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn[eval];rewrite A.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Definition Ya0f(child tag len:N->word 64)i:=w2n(Y6q(child i)(tag i)(len i)).
Fixpoint Yalr(width:N->N)(base:N)(k:nat):N:=match k with
|O=>base|S j=>Yalr width base j+width(N.of_nat j)end.
Definition Yaff width base i:=Yalr width base(N.to_nat i).
Lemma Yeev width base i:Yaff width base(i+1)=Yaff width base i+width i.
Proof. unfold Yaff;rewrite N.add_1_r,N2Nat.inj_succ;cbn[Yalr];rewrite N2Nat.id;reflexivity. Qed.

Definition Yboh frame node(child tag len:N->word 64):=forall m,holds frame m ->forall i,i<16 ->
m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i))).
Lemma Ygp5 {F} (s:state 64 F)frame node child tag len i:
Yboh frame node child tag len ->holds frame(memory s) ->i<16 ->
Y8N s(child i)=Y6q(child i)(tag i)(len i).
Proof.
intros R Own Small;destruct(R _ Own i Small)as(_ & Read).
unfold Y8N,Y6q;destruct(bool_decide(child i=n2w 0))eqn:Empty;[reflexivity|].
assert(NZ:child i<>n2w 0)by(intro E;rewrite E in Empty;discriminate).
destruct(Read NZ)as(Tag & Len);unfold Yai1;rewrite Tag;cbn[theWord].
unfold Ycym;destruct(bool_decide(tag i=n2w 0))eqn:Hash;[reflexivity|].
assert(T:tag i<>n2w 0)by(intro E;rewrite E in Hash;discriminate).
unfold child_length;rewrite(Len T);reflexivity.
Qed.
End Qtq.

Module QaEr.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Definition Yaa2 frame(buf:word64):=forall a,cells frame a ->w2n a+8<=w2n buf \/w2n Yy<=w2n a.
Theorem YhO7 {F} frame floor st pad node buf base child tag len:
let width:=Ya0f child tag len in let offset:=Yaff width base in
w2n buf<=floor ->floor<=w2n Yy ->Yaa2 frame buf ->
(forall i,i<16 ->w2n buf+offset i+width i<=floor) ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
Yboh frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
@YcJN F frame floor st pad node buf offset.
Proof.
intros width offset Buf Floor Away Room Table Reads As Ap Rs Rp St Pad Hash s i Small Map Arena
((hp & Hp & Above & High) & StG & PadG)Own Node B J.
pose proof(Ygp5 s frame node child tag len i Reads Own Small)as Eq.
destruct(Reads _ Own i Small)as(Pointer & Fields).
exists(child i);split;[apply(YhPm s node i _ Node J);[rewrite(proj2 Map);apply Table;exact Small|exact Pointer]|].
assert(W:w2n(Y8N s(child i))=width i)by(rewrite Eq;reflexivity).
assert(R:=Room i Small).
split;[rewrite W;apply Yeev|split;[change(w2n Yy)with 2952790016 in Floor;change(dimword 64)with 18446744073709551616;lia|split]].
- rewrite W;intros a Live Over;specialize(Away a Live);unfold YnM in Over;lia.
- intros(N & T & Long);destruct(Fields N)as(Tag & Len).
assert(Tg:Yai1 s(child i)=tag i)by(unfold Yai1;rewrite Tag;reflexivity).
rewrite Tg in T;assert(Ln:child_length s(child i)=len i)by(unfold child_length;rewrite(Len T);reflexivity).
rewrite Ln in Long;destruct(Hash i Small(conj N(conj T Long)))as(D & Size & Sep).
exists hp,st,pad;rewrite Ln;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:try solve[intros a Live Over;specialize(Away a Live);unfold YnM in Over;lia].
Qed.
End QaEr.

Module Qdia.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import Qio Ql6 Qm0 Qo1 QbN Qkk QnR Qmg QaJ Qfx Qdz.
Definition YdFY:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma YjD8 {F} (s:state 64 F)node i child:
Ya s(strlit "node")node ->Ya s(strlit "i")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s YdFY=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn[eval];rewrite A.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Lemma YjD9 {F} (s t:state 64 F)i n child:code s=Yi ->
Ya s(strlit "i")(n2w i) ->Ya s YxJ(n2w n) ->
eval s YdFY=Some(ValWord child) ->evaluate(Ych7,s)=(None,t) ->
Ya t(strlit "i")(n2w(i+1)) /\Ya t YxJ(n2w(n+w2n(Y8N s child))).
Proof.
intros C Id Len Child E;destruct(Yhj _ _ _ _ _ _ _ E)
as(vs & b & ls & rt & val & z & u & A & L & Call & Run & ->).
change(extra.OPT_MMAP(eval s)[YdFY]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite Child in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "node_ref_len")=Some([(strlit "child",One)],(Yh guestFn_node_ref_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(YdY _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Key & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st)in Call end.
pose proof(Ygn6 start z child(Yai1 s child)(child_length s child)val C Key(Yann _)(Yann _)Call)as Ret.
change(val=ValWord(Y8N s child))in Ret;rewrite Ret in Run.
set(k:=w2n(Y8N s child));assert(W:n2w k=Y8N s child)by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ypm _ _ _ _ Run)as(mid & Update & Inc).
assert(P:Ya entry YxJ(n2w n) /\Ya entry(strlit "rl2")(n2w k) /\Ya entry(strlit "i")(n2w i)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite W;auto. }
destruct P as(Nn & Mm & Ii);pose proof(YdLq entry mid _ n k Nn Mm Update)as Sum.
assert(Im:Ya mid(strlit "i")(n2w i)).
{ unfold Ya;lazymatch type of Update with evaluate(?p,_)=_=>rewrite(Ybl(strlit "i")p eq_refl _ _ _ Update I)end;exact Ii. }
split.
- apply YcI;[discriminate|].
lazymatch type of Inc with evaluate(?p,_)=_=>pose proof(Yor(strlit "i")p 1 eq_refl mid _ Im)as Adv end;rewrite Inc in Adv;cbn[Yuo]in Adv;rewrite word_add_n2w in Adv;exact Adv.
- apply YcI;[discriminate|].
unfold Ya;lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(Ybl YxJ p eq_refl _ _ _ Inc I)end;exact Sum.
Qed.
End Qdia.

Module QbbE.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qdia Qm0 Qo1.
Theorem YiEc {F} (s t:state 64 F)frame node child tag len base i:
let width:=Ya0f child tag len in let offset:=Yaff width base in
Yboh frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->
Ya s(strlit "i")(n2w i) ->Ya s YxJ(n2w(offset i)) ->
evaluate(YcLk,s)=(None,t) ->Ya t YxJ(n2w(offset 16)).
Proof.
intros width offset Reads Domain;remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel M Own Bound Node Id P Run;change(evaluate(While scan_guard Ych7,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s scan_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold scan_guard,named;cbn[eval];rewrite Id;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(Ych7,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Ywh Ych7 eq_refl _ _ _ Step)as Exit;destruct r;contradiction || discriminate Run. }
pose proof(Ygp5(dec_clock s)frame node child tag len i Reads Own Small)as Eq.
destruct(Reads _ Own i Small)as(Ptr & _).
assert(Ch:eval(dec_clock s)YdFY=Some(ValWord(child i))).
{ apply(YjD8(dec_clock s)node i _ Node Id);[change(memaddrs s(slot_address node i));rewrite(proj2 M);apply Domain;exact Small|exact Ptr]. }
destruct(YjD9(dec_clock s)u i(offset i) (child i)(proj1 M)Id P Ch Step)as[Iu Pu].
rewrite Eq in Pu;change(Ya u YxJ(n2w(offset i+width i)))in Pu.
assert(O:offset(i+1)=offset i+width i)by apply Yeev;rewrite <-O in Pu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")Ych7 eq_refl _ _ _ Step Logic.I);exact Node).
assert(Read:@Y1L F Ych7).
{ apply(Ycq6(reader_env scan_readers)(YaAf scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. }
pose proof(f_equal fst(Read(dec_clock s)u None(proj1 M)Step))as Mem.
change(memory u=memory s)in Mem.
exact(IH(16-(i+1))ltac:(lia)u t(i+1)eq_refl(YP _ _ _ _ Step M)ltac:(rewrite Mem;exact Own)ltac:(lia)Nu Iu Pu Run).
- apply N.ltb_ge in Active;assert(i=16)by lia;subst i;injection Run as <-;exact P.
Qed.
End QbbE.

Module QabE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import Qb7V QLM.






Import QkM QBh.


Lemma YacU {F} (a b:state 64 F): globals a=globals b -> Y7 a -> Y7 b.
Proof.
intros G(hp & fp & sp & P & O);exists hp,fp,sp;split;[unfold YaL in *;rewrite <-G;exact P|exact O].
Qed.
End QabE.

Module QaXB.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Definition YdkE:=Dec(strlit "j")One(panLang.Const(n2w 0))
(Seq Yc4S(Yeqg(strlit "w5")(Yle 160)(Yle 168))).


Definition YaFV(node value vlen a:word64):=
In a[(node+n2w 160)%w;(node+n2w 168)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value).
Theorem YhO9 {F} (s t:state 64 F)frame floor st pad node buf offset value vlen vf:
@YcJN F frame floor st pad node buf offset ->
mapped s ->Y7 s ->Yaul s floor st pad ->holds frame(memory s) ->
Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s YLv(n2w(offset 0)) ->
eval s(Yle 160)=Some(ValWord value) ->eval s(Yle 168)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall m,holds frame m ->forall a,YaFV node value vlen a ->m a=memory s a) ->
Yaa2 frame buf ->w2n buf+offset 16+Yqo vlen vf<=w2n Yy ->
w2n vlen+9<dimword 64 ->evaluate(YdkE,s)=(None,t) ->
Ya t YLv(n2w(offset 16+Yqo vlen vf)) /\Y7 t /\Yaul t floor st pad /\holds frame(memory t).
Proof.
intros Layout M A W Own Node B O V L First Sources Outside Room Size Run.
destruct(YdH _ _ _ _ _ _ Run)as(x & fin & [= <-] & Body & ->).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s)in *.
destruct(Ypm _ _ _ _ Body)as(u & Loop & Last).
assert(K:Ya start(strlit "node")node /\Ya start(strlit "buf")buf /\Ya start(strlit "j")(n2w 0) /\Ya start YLv(n2w(offset 0))).
{ unfold start,Ya,YLv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Bu & J & Off).
destruct(YhAj start u frame floor st pad node buf offset 0 Layout M A W Own ltac:(lia)Nd Bu J Off Loop)as(End & Au & Wu & Ou).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")Yc4S eq_refl start u None Loop Logic.I);exact Nd).
assert(Bu':Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybl(strlit "buf")Yc4S eq_refl start u None Loop Logic.I);exact Bu).
pose proof(evaluate_invariants _ _ _ _ Loop)as(D & _ & Endian & _).
assert(Fld:forall i,In i[160;168] ->eval u(Yle i)=eval s(Yle i)).
{ intros i Inp;apply(Y1k s u node _ Node Nu D);apply(Sources _ Ou);left;destruct Inp as[<-|[<-|[]]];cbn;auto. }
assert(Fir:Yp9 u value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s u _ _ _ D Endian);[apply(Sources _ Ou);right;auto|exact First]. }
assert(R:w2n buf+offset 16+128<dimword 64)by(change(w2n Yy)with 2952790016 in Room;change(dimword 64)with 18446744073709551616;lia).
destruct(YfSL u fin(strlit "w5")(Yle 160)(Yle 168)buf _ _ _ _ ltac:(discriminate) (YP _ _ _ _ Loop M)Bu' End(eq_trans(Fld 160 ltac:(cbn;auto))V) (eq_trans(Fld 168 ltac:(cbn;auto))L)Fir R Size Last)as(Final & G & Range).
split;[apply YcI;[discriminate|exact Final]|].
split;[apply(YacU u fin(eq_sym G)Au)|split].
- change(Yaul fin floor st pad);unfold Yaul;rewrite G;exact Wu.
- apply(holds_local frame(memory u) (memory fin));[intros a Live;apply Range;specialize(Outside a Live);lia|exact Ou].
Qed.
End QaXB.

Module QaUi.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Definition YbbU(node:word64) (child tag:N->word64)a:=
exists i,i<16 /\ (a=slot_address node i \/
(child i<>n2w 0 /\ (a=child i \/(tag i<>n2w 0 /\a=(child i+n2w 16)%w)))).
Definition Yfxb node child tag value vlen a:=
YbbU node child tag a \/YaFV node value vlen a \/w2n Yy<=w2n a.
Definition Ya86(m:YxR) (node:word64)(child tag:N->word64)(value vlen:word64):heap_assertion.
Proof.
refine {|cells:=Yfxb node child tag value vlen;
holds:=fun other=>forall a,Yfxb node child tag value vlen a ->other a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Lemma YdUr m node child tag len value vlen:
(forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i)))) ->
Yboh(Ya86 m node child tag value vlen)node child tag len.
Proof.
intros Table other Holds i Small;destruct(Table i Small)as(Slot & Child).
assert(Keep:forall a,(a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w)) ->other a=m a).
{ intros a Here;apply Holds;left;exists i;auto. }
split;[rewrite Keep by auto;exact Slot|intros Present;destruct(Child Present)as(T & L);split].
- rewrite Keep by auto;exact T.
- intros Tagged;rewrite Keep by auto 6;apply L;exact Tagged.
Qed.
Lemma YdUq m node child tag value vlen hp:
(forall a,YbbU node child tag a \/YaFV node value vlen a ->w2n a+8<=w2n hp) ->
Yaa2(Ya86 m node child tag value vlen)hp.
Proof. intros Before a[Meta|[Source|High]];[left;apply Before;auto|left;apply Before;auto|right;exact High]. Qed.
End QaUi.

Module Qcpv.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Theorem YhOR {F} (s t:state 64 F)frame floor st pad node buf payload offset value vlen vf ret:
@YcJN F frame floor st pad node buf offset ->offset 0=Yj4 payload ->
mapped s ->Y7 s ->Yaul s floor st pad ->holds frame(memory s) ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "buf")buf ->
Ya s(strlit "hl")(n2w(Yj4 payload)) ->Ya s(strlit "payload")payload ->
eval s(Yle 160)=Some(ValWord value) ->eval s(Yle 168)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall m,holds frame m ->forall a,YaFV node value vlen a ->m a=memory s a) ->
Yaa2 frame buf ->w2n buf+Yj4 payload<=w2n Yy ->
w2n buf+offset 16+Yqo vlen vf<=w2n Yy ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\
memory t(node+n2w 16)%w=panSem.Word(n2w(offset 16+Yqo vlen vf)) /\holds frame(memory t).
Proof.
intros Layout Zero Map Arena Work Own Node Kind Buf Hl Pay Ptr Len First Sources Outside HeaderRoom Room Size C8 C16 E.
assert(R:w2n buf+128<dimword 64)by(change(w2n Yy)with 2952790016 in HeaderRoom;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydl YbYZ _ s t ret(fun a b v R=>Ywh YbYZ eq_refl a b(Some(panSem.Return v))R)E)as(u & Header & Rest).
destruct(Yetj s u buf payload(proj1 Map)Buf Pay ltac:(lia)Header)as(L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in *;
destruct(Ydl p _ entry fin ret(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)Body)as(mid & Choose & Publish)end.
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "buf")buf /\Ya entry YLv(n2w(offset 0))).
{ unfold entry,Ya,YLv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Zero;auto. }
destruct Keys as(N & K & B & Off).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame(memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header)as(D & _ & Byte & _).
assert(Same:forall a,YaFV node value vlen a ->memory entry a=memory s a)by(exact(Sources _ Owned)).
assert(Fld:forall i,In i[160;168] ->eval entry(Yle i)=eval s(Yle i)).
{ intros i I;apply(Y1k s entry node i Node N D);apply Same;left;destruct I as[<-|[<-|[]]];cbn;auto. }
assert(Fir:Yp9 entry value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s entry _ _ _ D Byte);[apply Same;right;auto|exact First]. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(YdkE,entry)=(None,mid))in Choose.
assert(WorkE:Yaul entry floor st pad)by(unfold Yaul;change(globals entry)with(globals u);rewrite G;exact Work).
destruct(YhO9 entry mid frame floor st pad node buf offset value vlen vf Layout
(YP _ _ _ _ Header Map)(YacU s entry(eq_sym G)Arena)WorkE Owned N B Off
(eq_trans(Fld 160 ltac:(cbn;auto))Ptr)(eq_trans(Fld 168 ltac:(cbn;auto))Len)Fir
ltac:(intros m OK a Src;rewrite(Same a Src);apply(Sources _ OK _ Src))Outside Room Size Choose)as(Written & _ & _ & Kept).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")YdkE eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybl(strlit "buf")YdkE eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YeT9 mid fin node buf _ ret NM BM Written Publish)as(-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame(memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qcpv.

Module QcfC.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.

Theorem YfXN {F} (s t:state 64 F)hp fp sp payload st pad ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "hl")(n2w(Yj4 payload)) ->Ya s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(YaVo,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=locals s |+ (strlit "buf",ValWord hp) /\
mapped entry /\Y7 entry /\Yaul entry floor st pad /\floor<=w2n Yy /\
memory entry=memory s /\be entry=be s.
Proof.
intros Map P Ord St Pad Hl Pay PS E bytes floor.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s Ya4f=Some(ValWord(n2w bytes))).
{ unfold Ya4f;cbn[eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(Yj4 payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Map)in L.
destruct(YAB _ _ _ _(dec_clock s)z hp fp sp _(proj1 Map)P Ord L Alloc)as(-> & Space & Pz & Oz & Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_ & _ & BE & _).
pose proof(YP _ _ _ _ Alloc Map)as Mz.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(m & [= <-] & Key & ->).
destruct(YdK(set_locals ls(dec_clock s))z(n2w bytes)_(proj1 Map)Key Alloc)as(p & Gp & _ & Limit & V & _ & G).
injection V as <-.
assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YaOo payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|split]]]].
- exists(Qae.Yaa hp(n2w bytes)),fp,sp;split;assumption.
- assert(W:Yaul entry floor st pad).
{ unfold Yaul;change(globals entry)with(globals z);rewrite G;cbn[set_locals dec_clock globals].
split;[exists(Qae.Yaa hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|unfold floor;lia]|rewrite !FLOOKUP_UPDATE;auto]. }
split;[exact W|split;[unfold floor;lia|split;assumption]].
Qed.
End QcfC.

Module Qcpw.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Lemma Yg8j width base k:Yalr width base k=base+Yalr width 0 k.
Proof. induction k;cbn[Yalr];lia. Qed.
Lemma YleU width base j k:(j<=k)%nat ->
Yalr width base j<=Yalr width base k.
Proof. intros H;induction H;[lia|cbn[Yalr];lia]. Qed.
Theorem YjEj width base buf floor:
w2n(buf:word64)+base+Yaff width 0 16<=floor ->
forall i,i<16 ->w2n buf+Yaff width base i+width i<=floor.
Proof.
intros Room i Small;
replace(w2n buf+Yaff width base i+width i)with(w2n buf+Yaff width base(i+1))by(rewrite Yeev;lia).
unfold Yaff in *;rewrite Yg8j.
assert(N.to_nat(i+1)<=N.to_nat 16)%nat by lia.
pose proof(YleU width 0 _ _ H);lia.
Qed.
End Qcpw.

Module QcfD.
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
Import Qb76 Qa6o Qm0 QbL Qaeb QnR QfI.
Theorem YexS {F} (s t:state 64 F)payload ret:
mapped s ->Ya s(strlit "payload")payload ->evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(YaVo,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(Yj4 payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(w & [= <-] & Arg & ->).
assert(Pure:@Y1L F(Yh guestFn_rlp_list_header_len)).
{ apply(YRz(arithmetic_function 4) (YsA 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YcPH(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YP _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]];auto.
Qed.
End QcfD.

Module QcBF.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.

Import Qcpv QcfC Qcpw.
Theorem YhA0 {F} (s t:state 64 F)frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=Ya0f child tag len in let sz:=Yaff width 0 16 in
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->
Ya s(strlit "hl")(n2w(Yj4 payload)) ->Ya s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->w2n payload=sz+Yqo vlen vf ->
eval s(Yle 160)=Some(ValWord value) ->eval s(Yle 168)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall m,holds frame m ->forall a,YaFV node value vlen a ->m a=memory s a) ->
Yaa2 frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
Yboh frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(YaVo,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Hl Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(YfXN s t hp fp sp payload st pad ret M P Ord StG Pg Hl Pay Size Run)as
(entry & fin & Body & Out & Loc & Me & Ae & Work & Limit & Mem & Byte).
set(hw:=Yj4 payload);set(offset:=Yaff width hw).
assert(E0:offset 0=hw)by reflexivity.
assert(E16:offset 16=hw+sz)by(unfold offset,sz,Yaff;apply Yg8j).
assert(K:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "buf")hp /\Ya entry(strlit "hl")(n2w hw) /\Ya entry(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 6. }
destruct K as(N & K & B & H & PayE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(Yle i)=eval s(Yle i)).
{ intro;apply(Y1k s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Yp9 entry value vlen vf)by(apply(Y5x s entry _ _ _ D Byte);[rewrite Mem;reflexivity|exact First]).
set(floor:=w2n hp+bytes).
assert(Layout:@YcJN F frame floor st pad node hp offset).
{ apply(YhO7 frame floor st pad node hp hw child tag len);try assumption.
- unfold floor;lia.
- apply YjEj;change(w2n hp+hw+sz<=floor);unfold floor,bytes,hw;lia. }
assert(OutSize:offset 16+Yqo vlen vf=bytes)by(unfold bytes;rewrite E16;unfold hw;lia).
destruct(YhOR entry fin frame floor st pad node hp payload offset value vlen vf ret Layout E0 Me Ae Work
ltac:(rewrite Mem;exact Own)N K B H PayE(eq_trans(Field 160)V)(eq_trans(Field 168)L)Fir
ltac:(rewrite Mem;exact Sources)Outside ltac:(unfold bytes in *;lia)ltac:(rewrite <-N.add_assoc,OutSize;exact Limit)Len C8 C16 Body)as(-> & C & Sz & Fr).
rewrite OutSize in Sz;rewrite Out;auto 7.
Qed.
End QcBF.

Module QcSW.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.

Import Qcpv QcfC Qcpw.
Import QcfD QcBF Qa6o.
Theorem YjEb {F} (s t:state 64 F)frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=Ya0f child tag len in let sz:=Yaff width 0 16 in
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->
Ya s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->w2n payload=sz+Yqo vlen vf ->
eval s(Yle 160)=Some(ValWord value) ->eval s(Yle 168)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall m,holds frame m ->forall a,YaFV node value vlen a ->m a=memory s a) ->
Yaa2 frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
Yboh frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(YexS s t payload ret M Pay Run)as(entry & fin & Body & Out & Loc & Me & G & Mem & BE).
assert(K:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "hl")(n2w(Yj4 payload)) /\Ya entry(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct K as(N & KindE & H & PayE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(Yle i)=eval s(Yle i)).
{ intro;apply(Y1k s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Yp9 entry value vlen vf)by(apply(Y5x s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
rewrite Out;apply(YhA0 entry fin frame node hp fp sp payload st pad child tag len value vlen vf ret);
try assumption;try solve[unfold YaL;rewrite G;exact P|rewrite G;assumption|rewrite Mem;assumption].
- exact(eq_trans(Field 160)V).
- exact(eq_trans(Field 168)L).
Qed.
End QcSW.

Module QcSX.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import Qio Ql6 QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import QbbE QaCY Qo1 Qm0.
Theorem YhPw {F} (s t:state 64 F)n value len first:
code s=Yi ->Ya s YxJ(n2w n) ->eval s Yfhe=Some(ValWord value) ->
eval s Yfhh=Some(ValWord len) ->Yp9 s value len first ->evaluate(Yfhb,s)=(None,t) ->
Ya t YxJ(n2w(n+Yqo len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(Yhj _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & val & z & fin & A & L & Call & Update & ->).
cbn[extra.OPT_MMAP]in A;rewrite Ptr,Len in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_value_encoded_len,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt)))in L.
rewrite Code in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ D L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "p")value /\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:Ya4l entry(strlit "p")len first).
{ unfold Ya4l,Yp9 in *;destruct((n2w 0<+len)%w);[cbn[eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(YfU7 entry z len first val Code(proj2 Keys)First Call)as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st)in Update end.
assert(K:Ya resumed YxJ(n2w n) /\Ya resumed(strlit "vl2")(n2w(Yqo len first))).
{ unfold resumed,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply YcI;[discriminate|exact(YdLq _ _ _ _ _(proj1 K)(proj2 K)Update)].
Qed.

Theorem Yfxc {F} (s t:state 64 F)frame node child tag len value vlen vf base:
let width:=Ya0f child tag len in
Yboh frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s YxJ(n2w base) ->
eval s Yfhe=Some(ValWord value) ->eval s Yfhh=Some(ValWord vlen) ->Yp9 s value vlen vf ->
evaluate(Y9S,s)=(None,t) ->
Ya t YxJ(n2w(Yaff width base 16+Yqo vlen vf)).
Proof.
intros width Reads Dom M Own Node P Ptr Len First E;destruct(YdH _ _ _ _ _ _ E)as(x & z & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(Ypm _ _ _ _ Body)as(u & Loop & Last).
assert(K:Ya start(strlit "node")node /\Ya start(strlit "i")(n2w 0) /\Ya start YxJ(n2w base)).
{ unfold start,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Id & Pay).
pose proof(YiEc start u frame node child tag len base 0 Reads Dom M Own ltac:(lia)Nd Id Pay Loop)as Sum.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")YcLk eq_refl start u None Loop Logic.I);exact Nd).
pose proof(f_equal fst(Yg1O start u None(proj1 M)Loop))as Mem;change(memory u=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Loop)as(D & _ & Endian & _).
assert(Fld:forall i,eval u(Yle i)=eval s(Yle i)).
{ intro;apply(Y1k s u node _ Node Nu D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Yp9 u value vlen vf)by(apply(Y5x s u _ _ _ D Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact First]).
apply YcI;[discriminate|exact(YhPw u z _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))
Sum(eq_trans(Fld 160)Ptr)(eq_trans(Fld 168)Len)Fir Last)].
Qed.
End QcSX.

Module QbbF.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.

Import Qcpv QcfC Qcpw.
Import QcfD QcBF Qa6o.
Import QcSW QaHh QcSX Qnm Qo1 QfI Qm0.
Lemma Yfxp {F} (s t:state 64 F):code s=Yi ->evaluate(Y9S,s)=(None,t) ->Yx t=Yx s.
Proof.
intros C Run;destruct(YdH _ _ _ _ _ _ Run)as(x & z & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(Ya3 _ _ _ _ Body)as(u & Loop & V).
assert(Read:@Y1L F Yfhb)by(apply(YRz(arithmetic_function 6)(YsA 6));vm_compute;reflexivity).
exact(eq_trans(Read u z None(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)V)(Yg1O entry u None C Loop)).
Qed.
Theorem Yett {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:
let width:=Ya0f child tag len in let sz:=Yaff width 0 16 in
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->
sz+Yqo vlen vf+9<dimword 64 ->
eval s(Yle 160)=Some(ValWord value) ->eval s(Yle 168)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall m,holds frame m ->forall a,YaFV node value vlen a ->m a=memory s a) ->
Yaa2 frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
Yboh frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let count:=sz+Yqo vlen vf in let bytes:=Yj4(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\holds frame(memory t).
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run count bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay & v & Rp0 & B & ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf & w & Rc & D0 & ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen & last & Rl & E & ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YLS 2 Yaag)(Seq(YLS 3 Y9S)Yaxr),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 2 Yaag)eq_refl a b(Some(panSem.Return v))R)E)as(mid & Ext & Later).
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 3) /\Ya entry YxJ(n2w 0)).
{ unfold entry,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne & Ke & Pe).
rewrite evaluate_eqn in Ext;cbn[YLS evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as <-.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 3 Y9S)eq_refl a b(Some(panSem.Return v))R)Later)as(mid & Scan & Header).
rewrite evaluate_eqn in Scan;cbn[YLS evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(Y9S,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yle i)=eval s(Yle i))by(intro;apply(Y1k s entry node i Node Ne);reflexivity).
pose proof(Yfxc entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(Yfxp entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D & _ & BE & _).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")Y9S eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybl(strlit "k")Y9S eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yle i)=eval s(Yle i))by(intro;apply(Y1k s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Yp9 mid value vlen vf)by(apply(Y5x s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YjEb mid last frame node hp fp sp(n2w count)st pad child tag len value vlen vf ret
(YP _ _ _ _ Scan M)ltac:(unfold YaL;rewrite G;exact Ptrs)Ord ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg)
Nm Km Measured ltac:(rewrite C;exact Small)C(eq_trans(Fm 160)V)(eq_trans(Fm 168)L)Fir
ltac:(rewrite Mem;exact Sources)Outside ltac:(rewrite Mem;exact Own)Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Header)as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
Qed.
End QbbF.

Module QcSY.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Definition Yest:=match Yd9q with Seq _(If _ _ p)=>p|_=>panLang.Skip end.
Example actual_extension_ref:Yest=DecCall(strlit "w3")One(strlit "node_write_ref")
[Yle 48;YbrA](Ydhb(strlit "w3")).
Proof. reflexivity. Qed.
Theorem YiHQ {F} (s t:state 64 F)child buf off:
mapped s ->Ya s(strlit "buf")buf ->Ya s YLv(n2w off) ->eval s(Yle 48)=Some(ValWord child) ->
w2n buf+off+33<=dimword 64 ->evaluate(Yest,s)=(None,t) ->
let width:=w2n(Y8N s child)in
Ya t YLv(n2w(off+width)) /\(Y7 s ->Y7 t) /\
forall frame,Yh8(cells frame)(YnM(w2n buf+off)width) ->
(YX5 child(Yai1 s child)(child_length s child) ->YaUT s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O Child Room E width;rewrite actual_extension_ref in E.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(YgP3 s t(strlit "w3") (Yle 48)YbrA(Ydhb(strlit "w3"))
child(buf+n2w off)%w M Child(YcNk s buf off B O)ltac:(rewrite Pos;lia)E)
as(mid & last & Update & -> & L & _ & Safe & Keep).
assert(Keys:Ya mid YLv(n2w off) /\Ya mid(strlit "w3")(n2w width)).
{ unfold Ya,width,YLv;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
pose proof(offset_add mid last _ off width(proj1 Keys)(proj2 Keys)Update)as New.
destruct(YcU _ _ _ _ Update)as(v & _ & ->).
split;[apply YcI;[discriminate|exact New]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End QcSY.

Module Qb77.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio.
Import QcSY QabE.
Lemma YfPK {F} (s t:state 64 F)child len frame:
globals t=globals s ->memaddrs t=memaddrs s ->YaUT s child len frame ->YaUT t child len frame.
Proof. intros G D;unfold YaUT;rewrite G,D;auto. Qed.
Theorem YiHI {F} (s t:state 64 F)frame node buf off compact clen cf child tag len:
mapped s ->Y7 s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->
Ya s(strlit "buf")buf ->Ya s YLv(n2w off) ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Yp9 s compact clen cf ->
eval s(Yle 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
let start:=w2n buf+off in let ks:=Yqo clen cf in let rs:=w2n(Y6q child tag len)in
start+ks+128<dimword 64 ->w2n clen+9<dimword 64 ->Yaa2 frame buf ->
start+ks+rs<=w2n Yy ->(YX5 child tag len ->YaUT s child len frame) ->
holds frame(memory s) ->evaluate(Ybu2,s)=(None,t) ->
Ya t YLv(n2w(off+ks+rs)) /\Y7 t /\holds frame(memory t).
Proof.
intros Map Arena Node Kind Buf Off Compact Length CFirst Ptr Saved start ks rs Room CS Away Fit Perm Own Run.
assert(KAt:w2n(buf+n2w off)%w=start)by(unfold start;apply Yq;lia).
destruct(YeqL s t(strlit "w")YbrA(Var Local(strlit "cbuf")) (Var Local(strlit "clen"))
Yd9q(buf+n2w off)%w compact clen cf Map(YcNk _ _ _ Buf Off)Compact Length
CFirst ltac:(rewrite KAt;lia)CS Run)as(st & last & Tail & -> & G & L & Ms & Endian & Frame).
change(YdA s st(w2n(buf+n2w off)%w)ks)in Frame;rewrite KAt in Frame.
destruct(Ya3 _ _ _ _ Tail)as(mid & Adv & Choice).
assert(Old:Ya st YLv(n2w off))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:Ya st(strlit "w")(n2w ks))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid(strlit "w")off ks Old Emit Adv)as New.
destruct(YcU _ _ _ _ Adv)as(v & _ & ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid)in * end.
assert(Keys:Ya current(strlit "k")(n2w 2) /\Ya current(strlit "buf")buf /\Ya current(strlit "node")node).
{ unfold current,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as(K & B & N).
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite K in Choice.
change(evaluate(Yest,current)=(None,last))in Choice.
assert(D:memaddrs current=memaddrs s)by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Kept:holds frame(memory current)).
{ apply(holds_local frame(memory s)(memory current));[intros a Live;apply Frame;specialize(Away a Live);unfold start in *;lia|exact Own]. }
destruct(Saved _ Kept)as(ChildEq & Tag & Len).
assert(Field:eval current(Yle 48)=eval s(Yle 48))by(exact(Y1k s current node 48 Node N D ChildEq)).
assert(Tg:Yai1 current child=tag)by(unfold Yai1;rewrite Tag;reflexivity).
assert(Ln:child_length current child=len)by(unfold child_length;rewrite Len;reflexivity).
assert(W:w2n(Y8N current child)=rs)by(unfold Y8N;rewrite Tg,Ln;reflexivity).
destruct(YiHQ current last child buf(off+ks)Ms B New(eq_trans Field Ptr)ltac:(unfold start in Room;lia)Choice)as(Cursor & Safe & FrameEnd).
rewrite W in Cursor,FrameEnd;rewrite Tg,Ln in FrameEnd.
split;[apply YcI;[discriminate|exact Cursor]|split].
- apply Safe;apply(YacU s current(eq_sym G)Arena).
- apply FrameEnd;[intros a Live Over;specialize(Away a Live);unfold YnM in Over;unfold start in Fit;lia|intros Need;apply(YfPK s current _ _ _ G D(Perm Need))|exact Kept].
Qed.
End Qb77.

Module QcfE.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.

Import QcfD QcfC Qa6o.
Theorem YjEi {F} (s t:state 64 F)hp fp sp payload st pad ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=(locals s |+ (strlit "hl",ValWord(n2w(Yj4 payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry /\Y7 entry /\Yaul entry floor st pad /\floor<=w2n Yy /\
memory entry=memory s /\be entry=be s.
Proof.
intros M P Ord St Pad Pay Small Run.
destruct(YexS s t payload ret M Pay Run)as(u & last & Fill & Out & Loc & Mu & G & Mem & BE).
assert(K:Ya u(strlit "hl")(n2w(Yj4 payload)) /\Ya u(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct(YfXN u last hp fp sp payload st pad ret Mu ltac:(unfold YaL;rewrite G;exact P)Ord
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad) (proj1 K)(proj2 K)Small Fill)as
(entry & fin & Body & Out2 & L & M2 & A & W & Hi & Mem2 & BE2).
exists entry,fin;rewrite Out,Out2,L,Loc;split;[exact Body|split;[reflexivity|split;[reflexivity|split;[exact M2|split;[exact A|split;[exact W|split;[exact Hi|split;congruence]]]]]]].
Qed.
End QcfE.

Module QcfF.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio.
Import QcSY QabE.
Theorem Yj1f {F} (s:state 64 F)frame buf floor st pad child len:
mapped s ->Yaul s floor st pad ->w2n buf<=floor ->Yaa2 frame buf ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
ordinaryDomain(child+n2w 16)%w ->w2n len+136<dimword 64 ->~cells frame(child+n2w 24)%w ->YaUT s child len frame.
Proof.
intros Map((hp & Hp & Above & High) & St & Pad)Buf Away Al Ap Rs Rp DS DP D Size Sep.
exists hp,st,pad;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:intros a Live Over;specialize(Away a Live);unfold YnM in Over;lia.
Qed.
End QcfF.

Module QcfG.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Import Qb77.
Theorem YiHu {F} (s t:state 64 F)frame node buf payload compact clen cf child tag len ret:
mapped s ->Y7 s ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->
Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(Yj4 payload)) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n buf) ->
eval s(Yle 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
Yaa2 frame buf ->(YX5 child tag len ->YaUT s child len frame) ->
let hw:=Yj4 payload in let ks:=Yqo clen cf in let rs:=w2n(Y6q child tag len)in
w2n buf+hw+ks+rs<=w2n Yy ->w2n clen+9<dimword 64 ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+rs)) /\holds frame(memory t).
Proof.
intros Map Arena Own Node Kind Buf Hl Pay Comp Cl First Low Ptr Sources Outside Perm hw ks rs Fit Size C8 C16 E.
assert(R:w2n buf+hw+ks+128<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydl YbYZ _ s t ret(fun a b v R=>Ywh YbYZ eq_refl a b(Some(panSem.Return v))R)E)as(u & Header & Rest).
destruct(Yetj s u buf payload(proj1 Map)Buf Pay ltac:(unfold hw in R;lia)Header)as(L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in *;
destruct(Ydl p _ entry fin ret(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)Body)as(mid & Choose & Publish)end.
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "buf")buf /\Ya entry YLv(n2w hw) /\Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya,YLv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as(N & K & B & Off & C & Clen).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame(memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);unfold hw in Fit;lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header)as(D & _ & Byte & _).
destruct(Sources _ Owned)as(Field & _).
assert(Fir:Yp9 entry compact clen cf).
{ destruct((n2w 0<+clen)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s entry _ _ _ D Byte);[apply HF;left;apply Low;reflexivity|exact First]. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(Ybu2,entry)=(None,mid))in Choose.
destruct(YiHI entry mid frame node buf hw compact clen cf child tag len(YP _ _ _ _ Header Map)
(YacU s entry(eq_sym G)Arena)N K B Off C Clen Fir
(eq_trans(Y1k s entry node 48 Node N D Field)Ptr)
ltac:(intros m H;rewrite Field;exact(Sources m H))R Size Outside Fit
ltac:(intros Need;exact(YfPK s entry _ _ _ G D(Perm Need)))Owned Choose)as(Written & _ & Kept).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")Ybu2 eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybl(strlit "buf")Ybu2 eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YeT9 mid fin node buf _ ret NM BM Written Publish)as(-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame(memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End QcfG.

Module QcSZ.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Import Qb77.
Import QcfE QcfF QcfG Qa6o.
Theorem YjEc {F} (s t:state 64 F)frame node hp fp sp st pad payload compact clen cf child tag len ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(Yle 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
Yaa2 frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(YX5 child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) ->
w2n payload=Yqo clen cf+w2n(Y6q child tag len) ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Kind Pay C Cl First Low Ptr Sources Out As Ap Rs Rp St Pad Digest Sum Size CS C8 C16 E bytes.
destruct(YjEi s t hp fp sp payload st pad ret M P Ord StG Pg Pay Size E)as
(entry & fin & Body & MemOut & Loc & Me & A & Work & Limit & Mem & BE).
assert(K:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "buf")hp /\
Ya entry(strlit "hl")(n2w(Yj4 payload)) /\Ya entry(strlit "payload")payload /\Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as(N & KindE & B & H & PayE & Ce & ClE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:eval entry(Yle 48)=eval s(Yle 48))by(apply(Y1k s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:Yp9 entry compact clen cf)by(apply(Y5x s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(Perm:YX5 child tag len ->YaUT entry child len frame).
{ intro Need;destruct(Digest Need)as(Dom & Room & Sep);apply(Yj1f entry frame hp(w2n hp+bytes)st pad child len);try assumption;lia. }
destruct(YiHu entry fin frame node hp payload compact clen cf child tag len ret Me A ltac:(rewrite Mem;exact Own)
N KindE B H PayE Ce ClE Fir Low(eq_trans Field Ptr)ltac:(rewrite Mem;exact Sources)Out Perm ltac:(lia)CS C8 C16 Body)
as(-> & Cache & Count & Keep).
assert(Eq:Yj4 payload+Yqo clen cf+w2n(Y6q child tag len)=bytes)by(unfold bytes;lia).
rewrite Eq in Count;rewrite MemOut;auto 6.
Qed.
End QcSZ.

Module QcS0.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import Qio Ql6 Qm0 QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qnm Qo1.
Theorem YfWO {F} (s t:state 64 F)n child:code s=Yi ->Ya s YxJ(n2w n) ->
eval s(Yle 48)=Some(ValWord child) ->evaluate(Yaag,s)=(None,t) ->
Ya t YxJ(n2w(n+w2n(Y8N s child))) /\Yx t=Yx s.
Proof.
intros C Len Child E;split.
- destruct(Yhj _ _ _ _ _ _ _ E)
as(vs & b & ls & rt & val & z & u & A & L & Call & Run & ->).
change(extra.OPT_MMAP(eval s)[Yle 48]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite Child in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "node_ref_len")=Some([(strlit "child",One)],(Yh guestFn_node_ref_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(YdY _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Key & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st)in Call end.
pose proof(Ygn6 start z child(Yai1 s child)(child_length s child)val C Key(Yann _)(Yann _)Call)as Ret.
change(val=ValWord(Y8N s child))in Ret;rewrite Ret in Run.
set(k:=w2n(Y8N s child));assert(W:n2w k=Y8N s child)by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(P:Ya entry YxJ(n2w n) /\Ya entry(strlit "rl")(n2w k)).
{ unfold entry,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W;auto. }
apply YcI;[discriminate|exact(YdLq entry u _ n k(proj1 P)(proj2 P)Run)].
- apply(Ycq6(reader_env scan_readers)(YaAf scan_readers ltac:(vm_compute;reflexivity))Yaag ltac:(vm_compute;reflexivity)s t None C E).
Qed.
End QcS0.

Module QbkP.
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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Import Qb77.
Import QcfE QcfF QcfG Qa6o.
Import QcSZ QcS0 QaHh Qnm Qo1 Qm0.
Theorem Yety {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Yqo clen cf)) ->
memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->
Yp9 s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(Yle 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
Yaa2 frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(YX5 child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) ->
let count:=Yqo clen cf+w2n(Y6q child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue & last & Rl & E & ->).
assert(Vp:pay=ValWord(n2w(Yqo clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 40(n2w(Yqo clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YLS 2 Yaag)(Seq(YLS 3 Y9S)Yaxr),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 2 Yaag)eq_refl a b(Some(panSem.Return v))R)E)as(mid & Ext & Later).
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Yqo clen cf)) /\
Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne & K & Pa & Co & Cl).
rewrite evaluate_eqn in Ext;cbn[YLS evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(Yaag,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yle 48)=eval s(Yle 48))by(apply(Y1k s entry node 48 Node Ne);reflexivity).
destruct(YfWO entry mid(Yqo clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured & Data).
destruct(Sources _ Own)as(_ & Tg & Le0).
assert(W:Y8N entry child=Y6q child tag len)by(unfold Y8N,Yai1,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0 & _ & BE & _).
assert(Keep:forall key w,Ya entry key w ->framed key Yaag=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybl key Yaag Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 3 Y9S)eq_refl a b(Some(panSem.Return v))R)Later)as(after & Skip & Header).
rewrite evaluate_eqn in Skip;cbn[YLS evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Field:eval mid(Yle 48)=eval s(Yle 48))by(apply(Y1k s mid node _ Node Nm D0);rewrite Mem;reflexivity).
assert(Fir:Yp9 mid compact clen cf)by(apply(Y5x s mid _ _ _ D0 BE);[rewrite Mem;reflexivity|exact First]).
pose proof(YjEc mid last frame node hp fp sp st pad(n2w count)compact clen cf child tag len ret
(YP _ _ _ _ Ext M)ltac:(unfold YaL;rewrite G;exact P)Ord ltac:(rewrite Mem;exact Own)
ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg)Nm Km Measured
(Keep _ _ Co eq_refl)(Keep _ _ Cl eq_refl)Fir Low(eq_trans Field Ptr)
ltac:(rewrite Mem;exact Sources)Out As Ap Rs Rpad St Pad Digest C ltac:(rewrite C;exact Small)CS C8 C16 Header)as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
Qed.
End QbkP.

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

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Import QaUi QbbF QaF1 Qaqg QlP Qn6 QhB Qe5.
Import QbkP.
Definition Yavx(node child a:word64):=In a[(node+n2w 48)%w;child;(child+n2w 16)%w].
Definition YbPc(m:YxR)(node child:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>Yavx node child a \/w2n Yy<=w2n a;
holds:=fun m'=>forall a,Yavx node child a \/w2n Yy<=w2n a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition YcQl {F} (s:state 64 F)fr node:=
exists hp fp sp st pad compact clen cf child tag len,
let frame:=YbPc(memory s)node child in
YaL s hp fp sp /\YbK hp fp sp /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
memory s node=panSem.Word(n2w 2) /\memory s(fr+n2w 40)%w=panSem.Word(n2w(Yqo clen cf)) /\
memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
Yp9 s compact clen cf /\((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\
memory s(node+n2w 48)%w=panSem.Word child /\memaddrs s(node+n2w 48)%w /\
memory s child=panSem.Word tag /\memory s(child+n2w 16)%w=panSem.Word len /\
Yaa2 frame hp /\aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
Yh8(cells frame)(YnM(w2n st)200) /\Yh8(cells frame)(YnM(w2n pad)136) /\
(YX5 child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) /\
Yqo clen cf+w2n(Y6q child tag len)+9<dimword 64 /\w2n clen+9<dimword 64 /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w.
Theorem YiHC {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YcQl s fr node ->
evaluate(YGn,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_ & Low & Top & Links)Nd(hp & fp & scratch & st & pad & compact & clen & cf & child & tag & len &
P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside &
As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16)Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbGR L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr /\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbPc(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold Yavx;cbn;auto. }
destruct(Yety entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret
Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)
Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run)as(_ & _ & _ & _ & Saved).
intros a InA;apply Saved;right;pose proof(YeIR _ _ _ Links a InA);change(w2n Yy)with scratchStart;lia.
Qed.
End QaTz.
