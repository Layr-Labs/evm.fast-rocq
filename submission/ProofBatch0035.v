From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0032 ProofBatch0031 ProofBatch0033 ProofBatch0034 ProofBatch0023 ProofBatch0028 ProofBatch0017 ProofBatch0025.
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
From Galette.HOL.src Require combin.
From Galette.HOL.src.list.src Require list.

Module Qb78.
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
Import QaCY QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qfe QhD ProtectedGlobal.
Import Qa1E Qa2H QcSV QoA.
Example begin_stores_global key:call_global_check key(preserves_key key 0)YaTs=true.
Proof. reflexivity. Qed.
Theorem YhOQ {F} (s t:state 64 F)ret:code s=Yi ->eval s YaFD=Some(ValWord(n2w 3)) ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Code Tag E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag & u & Read & A & ->).
change(eval s YaFD=Some tag)in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry(strlit "k")(n2w 3))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body eval]in Run;rewrite K in Run;change(evaluate(YaTs,entry)=(Some(panSem.Return ret),last))in Run ||
(change(evaluate(panLang.Skip,entry))with(None,entry)in Run;change(evaluate(YaTs,entry)=(Some(panSem.Return ret),last))in Run).
change(globals last=globals entry);apply fmap_eq_flookup;intro key.
exact(YbD key _(Ybw _ 0)YaTs(begin_stores_global key)entry last _ Code Run).
Qed.
Example begin_keeps_workspace key:In key(map strlit["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->
call_global_check key(preserves_key key 16)(Yh guestFn__node_rlp_begin)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem YhJo {F} (s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
forall key,In key(map strlit["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E key H;exact(YbD key _(Ybw _ 16)_(begin_keeps_workspace key H)s t _ C E). Qed.
End Qb78.

Module QaCZ.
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
Import QaCY QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q QoA.
Import Qa2H Qa6r QaF1.
Import Qee QaJA QawD Qmj QaL Qa1F QaTz Qb78 Qm1 Qpt.
Definition YbGw {F} (s:state 64 F) (node hp st pad:word64):=exists child tag len,
let frame:=YbPc(memory s)node child in
memory s node=panSem.Word(n2w 2) /\w2n node+56<=w2n hp /\memory s(node+n2w 48)%w=panSem.Word child /\memaddrs s(node+n2w 48)%w /\
memory s child=panSem.Word tag /\memory s(child+n2w 16)%w=panSem.Word len /\
(forall a,Yavx node child a ->w2n a+8<=w2n hp) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
Yh8(cells frame)(YnM(w2n st)200) /\Yh8(cells frame)(YnM(w2n pad)136) /\
(YX5 child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w.
Lemma YeYm child tag len:w2n(Y6q child tag len)<=33.
Proof.
unfold Y6q,Ycym;destruct(bool_decide(child=n2w 0));[vm_compute;discriminate|].
destruct(bool_decide(tag=n2w 0));[reflexivity|];destruct((len<+n2w 32)%w)eqn:Small;[|reflexivity].
rewrite word_lo_w2n in Small;apply N.ltb_lt in Small;change(w2n len<32)in Small;lia.
Qed.
Theorem YhJl {F} (s t:state 64 F)fr node hp fp sp st pad ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YaFD=Some(ValWord(n2w 2)) ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->YbGw s node hp st pad ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YcQl t fr node.
Proof.
intros M P Ord StG Pg Fr Node Tag Low High(child & tag & len & Kind & Before & Ptr & Pd & ChildTag & Length & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16)Run.
destruct(YeAB s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_intror eq_refl)Run)as(next & Next & Adv & Fit).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp)by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n Yy ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;change(w2n Yy)with scratchStart in Lo;lia. }
destruct(YeAn s t fr node hp(n2w 2)0 ret M(proj1 P)Base Fr Node Tag(or_introl(conj eq_refl eq_refl)) (Apart(byte_align hp)ltac:(lia))Run)
as(clen & cf & Buf & Cl & Pay & Clsize & CF & Keep);rewrite N.add_0_r in Pay.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a H;apply Keep;[left;exact H|apply Apart;lia]).
assert(Saved:forall a,Yavx node child a ->memory t a=memory s a)by(intros a H;apply Old,Below;exact H).
assert(AT:Y7 t).
{ apply(YvL walk_helpers Ydej(Yh guestFn__node_rlp_begin)ltac:(vm_compute;reflexivity)s t(Some(panSem.Return ret))M);[exists hp,fp,sp;auto|exact Run|exact Logic.I]. }
destruct AT as(h2 & f2 & s2 & Pt & Ot);pose proof(proj1 Pt)as H;rewrite Next in H;injection H as <-.
pose proof(YhJo s t ret(proj1 M)Run)as G;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
exists next,f2,s2,st,pad,hp,clen,cf,child,tag,len;split;[exact Pt|split;[exact Ot|split;[rewrite G by(cbn;auto);exact StG|split;[rewrite G by(cbn;auto);exact Pg|]]]].
split;[rewrite Old by lia;exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[lia|]]]]]].
split;[rewrite Saved by(unfold Yavx;cbn;auto);exact Ptr|split;[rewrite D;exact Pd|split;[rewrite Saved by(unfold Yavx;cbn;auto);exact ChildTag|split;[rewrite Saved by(unfold Yavx;cbn;auto);exact Length|]]]].
split;[intros a[Meta|Hi];[left;specialize(Below a Meta);lia|right;exact Hi]|].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(YeYm child tag len);pose proof(YbSw clen cf);change heapEnd with 33806089704 in Clsize.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
Qed.
End QaCZ.

Module Qa7U.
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
Definition YbY2 {F} (s:state 64 F)fr node:=
exists hp fp sp st pad child tag len value vlen vf,
let frame:=Ya86(memory s)node child tag value vlen in
YaL s hp fp sp /\YbK hp fp sp /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
memory s node=panSem.Word(n2w 3) /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0) /\
Yaff(Ya0f child tag len)0 16+Yqo vlen vf+9<dimword 64 /\
memory s(node+n2w 160)%w=panSem.Word value /\memory s(node+n2w 168)%w=panSem.Word vlen /\
memaddrs s(node+n2w 160)%w /\memaddrs s(node+n2w 168)%w /\Yp9 s value vlen vf /\
(forall a,YbbU node child tag a \/YaFV node value vlen a ->w2n a+8<=w2n hp) /\
w2n vlen+9<dimword 64 /\~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(forall i,i<16 ->ordinaryDomain(slot_address node i)) /\
(forall i,i<16 ->memory s(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->memory s(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->memory s(child i+n2w 16)%w=panSem.Word(len i)))) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
Yh8(cells frame)(YnM(w2n st)200) /\Yh8(cells frame)(YnM(w2n pad)136) /\
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w).
Theorem YhO2 {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YbY2 s fr node ->
evaluate(YGn,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_ & Low & Top & Links)Nd(hp & fp & scratch & st & pad & child & tag & len & value & vlen & vf &
P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 &
Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash)Call.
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
set(frame:=Ya86(memory s)node child tag value vlen).
destruct(Yett entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(YdUq _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table
(YdUr _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run)as(_ & _ & _ & _ & Saved).
intros a InA;apply Saved;right;right;pose proof(YeIR _ _ _ Links a InA);change(w2n Yy)with scratchStart;lia.
Qed.
End Qa7U.

Module Qm2.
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
Import Qa7U QaCZ Qa1F Qb78 QoA.
Definition YmR(m:YxR)node i:=theWord(m(slot_address node i)).
Definition tag_at(m:YxR)node i:=theWord(m(YmR m node i)).
Definition length_at(m:YxR)node i:=theWord(m(YmR m node i+n2w 16)%w).
Lemma YgFl child tag len k:Yalr(Ya0f child tag len)0 k<=33*N.of_nat k.
Proof. induction k;[reflexivity|cbn[Yalr];rewrite Nat2N.inj_succ;assert(W:Ya0f child tag len(N.of_nat k)<=33)by apply YeYm;lia]. Qed.
Lemma YcQB {F} (s:state 64 F)value vlen:
((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) ->exists vf,Yp9 s value vlen vf.
Proof.
intros D;unfold Yp9;destruct((n2w 0<+vlen)%w)eqn:Pos;[|exists(n2w 0);reflexivity].
cbn[eval ValWord];unfold mem_load_byte;destruct(memory s(byte_align value));destruct(classical_dec _)as[Yes|No];[eexists;reflexivity|exfalso;apply No,D;reflexivity].
Qed.
Definition YazY {F} (s:state 64 F) (node hp st pad:word64):=
let m:=memory s in let child:=YmR m node in let tag:=tag_at m node in let len:=length_at m node in
let value:=theWord(m(node+n2w 160)%w)in let vlen:=theWord(m(node+n2w 168)%w)in
let frame:=Ya86 m node child tag value vlen in
m node=panSem.Word(n2w 3) /\memaddrs s(node+n2w 160)%w /\memaddrs s(node+n2w 168)%w /\
((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) /\w2n vlen<=heapEnd /\
(forall a,YbbU node child tag a \/YaFV node value vlen a ->w2n a+8<=w2n hp) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(forall i,i<16 ->ordinaryDomain(slot_address node i)) /\aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
Yh8(cells frame)(YnM(w2n st)200) /\Yh8(cells frame)(YnM(w2n pad)136) /\
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w).
Theorem YhOT {F} (s:state 64 F)fr node hp fp sp st pad:
YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->YazY s node hp st pad ->YbY2 s fr node.
Proof.
intros P O Sg Pg Pay;unfold YazY.
set(m:=memory s);set(child:=YmR m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash).
destruct(YcQB s value vlen D)as(vf & First).
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[exact Kind|split;[exact Pay|]]]]]].
pose proof(YgFl child tag len 16)as Ref;change(Yaff(Ya0f child tag len)0 16<=528)in Ref.
pose proof(YbSw vlen vf)as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64)with 18446744073709551616;lia|split;[apply Yann|split;[apply Yann|split;[exact DV|split;[exact DL|split;[exact First|split;[exact Below|]]]]]]].
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros;split;[apply Yann|intros;split;[apply Yann|intros;apply Yann]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qm2.

Module Qdib.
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
Import Qa7U QaCZ Qa1F Qb78 QoA.
Import Qm2.
Theorem YhO1 {F} (s t:state 64 F)fr node hp fp sp st pad:
YaL t hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals t)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals t)(strlit "keccak_pad")=Some(ValWord pad) ->
memory t(fr+n2w 40)%w=panSem.Word(n2w 0) ->memory t node=memory s node ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YazY s node hp st pad ->YbY2 t fr node.
Proof.
intros P O Sg Pg Pay Node Dom BE Same;unfold YazY.
set(m:=memory s);set(child:=YmR m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash).
destruct(YcQB s value vlen D)as(vf & First).
assert(Keep:forall a,YbbU node child tag a \/YaFV node value vlen a ->memory t a=m a)by(intros a H;exact(Same a(Below a H))).
assert(V:memory t(node+n2w 160)%w=panSem.Word value).
{ rewrite Keep by(right;left;cbn;auto);apply Yann. }
assert(L:memory t(node+n2w 168)%w=panSem.Word vlen).
{ rewrite Keep by(right;left;cbn;auto);apply Yann. }
assert(Fir:Yp9 t value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s t _ _ _ Dom BE);[apply Keep;right;right;auto|exact First]. }
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[rewrite Node;exact Kind|split;[exact Pay|]]]]]].
pose proof(YgFl child tag len 16)as Ref;change(Yaff(Ya0f child tag len)0 16<=528)in Ref.
pose proof(YbSw vlen vf)as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact V|split;[exact L|split;[rewrite Dom;exact DV|split;[rewrite Dom;exact DL|split;[exact Fir|split;[exact Below|]]]]]]].
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros i I;assert(K:forall a,a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w) ->memory t a=m a).
{ intros;apply Keep;left;exists i;auto. }
split;[rewrite K by auto;apply Yann|intros N;split;[rewrite K by auto;apply Yann|intros Tg;rewrite K by auto 6;apply Yann]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qdib.

Module Qbht.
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
Import Qa7U QaCZ Qa1F QoA.
Import Qm2.
Import Qdib Qb78.
Theorem YhJk {F} (s t:state 64 F)fr node hp fp sp st pad ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "fr")fr ->eval s YaFD=Some(ValWord(n2w 3)) ->w2n node+8<=w2n hp ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->YazY s node hp st pad ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbY2 t fr node.
Proof.
intros M P Ord St Pad Fr Tag Head Low High Input Run;destruct(Ygak s t fr ret Fr Tag Run)as(Pay & Away).
pose proof(YhOQ s t ret(proj1 M)Tag Run)as G.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below;apply Away;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;destruct Ord as(_ & Hi & _);lia. }
exact(YhO1 s t fr node hp fp sp st pad ltac:(unfold YaL;rewrite G;exact P)Ord ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)Pay(Old node Head)D BE Old Input).
Qed.
End Qbht.

Module QnY.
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
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Definition YN2 {F} (s:state 64 F)fr node:=YbY4 s fr node \/YcQl s fr node \/YbY2 s fr node.
Definition Y40 {F} (s:state 64 F)node hp:=
Yb2s s hp node \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
(YbGw s node hp st pad \/(w2n node+8<=w2n hp /\YazY s node hp st pad)).
Theorem YhJg {F} (s t:state 64 F)fr node hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Y40 s node hp ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YN2 t fr node.
Proof.
intros M P O Fr Node Low Room Input Run.
assert(Tag:forall kind,memory s node=panSem.Word kind ->eval s YaFD=Some(ValWord kind)).
{ intros kind H;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & _).
assert(V:v=ValWord kind)by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact H|exact Read]);exact(eq_trans Read(f_equal Some V)). }
destruct Input as[(value & vlen & vf & K & Before & Ptr & Len & Pd & Ld & First & Sep & Bound)|(st & pad & St & Pad & [Ext|[Below Branch]])].
- left;exact(YfuJ s t fr node hp fp sp value vlen vf ret M P O Fr Node(Tag _ K)K Before Low Room Ptr Len Pd Ld First Sep Bound Run).
- right;left;apply(YhJl s t fr node hp fp sp st pad ret M P O St Pad Fr Node);try assumption.
apply Tag;destruct Ext as(child & tag & len & K & _);exact K.
- right;right;exact(YhJk s t fr node hp fp sp st pad ret M P O St Pad Fr(Tag _(proj1 Branch))Below Low Room Branch Run).
Qed.
Theorem YhJf {F} (s t:state 64 F)fr_expr node_expr fr node hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->eval s fr_expr=Some(ValWord fr) ->eval s node_expr=Some(ValWord node) ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Y40 s node hp ->
evaluate(panLang.Call(Some(None,None))(strlit "_node_rlp_begin")[fr_expr;node_expr],s)=(None,t) ->YN2 t fr node.
Proof.
intros M P O Fr Node Low Room Input E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & z & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in A;rewrite Fr,Node in A;injection A as <-.
rewrite(proj1 M)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbUy L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr /\Ya entry(strlit "node")node)by(split;reflexivity).
exact(YhJg entry z fr node hp fp sp ret M P O(proj1 Keys)(proj2 Keys)Low Room Input Run).
Qed.
End QnY.

Module Qdic.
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
Import Qa7U QaCZ Qa1F Qb78 QoA.
Import Qm2.
Record same_branch_slots(m m':YxR)node:Prop:={
Ybyu:forall i,i<16 ->YmR m' node i=YmR m node i;
same_tag:forall i,i<16 ->YmR m node i<>n2w 0 ->tag_at m' node i=tag_at m node i;
Ybys:forall i,i<16 ->YmR m node i<>n2w 0 ->tag_at m node i<>n2w 0 ->length_at m' node i=length_at m node i
}.
Lemma Ykfg m m' node:
(forall a,YbbU node(YmR m node)(tag_at m node)a ->m' a=m a) ->same_branch_slots m m' node.
Proof.
intros Keep;assert(Ptr:forall i,i<16 ->YmR m' node i=YmR m node i).
{ intros i I;unfold YmR;rewrite Keep;[reflexivity|exists i;auto]. }
constructor;[exact Ptr| |].
- intros i I N;unfold tag_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 6].
- intros i I N T;unfold length_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 7].
Qed.
Lemma Yg0n m m' node:same_branch_slots m m' node ->forall a,
YbbU node(YmR m' node)(tag_at m' node)a <->YbbU node(YmR m node)(tag_at m node)a.
Proof.
intros[P T L]a;split;intros(i & I & [Slot|(N & [Self|(Tag & Cell)])]);exists i;split;try exact I;try(left;exact Slot).
- rewrite P in N,Self by exact I;auto.
- rewrite P in N,Cell by exact I;rewrite T in Tag by assumption;auto 6.
- rewrite P by exact I;auto.
- rewrite P by exact I;rewrite T by assumption;auto 6.
Qed.
Lemma YkX0 m m' node i:same_branch_slots m m' node ->i<16 ->
YX5(YmR m' node i)(tag_at m' node i)(length_at m' node i) ->
YX5(YmR m node i)(tag_at m node i)(length_at m node i) /\length_at m' node i=length_at m node i.
Proof.
intros[P T L]I(NZ & Tag & Long);rewrite P in NZ by exact I;rewrite T in Tag by assumption.
rewrite L in Long by assumption;split;[exact(conj NZ(conj Tag Long))|apply L;assumption].
Qed.
End Qdic.

Module Qdid.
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
Import Qa7U QaCZ Qa1F Qb78 QoA.
Import Qm2.
Import Qdic.
Theorem YhO4 {F} (s t:state 64 F)node hp next st pad:
YazY s node hp st pad ->memaddrs t=memaddrs s ->w2n hp<=w2n next ->memory t node=memory s node ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YazY t node next st pad.
Proof.
unfold YazY;set(m:=memory s);set(other:=memory t).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash)Dom Rise Tag Same.
assert(Keep:forall a,YbbU node(YmR m node)(tag_at m node)a \/YaFV node value vlen a ->other a=m a)by(intros a Src;apply Same,Below;exact Src).
assert(E160:other(node+n2w 160)%w=m(node+n2w 160)%w)by(apply Keep;right;left;cbn;auto).
assert(E168:other(node+n2w 168)%w=m(node+n2w 168)%w)by(apply Keep;right;left;cbn;auto).
rewrite E160,E168;fold value vlen;rewrite Dom;change(memory t node=memory s node)in Tag;change(other node=m node)in Tag;rewrite Tag.
assert(Slots:same_branch_slots m other node)by(apply Ykfg;intros a H;apply Keep;auto).
assert(H:forall a,cells(Ya86 other node(YmR other node)(tag_at other node)value vlen)a ->
cells(Ya86 m node(YmR m node)(tag_at m node)value vlen)a).
{ intros a[Meta|[V|High]];[left;exact(proj1(Yg0n m other node Slots a)Meta)|right;auto|right;auto]. }
split;[exact Kind|split;[exact DV|split;[exact DL|split;[exact D|split;[exact Bound|split]]]]].
- intros a[Meta|V];[pose proof(Below a(or_introl(proj1(Yg0n m other node Slots a)Meta)))|pose proof(Below a(or_intror V))];lia.
- split;[intros Live;apply C8,H,Live|split;[intros Live;apply C16,H,Live|split;[exact Table|]]].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[intros a A;apply St,H,A|split;[intros a A;apply Pad,H,A|]]]]]].
intros i I Need;destruct(YkX0 m other node i Slots I Need)as(Old & L).
rewrite(Ybyu _ _ _ Slots i I),L;destruct(Hash i I Old)as(Ptr & Safe & Sep);split;[exact Ptr|split;[exact Safe|intros A;apply Sep,H,A]].
Qed.
End Qdid.

Module Qp6.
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
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QnY Qdid.
Lemma YiHE {F} (s t:state 64 F)node hp st pad:YbGw s node hp st pad ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbGw t node hp st pad.
Proof.
intros(child & tag & len & K & Bounds & Ptr & Dom & Tag & Len & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16)D Same.
assert(Keep:forall a,Yavx node child a ->memory t a=memory s a)by(intros a H;apply Same,Below;exact H).
exists child,tag,len;rewrite Same by lia;split;[exact K|split;[exact Bounds|]].
split;[rewrite Keep by(unfold Yavx;cbn;auto);exact Ptr|split;[rewrite D;exact Dom|split;[rewrite Keep by(unfold Yavx;cbn;auto);exact Tag|split;[rewrite Keep by(unfold Yavx;cbn;auto);exact Len|]]]].
exact(conj Below(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad(conj Digest(conj C8 C16))))))))).
Qed.
Theorem Ybn0 {F} (s t:state 64 F)node hp:Y40 s node hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y40 t node hp.
Proof.
intros[Leaf|(st & pad & S & P & [Ext|[Lo Br]])]D BE G Same.
- left;exact(Yjrs s t hp node D BE Same Leaf).
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|left;exact(YiHE s t node hp st pad Ext D Same)]].
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|right;split;[exact Lo|exact(YhO4 s t node hp hp st pad Br D(N.le_refl _) (Same node Lo)Same)]]].
Qed.
End Qp6.

Module Qqm.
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
Import QbL QhP QaX Qt1.
Theorem Yg2F {F} (s t:state 64 F)hp fp sp pc ls rt value:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
lookup_code Yi(strlit "scratch_alloc")[ValWord(n2w 48)]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),t) ->
let q:=Ypx(n2w 48)sp in value=ValWord q /\YaL t hp fp q /\YbK hp fp q /\
w2n q+48<=w2n sp /\memory t=memory s /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros M P O L Run q;destruct(YdY _ _ _ _ _ _ _ _ YyY L)as(n & [= <-] & Arg & ->).
assert(A:Y7(set_locals ls(dec_clock s)))by(exists hp,fp,sp;exact(conj P O)).
destruct(YbyL(set_locals ls(dec_clock s))t(n2w 48)value A(proj1 M)Arg Run)as(hh & ff & ss & P2 & O2).
destruct(Yya(n2w 48) (set_locals ls(dec_clock s))t value(proj1 M)Arg Run)as(p & f & Sp & Fp & Above & Room & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in Sp;rewrite(proj2(proj2 P))in Sp;injection Sp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp;rewrite(proj1(proj2 P))in Fp;injection Fp as <-.
change(globals t=globals s |+ (strlit "scratch_ptr",ValWord q))in G.
assert(Pt:YaL t hp fp q).
{ unfold YaL;rewrite G,!FLOOKUP_UPDATE;destruct P as(H & Fp & Sp);auto. }
destruct P2 as(H & Fp & Sp);rewrite(proj1 Pt)in H;injection H as <-;rewrite(proj1(proj2 Pt))in Fp;injection Fp as <-;rewrite(proj2(proj2 Pt))in Sp;injection Sp as <-.
destruct O as(_ & _ & _ & Order & _);exact(conj eq_refl(conj Pt(conj O2(conj(Room Order)(conj Mem G))))).
Qed.
End Qqm.

Module Qqn.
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
Import combin.
Definition field_address key off:exp 64:=Op Add[Var Local key;panLang.Const off].
Inductive field_source:=field_literal(w:word64)|field_local(key:decname).
Definition YcQa f:exp 64:=match f with field_literal w=>panLang.Const w|field_local k=>Var Local k end.
Definition field_value {F} (s:state 64 F)f:=match f with field_literal w=>Some(ValWord w)|field_local k=>FLOOKUP(locals s)k end.
Fixpoint constructor_tail key(fs:list(word64*field_source)):prog 64:=
match fs with[]=>panLang.Return(Var Local key)|(off,f)::rest=>Seq(panLang.Store(field_address key off)(YcQa f))(constructor_tail key rest)end.
Fixpoint Yau0 {F} (s:state 64 F)base(fs:list(word64*field_source)) (addr:word64) (old:word_lab 64):option(word_lab 64):=
match fs with[]=>Some old|(off,f)::rest=>match field_value s f with
|Some(Val v)=>Yau0 s base rest addr(if decide(addr=(base+off)%w)then v else old)
|_=>None end end.
Lemma Yh8r {F} (s t:state 64 F)base fs addr old:locals s=locals t ->
Yau0 s base fs addr old=Yau0 t base fs addr old.
Proof. intros L;induction fs as[|[off f]rest IH]in old|-*;[reflexivity|].
cbn[Yau0];assert(E:field_value s f=field_value t f)by(destruct f;cbn[field_value];congruence).
rewrite E;destruct(field_value t f)as[[]|];auto. Qed.
Lemma YbEx {F} key fs(s t:state 64 F)base ret:
Ya s key base -> (forall off f,In(off,f)fs ->exists v,field_value s f=Some(Val v)) ->
evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->
forall a,Yau0 s base fs a(memory s a)=Some(memory t a).
Proof.
induction fs as[|[off f]rest IH]in s|-*;intros W Values Run a.
- cbn[constructor_tail]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite W in Run;destruct(_<=?_);[now injection Run as _ <-|discriminate].
- destruct(Values off f(or_introl eq_refl))as(v & V).
change(evaluate(Seq(panLang.Store(field_address key off)(YcQa f))(constructor_tail key rest),s)=(Some(panSem.Return ret),t))in Run.
assert(A:eval s(field_address key off)=Some(ValWord(base+off)%w))by(exact(Ybc s key base off W)).
assert(B:eval s(YcQa f)=Some(Val v))by(destruct f;exact V).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _))in Run;cbn[evaluate_body]in Run;rewrite A,B in Run;cbn[ValWord flatten mem_stores]in Run.
unfold mem_store in Run;destruct(classical_dec _)as[Valid|];[|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(u:=st)in Run end.
cbn[Yau0];rewrite V;rewrite(Yh8r s u base rest a _ eq_refl).
assert(Update:memory u a=(if decide(a=(base+off)%w)then v else memory s a))by(unfold u;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence).
rewrite <-Update;eapply IH;[exact W|intros i g Member;apply(Values i g);right;exact Member|exact Run].
Qed.
End Qqn.

Module Qqy.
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
Import combin.
Import Qqn.
Theorem YhdJ {F} key fs(s t:state 64 F)base ret:
Ya s key base ->(forall off f,In(off,f)fs ->exists v,field_value s f=Some(Val v)) ->
evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->
forall off f,In(off,f)fs ->memaddrs s(base+off)%w.
Proof.
induction fs as[|[i g]rest IH]in s|-*;intros W Values Run off f Member;[contradiction|].
destruct(Values i g(or_introl eq_refl))as(v & V).
assert(A:eval s(field_address key i)=Some(ValWord(base+i)%w))by(exact(Ybc s key base i W)).
assert(B:eval s(YcQa g)=Some(Val v))by(destruct g;exact V).
change(evaluate(Seq(panLang.Store(field_address key i)(YcQa g))(constructor_tail key rest),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _))in Run;cbn[evaluate_body]in Run;rewrite A,B in Run;cbn[ValWord flatten mem_stores]in Run.
unfold mem_store in Run;destruct(classical_dec _)as[Valid|];[|discriminate].
destruct Member as[Pair|Member];[injection Pair as <- <-;exact Valid|].
lazymatch type of Run with evaluate(_,?st)=_=>exact(IH st W(fun j h Inside=>Values j h(or_intror Inside))Run off f Member)end.
Qed.
End Qqy.

Module Qbi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qaw QbP Qaf.
Lemma Ya5 {F} p(s:state 64 F)q u:reached p s q u ->
(p=q /\ s=u) \/ exists a t,child_run p s a t /\ reached a t q u.
Proof.
induction 1;[left;auto|right;destruct IHreached as[(-> & ->)|(a & t & A & Tail)]].
- exists q,u;split;[assumption|constructor].
- exists a,t;split;[exact A|eapply reached_child;eassumption].
Qed.

Definition Yb1p {F} (p:prog 64) (s:state 64 F):=
forall u,reached p s(Yh guestFn_state_init)u ->Y7 u.
Definition Y2H {F} p:=forall s:state 64 F,mapped s ->Y7 s ->Yb1p p s.
Definition excluded:=excludes_site YYO Ynx.
Lemma YbYE {F} p(s:state 64 F):code s=Yi ->excluded p=true ->Yb1p p s.
Proof.
intros C E u R;pose proof(YaT _ _ state_init_exclusions _ _ _ _ C E R)as Off;discriminate Off.
Qed.
Lemma YbO6 {F} p(s:state 64 F):YYO p=false ->
(forall q u,child_run p s q u ->Yb1p q u) ->Yb1p p s.
Proof.
intros Off Step u R;destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a & b & A & B)].
- discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma YfqY {F} p:excluded p=true ->@Y2H F p.
Proof. intros Q s M _;apply YbYE;[exact(proj1 M)|exact Q]. Qed.
Lemma YeaW {F} k sh e p:@Y2H F p ->@Y2H F(Dec k sh e p).
Proof.
intros Path s M A;apply YbO6;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma YfqX {F} a b:YYO(Seq a b)=false ->
@Y2H F a -> @Y2H F b ->
(forall s t:state 64 F,mapped s ->Y7 s ->evaluate(a,s)=(None,t) ->Y7 t) ->
@Y2H F(Seq a b).
Proof.
intros Off L R Keep s M A;apply YbO6;[exact Off|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YP;eassumption|eapply Keep;eassumption].
Qed.
Lemma YiE5 {F} (s:state 64 F)f args pc ls rt:code s=Yi ->
Ynx f=true ->entry_call s f args pc ls rt ->Yb1p pc(set_locals ls(dec_clock s)).
Proof.
intros C Filt E;apply YbYE;[exact C|exact(Yeh _ _ state_init_exclusions _ _ _ _ _ _ C E Filt)].
Qed.
Lemma YfqW {F} k sh f args p:Ynx f=true ->
@Ybbp F f -> @Y2H F p ->@Y2H F(DecCall k sh f args p).
Proof.
intros Off Keep Path s M A;apply YbO6;[reflexivity|].
intros q u Step;inversion Step;subst.
- eapply YiE5;[exact(proj1 M)|exact Off|eassumption].
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Cl);rewrite(proj1 M)in L end.
apply Path.
+ match goal with E:evaluate(_,?entry)=_ |- _=>exact(YP _ entry _ _ E M)end.
+
match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
End Qbi.

Module Ql9.
Import Base Classical.
Import string.
Import mlstring.
Import QbP Q9K.

Definition YiCk := map strlit[
"sha256_init";"keccak_init";"ssz_init";"keccak_f1600";
"keccak_absorb_block";"memcpy";"memzero";"keccak256";
"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";
"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";
"blake2_init";"header_init";"heap_mark";"st_be32";
"bswap64";"st_be64";"addr_from_words";"fork_init";
"ssz_fail";"ssz_split_var_list";"decode_bytes_list";"ssz_check_offsets";
"udivmod";"ssz_fixed_list_count";"decode_payload";"decode_requests";
"decode_stateless_input";"input_blob";"host_input_byte";"host_input_le32";
"precheck_host_ssz_header";"decode_host_input";"ceil_log2";"max";
"sha256_pair";"st_le32";"st_le64";"mix_in_length";
"pack_bytes";"htr_u64_at"].
Definition YeqZ := fold_left Yp4 YiCk Ydh7.
Lemma YfT3 {F} : @YMP F YeqZ.
Proof. exact(@YbeR F _ _(@YeTd F)). Qed.
End Ql9.

Module Qs0.
Import Base Classical.
Import string.
Import mlstring.
Import QbP Ql9 QLM.
Definition Yehz := map strlit["evm_init";"merkleize";"htr_bytes_list";"htr_bytes_vector";"merkleize_progressive";"htr_plist_chunks";"htr_pbytes";"htr_pcontainer";"htr_withdrawal";"htr_payload";"htr_bdep";"htr_bexit";"htr_cons";"htr_deposit";"htr_wdreq";"htr_request_list";"htr_requests";"htr_new_payload_request"].
Definition Yye := fold_left YbBU Yehz YeqZ.
Lemma YHz {F} : @YMP F Yye.
Proof. exact(@YdvW F _ _(@YfT3 F)). Qed.

Lemma Yh0I : forallb Yye Yehz=true.
Proof. vm_compute;reflexivity. Qed.
End Qs0.

Module Qjv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qs0 QbP Qaw QN QT QQ QiZ Qwm QoM QkY.

Definition Yf2 := panLang.Call(Some(None,None)) (strlit "mem_init") [] : prog 64.
Definition Ycnf := match Yfal with Seq _ tail=>tail | other=>other end.

Lemma Yf94 : FLOOKUP Yi(strlit "mem_init")=Some([],(Yh guestFn_mem_init,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yyi {F} (s t:state 64 F) : mapped s -> base_addr s=n2w sourceBase ->
evaluate(Yf2,s)=(None,t) -> Y7 t.
Proof.
intros M Base E;unfold Yf2 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;unfold lookup_code in E;rewrite Yf94 in E;destruct(_ && _)%bool;[|discriminate E].
destruct(N.eqb(clock s)0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_mem_init,_))as[[exit|]u]eqn:B;[destruct exit|];try discriminate.
destruct(negb _);[discriminate|injection E as <-].
match type of B with evaluate(_,?start)=_=>exact(YeAe start _ _ Base B)end.
Qed.
End Qjv.

Module Qjr.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Definition YRw(f:funname):bool:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Definition Yc8o key:=List.forallb(entry_ok key YRw)(functions guestAst).
Example checked_scratch_keys:Yc8o(strlit "keccak_st") && Yc8o(strlit "keccak_pad")=true.
Proof. vm_compute;reflexivity. Qed.

Definition YC9:=match Yh guestFn_main with Seq _(Seq _(Seq _ p))=>p|_=>Skip end.
Example checked_main_suffix:keeps_key(strlit "keccak_st")YRw YC9 &&
keeps_key(strlit "keccak_pad")YRw YC9=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkXw {F} (s u:state 64 F)st pad frontier p:
code s=Yi ->YbY s st pad frontier ->reached YC9 s p u ->
YbY u st pad frontier.
Proof.
intros C(S & P & Bounds)R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
destruct(proj1(Bool.andb_true_iff _ _)checked_main_suffix)as(Qs & Qp).
pose proof(proj2(Yam _ _ Cs YC9 s p u C Qs R))as L.
pose proof(proj2(Yam _ _ Cp YC9 s p u C Qp R))as M.
unfold YbY;rewrite L,M;auto.
Qed.
Definition Ymg:=discard "sha256_init"[].
Definition YmB:=discard "keccak_init"[].
Example main_scratch_prefix:Yh guestFn_main=Seq Yf2(Seq Ymg(Seq YmB YC9)).
Proof. reflexivity. Qed.
End Qjr.

Module Qan.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.
Lemma YeIQ {F} (s a:state 64 F):
code s=Yi ->evaluate(Yf2,s)=(None,a) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord(base_addr s)).
Proof.
intros C E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Yf94 L)as ->.
unfold Yh in B;cbn[guestFn_mem_init body]in B.
do 3(rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B;
rewrite(evaluate_eqn(Assign _ _ _))in B;cbn[evaluate_body eval]in B;
match type of B with context[if ?c then _ else _]=>destruct c end;[|discriminate B]).
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;destruct(_<=?_)in B;[injection B as _ <-|discriminate B].
cbn[empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yg6h {F} (s t:state 64 F)hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Ymg,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yaa(Yaa hp(n2w 64))(n2w 128))).
Proof.
intros C Hp Hi E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in * end.
destruct(YaB(Yk2(strlit "sha_st")64)_ entry z rv eq_refl B)as(a & A & E1).
destruct(YaB(Yk2(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b & P & End).
destruct(Yr6 entry a _ 64 hp C Hp Hi eq_refl A)as(_ & Hi1 & _ & G).
set(next:=Yaa hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_ & _ & _ & G2).
destruct(Yly b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
cbn[set_locals empty_locals globals];rewrite G2,!FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yc3:word 64:=n2w 2701132160.
Definition Yc2:word 64:=n2w 2701132360.
Definition YF:word 64:=n2w 2701132496.
Theorem Yaaj {F} (s a b c:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(Yf2,s)=(None,a) ->
evaluate(Ymg,a)=(None,b) ->evaluate(YmB,b)=(None,c) ->
forall p u,reached YC9 c p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mem Sha Sponge p u Path.
pose proof(YP _ _ _ _ Mem M)as Ma.
pose proof(YP _ _ _ _ Sha Ma)as Mb.
pose proof(YeIQ s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(Yg6h a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbI _ _ _ _ _ Sponge Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "keccak_init")=Some([],(Yh guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn L)as ->.
destruct(YgeV(set_locals ls(dec_clock b))z _ rv(proj1 Mb)Hb ltac:(vm_compute;discriminate)B)as(Layout & Rest).
refine(YkXw _ _ _ _ _ _(proj1 Mc)_ Path).
exact Layout.
Qed.
End Qan.

Module Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbP Qaw QN QT QQ QiZ Qwm QoM.

Import QkY Qs0 Qmq QpH Q9K.
Local Opaque Yi evaluate.

Lemma YdqR {F} (s t:state 64 F) : mapped s -> Y7 s ->
evaluate(Ygc,s)=(None,t) -> Y7 t.
Proof.
intros M A E;unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- destruct(negb _);[discriminate|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
exact(YHz(strlit "decode_host_input")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)_ _ M A B).
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_ && _)%bool;[|discriminate].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.


Lemma Yad {F} ds(s t:state 64 F) : evaluate_decls s ds=Some t -> base_addr t=base_addr s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
End Qau.

Module Qcpx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qaw QbP Qaf.
Import Qbi Q9K Qa8 Qu1.
Lemma YgBQ {F} a b:YYO(Seq a b)=false ->@Y2H F a ->excluded b=true ->@Y2H F(Seq a b).
Proof.
intros Off Left Right s M A;apply YbO6;[exact Off|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply YbYE;[exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma Yjex {F}:@Y2H F(Yh guestFn_state_init).
Proof.
intros s M A u R;destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(p & t & Step & Tail)];[exact A|].
assert(C:code t=Yi)by(rewrite(YlG _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step));exact(proj1 M)).
refine(YbYE p t C _ u Tail).
inversion Step;subst;vm_compute;reflexivity.
Qed.
Local Opaque Yi evaluate Yh.
Lemma YgY3 {F} kind f args ps body rt:
FLOOKUP Yi f=Some(ps,(body,rt)) ->@Y2H F body ->
(match kind with Some(_,Some(_,(_,h)))=>excluded h|_=>true end)=true ->
@Y2H F(panLang.Call kind f args).
Proof.
intros Decl Body Handler s M A;apply YbO6;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
apply Body;assumption.
- eapply YbYE;[rewrite(YlG _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step));exact(proj1 M)|exact Handler].
Qed.
Local Transparent Yh.
Theorem YhEO {F}:@Y2H F(Yh guestFn_run_attempt).
Proof.
unfold Yh;cbn[guestFn_run_attempt body].
repeat first[apply YeaW
|eapply YfqW;[reflexivity|first[apply Yi20|apply YiVc|apply YfL6]|]
|eapply YgBQ;[reflexivity| |vm_compute;reflexivity]
|eapply YfqX;[reflexivity|apply YfqY;vm_compute;reflexivity| |intros st fin M A E;eapply(YvL Ydh7 YeTd _ _ st fin None M A E Logic.I);reflexivity]
|eapply YgY3;[exact(proj1 attempt_decls)|exact(@Yjex F)|reflexivity]].
Unshelve. all:reflexivity.
Qed.
End Qcpx.

Module QcBG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qaw QbP Qaf.
Import Qcpx Qbi QaZw.
Example attempt_unary:Ybmb "run_attempt" guestFn_run_attempt.
Proof. vm_compute;reflexivity. Qed.
Ltac wrapper_path fn decl path:=
unfold Yh;cbn[fn body];repeat apply YeaW;
eapply YgBQ;[reflexivity| |reflexivity];
eapply YgY3;[exact decl|exact path|reflexivity].
Theorem YlHj {F}:@Y2H F(Yh guestFn_verify_stateless_new_payload).
Proof.
destruct wrapper_declarations as(D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
assert(P1:@Y2H F(Yh guestFn_attempt_l1))by(wrapper_path guestFn_attempt_l1 attempt_unary(@YhEO F)).
assert(P2:@Y2H F(Yh guestFn_attempt_l2))by(wrapper_path guestFn_attempt_l2 D1 P1).
assert(P3:@Y2H F(Yh guestFn_attempt_l3))by(wrapper_path guestFn_attempt_l3 D2 P2).
assert(P4:@Y2H F(Yh guestFn_attempt_l4))by(wrapper_path guestFn_attempt_l4 D3 P3).
assert(P5:@Y2H F(Yh guestFn_attempt_l5))by(wrapper_path guestFn_attempt_l5 D4 P4).
assert(P6:@Y2H F(Yh guestFn_attempt_l6))by(wrapper_path guestFn_attempt_l6 D5 P5).
assert(P7:@Y2H F(Yh guestFn_attempt_l7))by(wrapper_path guestFn_attempt_l7 D6 P6).
wrapper_path guestFn_verify_stateless_new_payload D7 P7.
Qed.
End QcBG.

Module QcS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qaw QbP Qaf.
Import Qbi Q9K Qa8 Qu1.
Import Parameters SourceSemantics.
Import Qau Qcpx QcBG QaZw QoM QkY Qjv Qs0 QG.
Local Opaque Yi evaluate Yh.
Lemma YkVu {F} k sh f args p ps body rt:
FLOOKUP Yi f=Some(ps,(body,rt)) ->@Y2H F body ->excluded p=true ->
@Y2H F(DecCall k sh f args p).
Proof.
intros Decl Body Tail s M A;apply YbO6;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
apply Body;assumption.
- exact(YbYE _ _(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))Tail).
Qed.
Definition YpC:=match YoD with Seq _ b=>b|_=>Skip end.
Lemma YjA8 {F}:@Y2H F YpC.
Proof.
destruct wrapper_declarations as(_ & _ & _ & _ & _ & _ & _ & D).
unfold YpC,YoD;cbn[guestFn_main body].
repeat first[apply YeaW
|eapply YkVu;[exact D|exact(@YlHj F)|reflexivity]
|eapply YfqW;[reflexivity|apply YbTH|]
|eapply YfqX;[reflexivity|apply YfqY;vm_compute;reflexivity| |first[apply YdqR|intros st fin M A E;refine(YvL Yye YHz _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Qed.
Lemma YjBl {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->Yb1p YoD s.
Proof.
intros M Base;change YoD with(Seq Yf2 YpC);apply YbO6;[reflexivity|].
intros q u Step;inversion Step;subst.
- apply YbYE;[exact(proj1 M)|reflexivity].
- apply YjA8;[eapply YP;eassumption|eapply Yyi;eassumption].
Qed.
Theorem YlfY {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
Yb1p QG.entry_call s.
Proof.
intros M Base;apply YbO6;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
exact(YjBl(set_locals ls(dec_clock s))M Base).
Qed.

Import panProps.
Import Qaj.
Local Transparent Yi.
Local Opaque guestAst.
Lemma YaOQ input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
forall st,reached QG.entry_call(set_clock k s0)(Yh guestFn_state_init)st ->
Y7 st.
Proof.
intros D;apply(YlfY(set_clock k s0)).
- split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)].
- exact(Qau.Yad _ _ _ D).
Qed.
End QcS.

Module QiB.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Definition heap_observer(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yac3).
Example observer_table:forallb(YaE heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f Yac3 ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yi.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YWD root start lower.
Let Valid p(s:state 64 F):=YhO p=true /\(lower<=clock s ->Yf4 s).
Let Closed p:=excludes_site heap_observer writer_family p=true.
Lemma Yds2 p s q u:reached root start p s ->YhO p=true ->child_run p s q u ->
Ya4R lower q u.
Proof.
intros Site Pure Edge;destruct(Yb0u p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(Yvw root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YdPe root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma Ygvs p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->Yf4 u).
Proof.
intros Site(Safe & Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YA8 _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(Yds2 _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Yds2 _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Yds2 _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Yds2 _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YakR:Yf4 start ->YhO root=true ->
forall p s,reached root start p s ->heap_observer p=true ->lower<=clock s ->Yf4 s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+ destruct(Yb0u _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(Ygvs _ _ _ _ Path(conj Safe Range)H)].
* right;destruct Writer as(f & args & ls & sh & W & _ & Enter & _).
exact(Yeh heap_observer writer_family observer_table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+ right;exact(YDk heap_observer writer_family observer_table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT heap_observer writer_family observer_table p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.
End QiB.

Module Qf9.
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
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.


Definition Yjl f:=bool_decide(f=strlit "mem_init").


Example post_init_marks:YjK[]YpC=true.
Proof. vm_compute;reflexivity. Qed.
End Qf9.

Module QfE.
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
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Theorem YhZS {F} root(start:state 64 F):code start=Yi ->base_addr start=n2w sourceBase ->
Yf4 start ->YhO root=true ->YjK[]root=true ->
forall p s,reached root start p s ->heap_observer p=true ->Yf4 s.
Proof.
intros C B Init Pure Checked;assert(Releases:YWD root start 0).
{ apply(Yal0 root start C Checked);intros lower Sites k sh tail s Visit Low.
exact(YakR root start lower C B Sites Init Pure _ s Visit eq_refl Low). }
intros p s Path Mark;exact(YakR root start 0 C B Releases Init Pure p s Path Mark(N.le_0_l _)).
Qed.
Import SourceSemantics.
Import Qf9.
Example init_excludes_heap_observer:forallb(YaE heap_observer Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example post_init_heap_frame:YhO YpC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg8Y {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
heap_observer p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT heap_observer Yjl init_excludes_heap_observer Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
apply(YhZS YpC a(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) (ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))))post_init_heap_frame post_init_marks p u More Mark)end.
Qed.
Local Transparent Yi.
Local Opaque guestAst.


Theorem YuT {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
YWD QG.entry_call s 0.
Proof.
intros M Base;apply(YgRT QG.entry_call s 0(proj1 M)eq_refl).
intros k sh tail st Visit Earlier;exact(Yg8Y s st(DecCall k sh(strlit "heap_mark")[]tail)M Base eq_refl Visit).
Qed.
End QfE.

Module QqC.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Qcu Qpw.
Section GlobalTransfer.
Context {F:Type}.
Variable keys:list mlstring.
Variable valid:fmap mlstring(panSem.v 64)->Prop.
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Definition YVZ lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
Y5D r ->lower<=clock t ->valid(globals s) ->valid(globals t).
Definition YdxA lower p(s:state 64 F):=forall q u,child_run p s q u ->YVZ lower q u.
Definition Yagw p:=forall k,List.In k keys ->keeps_key k(fun _=>true)p=true.
Lemma YlG0 kind key v(s:state 64 F):(forall k,List.In k keys ->Yavd k(Some(kind,key))=true) ->
valid(globals s) ->valid(globals(set_kvar kind key v s)).
Proof.
intros Safe;apply(agrees(globals s));intros k In;destruct kind;[reflexivity|].
specialize(Safe _ In);apply bool_decide_spec in Safe;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate.
Theorem YiWn lower kind f args(s:state 64 F):
Yagw(Call kind f args) ->YdxA lower(Call kind f args)s ->
YVZ lower(Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(called_run kind _ _ _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct kind as[[[[k key]|]h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
apply YlG0;[|exact(Child I ltac:(destruct k;exact Lower)Range)].
intros x In;specialize(Q x In);change((true && (Yavd x(Some(k,key)) && match h with Some(_,(_,b0))=>keeps_key x(fun _=>true)b0|None=>true end))%bool=true)in Q.
apply andb_true_iff in Q as[_ Q];apply andb_true_iff in Q;tauto.
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem Yf3L lower key shape f args q(s:state 64 F):
YdxA lower(DecCall key shape f args q)s ->YVZ lower(DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(bound_run key shape _ _ q _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[res z]eqn:Tail;injection E as <- <-.
refine(Children _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T)_ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail)as Bound;change(clock z<=clock u)in Bound.
change(lower<=clock z)in Lower;lia.
Qed.
Lemma Yizu lower p(s:state 64 F):code s=Yi ->
(forall k,List.In k keys ->keeps_key k(fun _=>false)p=true) ->YVZ lower p s.
Proof.
intros C Safe r t E _ _;apply agrees;intros k In;exact(Yao _ _(Ycta k) (p,s)C(Safe k In)_ _ E).
Qed.
Theorem YbZW lower p(s:state 64 F):
code s=Yi ->Yagw p ->YdxA lower p s ->YVZ lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply Yizu;[exact C|intros k H;exact(Q k H)]|apply YiWn;assumption|apply Yf3L;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+ injection E as <- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+ refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End GlobalTransfer.
End QqC.

Module QaZE.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import Parameters.
Import QqB QbL Qaw Qp3 Qah QN.
Open Scope N_scope.
Local Opaque Yi evaluate Yace Y7 YcyA.
Definition YgVa {a} (r:option(panSem.result a)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>True|_=>False end.
Theorem YgGJ {F} f vs pc ls sh(s t:state 64 F)r:
List.In f Yace ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->code s=Yi ->
base_addr s=n2w sourceBase ->Y7 s ->YcyA f(set_locals ls s) ->
evaluate(pc,set_locals ls s)=(r,t) ->YgVa r ->Y7 t.
Proof.
intros In L C Base Arenas Marks Run Res;destruct r as[[| | | |val|tag x|ev]|];cbn[YgVa]in Res;try exact(False_rect _ Res).
- exact(@YkgX F f vs pc ls sh s t val In L C Base Arenas Marks Run).
- unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YlSQ(set_locals ls s)t f ps b rt tag x In D C Arenas Run).
Qed.
Definition Yjwx p:=forall k,List.In k YHv ->keeps_key k(fun _=>true)p=true.


Lemma YiDS:forallb(fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))Yace)(Ybbr k))YHv=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkBq(names keys:list mlstring) (writers:mlstring->list mlstring):
forallb(fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))names)(writers k))keys=true ->
forall k f,List.In k keys ->List.In f(writers k) ->List.In f names.
Proof.
intros T k f K W;apply forallb_forall with(x:=k)in T;[|exact K].
apply forallb_forall with(x:=f)in T;[|exact W].
apply existsb_exists in T as(g & In & Eq);apply bool_decide_spec in Eq;subst g;exact In.
Qed.
Lemma YjuY k f:List.In k YHv ->List.In f(Ybbr k) ->List.In f Yace.
Proof. exact(YkBq Yace YHv Ybbr YiDS k f). Qed.
Local Opaque Ybbr YHv.
Theorem YiY0 f ps p rt:
FLOOKUP Yi f=Some(ps,(p,rt)) -> List.In f Yace \/ Yjwx p.
Proof.
intros L;destruct(classic(List.In f Yace))as[In|Outside];[left;exact In|right].
intros k K;destruct(YfP8 k f ps p rt L)as[W|OK];[exfalso;exact(Outside(YjuY k f K W))|exact OK].
Qed.
End QaZE.

Module QjC.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qp3.
Import QqC Qao Qn3 QaZE Qaw Qdw QbL QqB.
Definition Ya2a(g:fmap mlstring(panSem.v 64)):=exists hp fp sp,
(FLOOKUP g(strlit "heap_ptr")=Some(ValWord hp) /\ FLOOKUP g(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP g(strlit "scratch_ptr")=Some(ValWord sp)) /\YbK hp fp sp.
Lemma Yg0d g h:(forall k,List.In k YHv ->FLOOKUP h k=FLOOKUP g k) ->Ya2a g ->Ya2a h.
Proof.
intros Eq(hp & fp & sp & (H & F & S) & Order);exists hp,fp,sp;split;[|exact Order].
rewrite !Eq by(cbn[YHv List.map List.In];auto);auto.
Qed.
Definition YpF:=Yagw YHv.
Definition YbYt {F} p(s:state 64 F)q u:=exists f args ls sh,
List.In f Yace /\YJ p f args /\QJ.entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Definition Ycfq f:=match FLOOKUP Yi f with Some(_, (p,_))=>writer_exit_check false p|None=>false end.
Example checked_writer_exits:forallb Ycfq Yace=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YfqT {F} p(s:state 64 F)q f args ls sh:
YJ p f args ->QJ.entry_call s f args q ls sh ->code s=Yi ->
YpF q \/YbYt p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(QaZE.YiY0 _ _ _ _ D)as[W|Safe];[right;exists f,args,ls,sh;auto|left;exact Safe].
Qed.
Lemma YaiG {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->YpF p ->
YpF q \/YbYt p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q].
all:try solve[left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q;tauto|
left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply YfqT;[split;reflexivity|exact H|exact C].
- eapply YfqT;[split;reflexivity|exact H|exact C].
- left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Definition YeZx {F} root(start:state 64 F):=forall p s f args b ls sh,
reached root start p s ->YJ p f args ->QJ.entry_call s f args b ls sh ->
Y7 s ->YcyA f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YeZx root start.




End Post.
End QjC.

Module Qiq.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import QiB QjC QqC QqB Qaw.
Definition YlE f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yace).


Lemma YbnA f:List.In f Yace ->YlE f=true.
Proof. intro In;unfold YlE;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yi.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YeZx root start.
Let Valid p(s:state 64 F):=YpF p /\Y7 s.
Let Closed p:=excludes_site heap_observer YlE p=true.






End Reach.
End Qiq.

Module Qqj.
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
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.






Import Qf9.
Lemma Ykcf:YpF YpC.
Proof.
intros key In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End Qqj.

Module Qwj.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qp3.
Import QqC Qao Qn3 QaZE Qaw Qdw QbL QqB.
Import QjC QiB Qiq.
Import Qax.
Local Opaque Yi guestAst evaluate.
Definition Yb8L {F} root(start:state 64 F)lower:=forall p s f args b ls sh,
reached root start p s ->YJ p f args ->QJ.entry_call s f args b ls sh ->
lower<=clock s ->Y7 s ->YcyA f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:Yb8L root start lower.




End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:Yb8L root start lower.
Let Valid p(s:state 64 F):=YpF p /\(lower<=clock s ->Y7 s).
Let Closed p:=excludes_site heap_observer YlE p=true.






End Reach.
End Qwj.
