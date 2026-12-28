From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0032 ProofBatch0031 ProofBatch0028 ProofBatch0023 ProofBatch0017 ProofBatch0025.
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

Module QaCY.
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
Import QoP Qm0 Qnm QapQ.
Lemma YaLH(table:fmap funname(list(varname*shape)*(prog 64*shape)))name x y body(a b:word 64)pc ls rt:
FLOOKUP table name=Some([(x,One);(y,One)],(body,One)) ->
lookup_code table name[ValWord a;ValWord b]=Some(pc,(ls,rt)) ->
pc=body /\ls=FEMPTY |++ [(x,ValWord a);(y,ValWord b)] /\rt=One.
Proof. intros Lookup;unfold lookup_code;rewrite Lookup;destruct(_ && _)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Theorem YiEo {F} (s t:state 64 F)n value len first:
code s=Yi ->Ya s YxJ(n2w n) ->eval s YeES=Some(ValWord value) ->
eval s YeER=Some(ValWord len) ->Yp9 s value len first ->evaluate(YghH,s)=(None,t) ->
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
assert(K:Ya resumed YxJ(n2w n) /\Ya resumed(strlit "vl")(n2w(Yqo len first))).
{ unfold resumed,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply YcI;[discriminate|exact(YdLq _ _ _ _ _(proj1 K)(proj2 K)Update)].
Qed.
End QaCY.

Module QaYt.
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
Import QoP Qm0 Qnm QapQ.
Import QaCY QoR QoN.
Theorem YjEh {F} (s t:state 64 F)node clen cf value vlen vf:
code s=Yi ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "node")node ->
Ya s(strlit "clen")clen ->eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->
eval s YeES=Some(ValWord value) ->eval s YeER=Some(ValWord vlen) ->Yp9 s value vlen vf ->
evaluate(Yb3z,s)=(None,t) ->
Ya t YxJ(n2w(Yqo clen cf+Yqo vlen vf)) /\Yx t=Yx s.
Proof.
intros C K Node Len First P V Read Run.
split;[|exact(YdFZ s t None C Run)].
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & A & L & Call & Store & ->).
cbn[extra.OPT_MMAP]in A;rewrite First in A;change(eval s(Var Local(strlit "clen"))=Some(ValWord clen))in Len;
rewrite Len in A;injection A as <-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh)))in L.
rewrite C in L;pose proof(Yfys _ _ _ _ L(set_locals ls(dec_clock s))z _ C Call)as Data.
pose proof(f_equal fst Data)as Mem;change(memory z=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Endian & _).
destruct(YaLH _ _ _ _ _ _ _ _ _ _ Ygn5 L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Binds:Ya entry(strlit "first_byte")cf /\Ya entry(strlit "n")clen).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(Yerw entry z clen cf val C(proj2 Binds)(proj1 Binds)Call)as ->.
destruct(Ya3 _ _ _ _ Store)as(assigned & Assign & Arm).
destruct(YcU _ _ _ _ Assign)as(v & Ev & ->).
cbn[eval set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as <-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st)in Arm end.
assert(Keys:Ya cur(strlit "k")(n2w 1) /\Ya cur(strlit "node")node /\Ya cur YxJ(n2w(Yqo clen cf))).
{ unfold cur,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Kind & Nd & Payload).
rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Kind in Arm;change(evaluate(YghH,cur)=(None,last))in Arm.
assert(Fld:forall i,eval cur(Yle i)=eval s(Yle i)).
{ intro;apply(Y1k s cur node _ Node Nd Dom);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Yp9 cur value vlen vf)by(apply(Y5x s cur _ _ _ Dom Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact Read]).
apply YcI;[discriminate|exact(YiEo cur last _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)
Payload(eq_trans(Fld 48)P) (eq_trans(Fld 56)V)Fir Arm)].
Qed.
End QaYt.

Module QaYu.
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
Import QoP Qm0 Qnm QapQ.
Import QaCY QoR QoN.
Theorem YjEd {F} (s t:state 64 F)clen cf:
code s=Yi ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "clen")clen ->
eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->
evaluate(Yb3z,s)=(None,t) ->
Ya t YxJ(n2w(Yqo clen cf)) /\Yx t=Yx s.
Proof.
intros C K Len First Run.
split;[|exact(YdFZ s t None C Run)].
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & A & L & Call & Store & ->).
cbn[extra.OPT_MMAP]in A;rewrite First in A;change(eval s(Var Local(strlit "clen"))=Some(ValWord clen))in Len;
rewrite Len in A;injection A as <-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh)))in L.
rewrite C in L;pose proof(Yfys _ _ _ _ L(set_locals ls(dec_clock s))z _ C Call)as Data.
pose proof(f_equal fst Data)as Mem;change(memory z=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Endian & _).
destruct(YaLH _ _ _ _ _ _ _ _ _ _ Ygn5 L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Binds:Ya entry(strlit "first_byte")cf /\Ya entry(strlit "n")clen).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(Yerw entry z clen cf val C(proj2 Binds)(proj1 Binds)Call)as ->.
destruct(Ya3 _ _ _ _ Store)as(assigned & Assign & Arm).
destruct(YcU _ _ _ _ Assign)as(v & Ev & ->).
cbn[eval set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as <-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st)in Arm end.
assert(Keys:Ya cur(strlit "k")(n2w 2) /\Ya cur YxJ(n2w(Yqo clen cf))).
{ unfold cur,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Kind & Payload).
rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Kind in Arm;change(evaluate(panLang.Skip,cur)=(None,last))in Arm.
rewrite evaluate_eqn in Arm;injection Arm as <-;apply YcI;[discriminate|exact Payload].
Qed.
End QaYu.

Module Qa0N.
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
Import QoP Qm0 Qnm QapQ.
Import QaCY QoN.
Import QoR QoV QaYt QaYu.
Definition Yb4G(n raw:word64):word64:=if(n2w 0<+n)%w then raw else n2w 0.
Lemma Ygtl n raw:Yqo n(Yb4G n raw)=Yqo n raw.
Proof.
unfold Yb4G;destruct((n2w 0<+n)%w)eqn:Pos;[reflexivity|].
unfold Yqo,YbnN;destruct(bool_decide(n=n2w 1))eqn:IsOne;[apply bool_decide_spec in IsOne;subst;discriminate|reflexivity].
Qed.
Theorem Yh63 {F} (s t:state 64 F)dst n:
mapped s ->Ya s(strlit "cbuf")dst ->Ya s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YeiY,s)=(None,t) ->
exists mid clen raw,evaluate(YcLP,s)=(None,mid) /\evaluate(Yb3z,mid)=(None,t) /\
Ya mid(strlit "clen")clen /\w2n clen<=heapEnd+2 /\eval mid(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\
YdA s mid(w2n dst)(w2n n/2+2) /\ Yp9 mid dst clen(Yb4G clen raw).
Proof.
intros M Buf Len Fit Space E;destruct(Ya3 _ _ _ _ E)as(mid & Compact & Tail).
destruct(Yh65 _ _ _ M Compact)as(clen & Cl & Bound).
assert(B:Ya mid(strlit "cbuf")dst)by(unfold Ya;rewrite(Ybl(strlit "cbuf")YcLP eq_refl _ _ _ Compact Logic.I);exact Buf).
pose proof Tail as Tmp;destruct(Yhj _ _ _ _ _ _ _ Tmp)as(vs & pc & ls & rt & val & z & fin & Args & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval mid(LoadByte(Var Local(strlit "cbuf"))))as[v|]eqn:Read;[|discriminate].
cbn[eval]in Read;rewrite B in Read;cbn[ValWord]in Read;destruct(mem_load_byte _ _ _ _)as[b|]eqn:Byte;[|discriminate];injection Read as <-.
exists mid,clen,(w2w b);split;[exact Compact|split;[exact Tail|split;[exact Cl|split;[exact Bound|split]]]].
- cbn[eval];rewrite B;cbn[ValWord];rewrite Byte;reflexivity.
- split;[exact(compact_call_range s mid dst n(proj1 M)Buf Len Fit Space Compact)|].
unfold Yp9,Yb4G;destruct((n2w 0<+clen)%w);[cbn[eval ValWord];rewrite Byte|];reflexivity.
Qed.
End Qa0N.

Module Qa42.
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
Theorem YgFL {F} (s t:state 64 F)hp node kind:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "k")kind ->evaluate(Ybrq,s)=(None,t) ->
exists(enc last:state 64 F)clen raw,mapped enc /\Ya enc(strlit "node")node /\Ya enc(strlit "k")kind /\
Ya enc(strlit "clen")clen /\eval enc(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\
evaluate(Yb3z,enc)=(None,last) /\
(forall a,YaPS hp a ->memory enc a=memory s a) /\be enc=be s /\
Ya t(strlit "cbuf")hp /\Ya t(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
Yp9 t hp clen(Yb4G clen raw) /\forall val,Ya last YxJ val ->Ya t YxJ val.
Proof.
intros Map Hp Fit Node Kind Run;pose proof(proj1 Map)as Code.
destruct(YdH _ _ _ _ _ _ Run)as(n & u & Read & R1 & ->).
destruct(Yhm _ _ _ Read)as(nw & ->).
destruct(Ya3 _ _ _ _ R1)as(allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Yb80,entry)=(None,allocated))in Alloc.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgTM entry allocated hp nw Code Hp Fit Nlen Alloc)as(Buf & Same & Space & Nfit).
destruct(YdH _ _ _ _ _ _ R2)as(leaf & last & _ & R3 & ->).
destruct(Ya3 _ _ _ _ R3)as(mid & Mark & Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st)in *;set(mark:=p)in * end.
assert(CodeA:code allocated=Yi)by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc)Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst(Yf6 _ Qcv.YgZ mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark)CodeA).
assert(Bm:Ya mid(strlit "cbuf")hp).
{ unfold Ya;rewrite(Ybl(strlit "cbuf")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:Ya mid(strlit "nlen")nw).
{ unfold Ya;rewrite(Ybl(strlit "nlen")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybl(strlit "nlen")Yb80 eq_refl _ _ _ Alloc I);exact Nlen. }
assert(Am:mapped allocated)by(exact(YP _ entry allocated _ Alloc Map)).
assert(Mm:mapped mid)by(exact(YP _ flag_entry mid _ Mark Am)).
destruct(Yh63 mid last hp nw Mm Bm Nm Nfit ltac:(pose proof(w2n_lt Yy);lia)Pair)as
(encoded & clen & raw & Compact & Measure & Cl & Bound & Byte & Range & Obs).
assert(Me:mapped encoded)by(exact(YP _ _ _ _ Compact Mm)).
assert(Keep:forall key w,key<>strlit "isl" ->key<>strlit "nlen" ->framed key Yb80=true ->framed key mark=true ->framed key YcLP=true ->Ya s key w ->Ya encoded key w).
{ intros key w I N A B C H;unfold Ya;rewrite(Ybl key _ C _ _ _ Compact Logic.I),(Ybl key _ B _ _ _ Mark Logic.I).
unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite(Ybl key _ A _ _ _ Alloc Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Benc:Ya encoded(strlit "cbuf")hp)by(unfold Ya;rewrite(Ybl(strlit "cbuf")YcLP eq_refl _ _ _ Compact Logic.I);exact Bm).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_ & _ & BE1 & _);pose proof(evaluate_invariants _ _ _ _ Mark)as(_ & _ & BE2 & _);
pose proof(evaluate_invariants _ _ _ _ Compact)as(_ & _ & BE3 & _);change(be allocated=be s)in BE1;change(be mid=be allocated)in BE2.
pose proof(evaluate_invariants _ _ _ _ Measure)as(Dlast & _ & BElast & _).
pose proof(f_equal fst(YdFZ encoded last None(proj1 Me)Measure))as Data;change(memory last=memory encoded)in Data.
exists encoded,last,clen,raw;split;[exact Me|split;[exact(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)eq_refl eq_refl eq_refl Node)|split;[exact(Keep(strlit "k")kind ltac:(discriminate)ltac:(discriminate)eq_refl eq_refl eq_refl Kind)|]]].
split;[exact Cl|split;[exact Byte|split;[exact Measure|split]]].
- intros a Outside;rewrite Range;[rewrite Mem;exact(f_equal(fun m=>m a)Same)|unfold YaPS in Outside;lia].
- split;[congruence|split].
+ do 2(apply YcI;[discriminate|]);unfold Ya;rewrite(Ybl(strlit "cbuf")Yb3z eq_refl _ _ _ Measure Logic.I);exact Benc.
+ split;[do 2(apply YcI;[discriminate|]);unfold Ya;rewrite(Ybl(strlit "clen")Yb3z eq_refl _ _ _ Measure Logic.I);exact Cl|split;[exact Bound|split]].
* apply(Y5x encoded last _ _ _ Dlast BElast);[rewrite Data;reflexivity|exact Obs].
* intros val H;do 2(apply YcI;[discriminate|]);exact H.
Qed.
End Qa42.

Module Qa1E.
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
Import QoP Qm0 Qnm QapQ.
Import QaCY.
Import QoR QoV QaYt QaYu.
Import QoA QoO QoN Qna.
Theorem YfuH {F} (s t:state 64 F)fr node kind ret:
Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YaFD=Some(ValWord kind) ->
(kind=n2w 1 \/kind=n2w 2) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists entry mid last:state 64 F,evaluate(Ybrq,entry)=(None,mid) /\evaluate(YaTs,mid)=(Some(panSem.Return ret),last) /\
memory t=memory last /\memory entry=memory s /\globals entry=globals s /\memaddrs entry=memaddrs s /\be entry=be s /\code entry=code s /\
Ya entry(strlit "node")node /\Ya entry(strlit "k")kind /\Ya mid(strlit "fr")fr /\globals t=globals last.
Proof.
intros Fr Node Tag Which E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag & u & Read & A & ->).
change(eval s YaFD=Some tag)in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry(strlit "k")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).

lazymatch type of Run with evaluate(Seq ?p _,_)=_=>destruct(Ydl p _ _ _ _(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)Run)as(mid & Prepare & Stores)end.
assert(Frame:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr).
assert(Fm:Ya mid(strlit "fr")fr)by(unfold Ya;lazymatch type of Prepare with evaluate(?p,_)=_=>rewrite(Ybl(strlit "fr")p eq_refl _ _ _ Prepare I);exact Frame end).
rewrite evaluate_eqn in Prepare;cbn[evaluate_body eval]in Prepare;rewrite K in Prepare.
assert(Prep:evaluate(Ybrq,entry)=(None,mid))by(destruct Which as[->| ->];exact Prepare).
exists entry,mid,last;split;[exact Prep|split;[exact Stores|]];repeat split;try reflexivity;try assumption;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node.
Qed.
End Qa1E.

Module Qa6p.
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
Theorem YkeS {F} (s t:state 64 F)hp node:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->evaluate(Ybrq,s)=(None,t) ->
exists clen cf,Ya t(strlit "cbuf")hp /\Ya t(strlit "clen")clen /\
w2n clen<=heapEnd+2 /\Yp9 t hp clen cf /\Ya t YxJ(n2w(Yqo clen cf)).
Proof.
intros M Hp Fit Node K Run;destruct(YgFL s t hp node _ M Hp Fit Node K Run)as
(enc & last & clen & raw & Me & Ne & Ke & Cl & Byte & Tail & Keep & BE & Buf & Len & Bound & First & Payload).
exists clen,(Yb4G clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite Ygtl;exact(proj1(YjEd enc last clen raw(proj1 Me)Ke Cl Byte Tail)).
Qed.
Theorem YkeZ {F} (s t:state 64 F)hp node value vlen vf:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->eval s(Yle 48)=Some(ValWord value) ->
eval s(Yle 56)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->YaPS hp a) ->
evaluate(Ybrq,s)=(None,t) ->
exists clen cf,Ya t(strlit "cbuf")hp /\Ya t(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
Yp9 t hp clen cf /\Ya t YxJ(n2w(Yqo clen cf+Yqo vlen vf)).
Proof.
intros M Hp Fit Node K V L Vf Sep Run;destruct(YgFL s t hp node _ M Hp Fit Node K Run)as
(enc & last & clen & raw & Me & Ne & Ke & Cl & Byte & Tail & Keep & BE & Buf & Len & Bound & First & Payload).
assert(D:memaddrs enc=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,In i[48;56] ->eval enc(Yle i)=eval s(Yle i)).
{ intros i H;apply(Y1k s enc node i Node Ne D);apply Keep,Sep;left;destruct H as[<-|[<-|[]]];cbn;auto. }
assert(Fir:Yp9 enc value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Positive;[|unfold Yp9 in *;rewrite Positive in *;exact Vf].
apply(Y5x s enc _ _ _ D BE);[apply Keep,Sep;right;auto|exact Vf]. }
exists clen,(Yb4G clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite Ygtl;exact(proj1(YjEh enc last node clen raw value vlen vf(proj1 Me)Ke Ne Cl Byte(eq_trans(Field 48 ltac:(cbn;auto))V)(eq_trans(Field 56 ltac:(cbn;auto))L)Fir Tail)).
Qed.
End Qa6p.

Module Qa6q.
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
Import Qm0 Qak Qap Qbc.
Import QoA QaF Qa7.
Theorem YjEe {F} (s t:state 64 F)fr compact clen payload ret:
Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ya s YxJ payload ->
evaluate(YaTs,s)=(Some(panSem.Return ret),t) ->
memory t(fr+n2w 24)%w=panSem.Word compact /\memory t(fr+n2w 32)%w=panSem.Word clen /\memory t(fr+n2w 40)%w=panSem.Word payload /\
forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E.
destruct(YcM _ _ _ _ _ _ E)as(u & A & E1).
destruct(YcM _ _ _ _ _ _ E1)as(v & B & E2).
destruct(YcM _ _ _ _ _ _ E2)as(z & C & Ret).
pose proof(YoG _ _ _ Ret)as ->.
assert(Lu:locals u=locals s)by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(Ybl k p eq_refl s u None A I)end).
assert(Lv:locals v=locals s)by(lazymatch type of B with evaluate(?p,_)=_=>rewrite <-Lu;apply fmap_eq_flookup;intro k;exact(Ybl k p eq_refl u v None B I)end).
assert(Fu:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(Fv:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact Fr).
assert(L:Ya u(strlit "clen")clen)by(unfold Ya;rewrite Lu;exact Len).
assert(P:Ya v YxJ payload)by(unfold Ya;rewrite Lv;exact Pay).
destruct(YbE s u _(Var Local(strlit "cbuf"))_ compact(Ybc s _ fr(n2w 24)Fr)Buf A)as(_ & CA & OtherA).
destruct(YbE u v _(Var Local(strlit "clen"))_ clen(Ybc u _ fr(n2w 32)Fu)L B)as(_ & CB & OtherB).
destruct(YbE v z _(Var Local(strlit "payload"))_ payload(Ybc v _ fr(n2w 40)Fv)P C)as(_ & Cell & OtherC).
change(memory(empty_locals z))with(memory z).
assert(D:forall i j,i<64 ->j<64 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J Ne Same;apply Ne;eapply Ydg;[change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia|exact Same]. }
split;[rewrite OtherC,OtherB by(apply D;lia);exact CA|split;[rewrite OtherC by(apply D;lia);exact CB|split;[exact Cell|]]].
intros a D1 D2 D3;rewrite OtherC,OtherB,OtherA by assumption;reflexivity.
Qed.
End Qa6q.

Module Qa2H.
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
Definition Ygaf {F} (s:state 64 F) (kind node hp:word64)(extra:N):=
(kind=n2w 2 /\extra=0) \/(kind=n2w 1 /\exists value vlen vf,
eval s(Yle 48)=Some(ValWord value) /\eval s(Yle 56)=Some(ValWord vlen) /\Yp9 s value vlen vf /\
(forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->YaPS hp a) /\extra=Yqo vlen vf).
Theorem YeAn {F} (s t:state 64 F)fr node hp kind extra ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YaFD=Some(ValWord kind) ->
Ygaf s kind node hp extra ->
(forall i,In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w) ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists clen cf,memory t(fr+n2w 24)%w=panSem.Word hp /\memory t(fr+n2w 32)%w=panSem.Word clen /\
memory t(fr+n2w 40)%w=panSem.Word(n2w(Yqo clen cf+extra)) /\w2n clen<=heapEnd+2 /\Yp9 t hp clen cf /\
forall a,YaPS hp a ->(forall i,In i[24;32;40] ->a<>(fr+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr Node Tag Src Sep Run.
assert(Which:kind=n2w 1 \/kind=n2w 2)by(destruct Src as[[? _]|[? _]];auto).
destruct(YfuH s t fr node kind ret Fr Node Tag Which Run)as(entry & mid & last & Prepare & Stores & Out & Mem & G & D & BE & C & N & K & Fm & Gout).
assert(Me:mapped entry)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(rewrite G;exact Hp).
assert(W:exists clen cf,Ya mid(strlit "cbuf")hp /\Ya mid(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
Yp9 mid hp clen cf /\Ya mid YxJ(n2w(Yqo clen cf+extra))).
{ destruct Src as[[-> ->]|[-> (value & vl & vf & Ptr & Len & First & Away & ->)]].
- destruct(YkeS entry mid hp node Me He Fit N K Prepare)as(cl & fb & A & B & H & Fi & P).
exists cl,fb;rewrite N.add_0_r;auto 6.
- assert(Field:forall i,eval entry(Yle i)=eval s(Yle i))by(intro;apply(Y1k s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:Yp9 entry value vl vf)by(apply(Y5x s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
exact(YkeZ entry mid hp node value vl vf Me He Fit N K(eq_trans(Field 48)Ptr)(eq_trans(Field 56)Len)Fir Away Prepare). }
destruct W as(clen & cf & Buf & Cl & Bound & First & Payload).
destruct(YjEe mid last fr hp clen _ ret Fm Buf Cl Payload Stores)as(StoreBuf & StoreLen & StorePay & Other).
exists clen,cf;rewrite Out;split;[exact StoreBuf|split;[exact StoreLen|split;[exact StorePay|split;[exact Bound|split]]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Prepare)as(Dm & _ & Bm & _).
apply(Y5x mid t _ _ _ ltac:(congruence)ltac:(congruence));[rewrite Out;apply Other;apply Sep;cbn;auto|exact First].
- intros a Away Sites;rewrite Other by(apply Sites;cbn;auto);rewrite(YgFV entry mid hp(proj1 Me)He Fit Prepare a Away),Mem;reflexivity.
Qed.
End Qa2H.

Module QcSV.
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
Definition Yfot:=match Ybrq with Dec _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Example after_reserve_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)Yfot=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh64 {F} (s t:state 64 F)hp fp sp n:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "nlen")n ->
evaluate(Yb80,s)=(None,t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros C P Ord Nn E;destruct(YqM _ _ _ _ _ E)as(vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(Yci3 n)]=Some(b,(ls,rt)))in L.
rewrite C in L;destruct(YAB _ _ _ _(dec_clock s)z hp fp sp _ C P Ord L Run)as(-> & Room & Ptrs & Ordered & _).
set(next:=Qae.Yaa hp(Yci3 n))in *;exists next;split;[exact(proj1 Ptrs)|].
destruct Ord as(_ & _ & _ & _ & _ & Ah & _);destruct Ordered as(_ & High & _ & _ & _ & An & _).
apply aligned_iff in Ah,An;change(w2n hp mod 8=0)in Ah;change(w2n next mod 8=0)in An.
rewrite YfFX in Room;change(w2n Yy)with scratchStart;lia.
Qed.
Theorem YkeT {F} (s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->evaluate(Ybrq,s)=(None,t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros M P Ord Run;destruct(YdH _ _ _ _ _ _ Run)as(n & u & Read & R1 & ->).
destruct(Yhm _ _ _ Read)as(nw & ->).
destruct(Ya3 _ _ _ _ R1)as(allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh64 entry allocated hp fp sp nw(proj1 M)P Ord Nlen Alloc)as(next & G & Bounds).
exists next;split;[|exact Bounds].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord next)).
rewrite(YbD _ _(Ybw _ 16)Yfot after_reserve_heap allocated u None
(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))R2);exact G.
Qed.
End QcSV.

Module Qa6r.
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
Example begin_stores_keep_hp:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")0)YaTs=true.
Proof. reflexivity. Qed.
Theorem YeAB {F} (s t:state 64 F)fr node hp fp sp kind ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
eval s YaFD=Some(ValWord kind) ->(kind=n2w 1 \/kind=n2w 2) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros M P Ord Fr Node Tag Which Run;destruct(YfuH s t fr node kind ret Fr Node Tag Which Run)as
(entry & mid & last & Prep & Stores & Out & Mem & G & D & BE & C & Ne & K & Fm & Go).
assert(Me:mapped entry)by(split;[rewrite C;apply M|rewrite D;apply M]).
destruct(YkeT entry mid hp fp sp Me ltac:(unfold YaL;rewrite G;exact P)Ord Prep)as(next & Next & Bounds).
exists next;split;[rewrite Go;rewrite(YbD _ _(Ybw _ 0)YaTs begin_stores_keep_hp mid last _(eq_trans(evaluate_code_invariant _ _ _ _ Prep)(proj1 Me))Stores);exact Next|exact Bounds].
Qed.
End Qa6r.

Module Qb76.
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
Theorem YhBa {F} (s t:state 64 F)node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->
Ya s(strlit "hl")(n2w(Yj4 payload)) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->
eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=Yqo clen cf+Yqo vlen vf ->
evaluate(YaVo,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Hl Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E bytes.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s Ya4f=Some(ValWord(n2w bytes))).
{ unfold Ya4f;cbn[eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(Yj4 payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Map),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D & _ & BE & _).
pose proof(YP _ _ _ _ Alloc Map)as Mz.
apply(YdK _ _(n2w bytes)_)in Alloc;[|exact(proj1 Map)|reflexivity].
destruct Alloc as(base & Gp & Space & Limit & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Space Fit);assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YaOo payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")hp /\
Ya entry(strlit "hl")(n2w(Yj4 payload)) /\Ya entry(strlit "payload")payload /\
Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne & Ke & Buf & He & Pa & Co & Le).
assert(Fir:forall ptr n f,Yp9 s ptr n f ->Yp9 entry ptr n f).
{ intros;apply(Y5x s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(Yle i)=eval s(Yle i)).
{ intro;apply(Y1k s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(B:w2n hp+bytes<=w2n Yy)by lia.
assert(Room:w2n hp+Yj4 payload+Yqo clen cf+128<dimword 64).
{ change(w2n Yy)with 2952790016 in B;change(dimword 64)with 18446744073709551616;unfold bytes in B;lia. }
destruct(Yghk entry fin node hp payload compact clen cf value vlen vf ret Mz Ne Ke Buf He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48)Ptr) (eq_trans(Field 56)Size)Sep CS VS Room Run)
as(-> & Cache & Count & Away).
assert(Eq:Yj4 payload+Yqo clen cf+Yqo vlen vf=bytes)by(unfold bytes;lia).
rewrite Eq in Count;split;[reflexivity|split;[exact Cache|split;[exact Count|split;[exact B|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away.
- exact(f_equal(fun m=>m a)Mem).
- intro Same;subst a;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
- intro Same;subst a;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
- right;unfold bytes in B;lia.
Qed.
End Qb76.

Module QcBE.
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
Theorem YjEg {F} (s t:state 64 F)node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->
Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->
eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=Yqo clen cf+Yqo vlen vf ->
evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E.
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
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 1) /\
Ya entry(strlit "hl")(n2w(Yj4 payload)) /\Ya entry(strlit "payload")payload /\
Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne & Ke & He & Pa & Co & Le).
assert(Fir:forall ptr n f,Yp9 s ptr n f ->Yp9 entry ptr n f).
{ intros;apply(Y5x s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(Yle i)=eval s(Yle i)).
{ intro;apply(Y1k s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(globals entry)with(globals z);rewrite Gl;exact Hp).
destruct(YhBa entry fin node hp payload compact clen cf value vlen vf ret Mz H Fit Ne Ke He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48)Ptr) (eq_trans(Field 56)Size)Sep Before CS VS PS Sum Run)
as(Zero & Cache & Count & Bound & Away).
split;[exact Zero|split;[exact Cache|split;[exact Count|split;[exact Bound|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away by exact High;exact(f_equal(fun m=>m a)Mem).
Qed.
End QcBE.

Module QaHh.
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
Import QcBE Qna Qo1 Qnm Qol.
Lemma YK5 {F} (s:state 64 F)key base slot w v:
Ya s key base ->memory s(base+n2w slot)%w=panSem.Word w ->
eval s(panLang.Load One(increment key(n2w slot)))=Some v ->v=ValWord w.
Proof.
intros P M Read;destruct(Yhm _ _ _ Read)as(got & ->).
rewrite(YbGP _ _ _ _ _ _ P M Read);reflexivity.
Qed.
Lemma YcBH {F} (s t:state 64 F)tag p:tag=2 \/tag=3 ->Ya s(strlit "k")(n2w 1) ->
evaluate(YLS tag p,s)=(None,t) ->t=s.
Proof.
intros Tag K Run;rewrite evaluate_eqn in Run;cbn[YLS evaluate_body eval]in Run;rewrite K in Run.
destruct Tag as[->| ->];change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.
Theorem YfYl {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->
eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=Yqo clen cf+Yqo vlen vf ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len & last & Rl & E & ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YLS 2 Yaag)(Seq(YLS 3 Y9S)Yaxr),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 2 Yaag)eq_refl a b(Some(panSem.Return v))R)E)as(mid & Ext & Later).
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload /\
Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne & K & Pa & Co & Cl).
pose proof(YcBH _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 3 Y9S)eq_refl a b(Some(panSem.Return v))R)Later)as(mid & Branch & Header).
pose proof(YcBH _ _ _ _(or_intror eq_refl)K Branch)as ->.
assert(Fi:forall i,eval entry(Yle i)=eval s(Yle i))by(intro;apply(Y1k s entry node i Node Ne);reflexivity).
exact(YjEg entry last node hp payload compact clen cf value vlen vf ret Map Hp Fit Ne K Pa Co Cl CF VF
(eq_trans(Fi 48)Ptr) (eq_trans(Fi 56)Size)Sep Before CS VS PS Sum Header).
Qed.
End QaHh.

Module Qaqg.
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
Definition YGn:=match Y5w with Seq p _=>p|_=>panLang.Skip end.
Example scratch_after_finish:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)YGn=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj0O m m' low q rest:
packed_rlp_links m low(q::rest) ->(forall p,In p(q::rest) ->m' p=m p) ->
m' q=panSem.Word(YDu rest) /\packed_rlp_links m' low rest.
Proof.
intros(Base & NZ & Link & Tail)Same;split;[rewrite Same by(left;reflexivity);exact Link|].
assert(Keep:forall chain bound,packed_rlp_links m bound chain ->(forall p,In p chain ->m' p=m p) ->
packed_rlp_links m' bound chain).
{ induction chain as[|h tl IH];intros bound H Stable;[exact H|];destruct H as(Lo & Valid & Parent & Rem).
split;[exact Lo|split;[exact Valid|split;[rewrite Stable by(left;reflexivity);exact Parent|]]].
apply(IH _ Rem);intros;apply Stable;right;assumption. }
assert(Saved:packed_rlp_links m' (w2n q+48)rest)by(apply(Keep _ _ Tail);intros;apply Same;right;assumption).
eapply(YeOJ m' m' rest(w2n q+48)low ltac:(lia)Saved);auto.
Qed.
Lemma Ycux {F} (s t:state 64 F)sp q rest:
code s=Yi ->YmP s sp(q::rest) ->
(forall mid,evaluate(YGn,s)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory s p) ->
evaluate(Y5w,s)=(None,t) -> YmP t sp rest /\YbMI sp sp(q::rest)rest.
Proof.
intros C(Sp & Low & Top & Links)Protect Run;destruct(Ya3 _ _ _ _ Run)as(mid & Finish & Pop).
change(evaluate(YGn,s)=(None,mid))in Finish.
pose proof(YbD(strlit "scratch_ptr")_(Ybw _ 16)YGn scratch_after_finish s mid _ C Finish)as Scratch.
destruct(Yj0O _ _ _ _ _ Links(Protect _ Finish))as(Parent & Saved).
assert(Tm:Ya mid YbF q)by(unfold Ya;rewrite(Ybl YbF YGn eq_refl _ _ _ Finish Logic.I);exact Top).
destruct(YcU _ _ _ _ Pop)as(value & Read & ->).
assert(V:value=ValWord(YDu rest)).
{ change(eval mid(panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 0)]))=Some value)in Read.
apply(YPb mid q 0(YDu rest)value Tm);[rewrite(proj1 WORD_ADD_0);exact Parent|exact Read]. }
subst value;split;[split;[rewrite <-Sp;exact Scratch|split;[exact Low|split;[unfold YbF,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Saved]]]|right;exists q;split;[reflexivity|lia]].
Qed.
End Qaqg.

Module QaF1.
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
Import QcBE Qna Qo1 Qnm Qol.
Import QaHh Qaqg QlP Qn6 QhB Qe5.
Lemma YeIR m low frames:packed_rlp_links m low frames ->
forall a,In a frames ->low<=w2n a.
Proof.
revert low;induction frames as[|p rest IH];intros low Links a Member;[contradiction|].
destruct Links as(Base & _ & _ & Tail);destruct Member as[<-|InTail];[exact Base|specialize(IH _ Tail a InTail);lia].
Qed.
Definition YbY4 {F} (s:state 64 F)fr node:=exists hp payload compact clen cf value vlen vf,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n Yy /\memory s node=panSem.Word(n2w 1) /\
memory s(fr+n2w 40)%w=panSem.Word payload /\memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
Yp9 s compact clen cf /\Yp9 s value vlen vf /\memory s(node+n2w 48)%w=panSem.Word value /\
memory s(node+n2w 56)%w=panSem.Word vlen /\ memaddrs s(node+n2w 48)%w /\memaddrs s(node+n2w 56)%w /\
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n hp) /\w2n node+24<=w2n hp /\
w2n clen+9<dimword 64 /\w2n vlen+9<dimword 64 /\w2n payload+9<dimword 64 /\w2n payload=Yqo clen cf+Yqo vlen vf.
Theorem Yjrp {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YbY4 s fr node ->
evaluate(YGn,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_ & Low & Top & Links)Nd(hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl &
CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum)Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGR in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr /\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
destruct(YfYl entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run)
as(_ & _ & _ & _ & Away).
intros p InP;apply Away;pose proof(YeIR _ _ _ Links p InP);change(w2n Yy)with scratchStart;lia.
Qed.
End QaF1.

Module Qa1F.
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
Lemma YbSw len first:Yqo len first<=w2n len+9.
Proof. unfold Yqo;destruct(YbnN len first);pose proof(YaOo len);lia. Qed.
Theorem YfuJ {F} (s t:state 64 F)fr node hp fp sp value vlen vf ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YaFD=Some(ValWord(n2w 1)) ->
memory s node=panSem.Word(n2w 1) ->w2n node+64<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
memory s(node+n2w 48)%w=panSem.Word value ->memory s(node+n2w 56)%w=panSem.Word vlen ->
memaddrs s(node+n2w 48)%w ->memaddrs s(node+n2w 56)%w ->Yp9 s value vlen vf ->
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) ->w2n vlen<=heapEnd ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbY4 t fr node.
Proof.
intros M P Ord Fr Node Tag Kind Before Low High Ptr Len Pd Ld First ValueBelow Vsize Run.
destruct(YeAB s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_introl eq_refl)Run)as(next & Next & Adv & Fit).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp)by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n Yy ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;change(w2n Yy)with scratchStart in Lo;lia. }
assert(Addr:forall i,i<=56 ->w2n(node+n2w i)%w=w2n node+i).
{ intros;apply Yq;pose proof(w2n_lt hp);lia. }
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Yle i)=Some(ValWord w)).
{ intros i w V D;unfold Yle;cbn[eval];rewrite(Ybc s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite V;reflexivity|contradiction]. }
assert(Leaves:forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->w2n a+8<=w2n hp).
{ intros a[[<-|[<-|[]]]|[Pos ->]];[rewrite Addr by lia;lia|rewrite Addr by lia;lia|apply ValueBelow;exact Pos]. }
assert(Src:Ygaf s(n2w 1)node hp(Yqo vlen vf)).
{ right;split;[reflexivity|exists value,vlen,vf;split;[apply Field;assumption|split;[apply Field;assumption|split;[exact First|split;[intros a Live;left;exact(Leaves _ Live)|reflexivity]]]]]. }
destruct(YeAn s t fr node hp(n2w 1)_ ret M(proj1 P)Base Fr Node Tag Src(Apart(byte_align hp)ltac:(lia))Run)
as(clen & cf & Buf & Cl & Pay & Clsize & CF & Keep).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Below;apply Keep;[left;exact Below|apply Apart;lia]).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
assert(VF:Yp9 t value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s t _ _ _ D BE);[apply Old,ValueBelow;reflexivity|exact First]. }
set(count:=Yqo clen cf+Yqo vlen vf).
assert(Small:count+9<dimword 64).
{ unfold count;pose proof(YbSw clen cf);pose proof(YbSw vlen vf);change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64)with 18446744073709551616;lia. }
assert(Count:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
exists next,(n2w count),hp,clen,cf,value,vlen,vf;split;[exact Next|split;[exact Fit|split;[rewrite Old by lia;exact Kind|]]].
split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact VF|]]]]].
split;[rewrite Old by(rewrite Addr by lia;lia);exact Ptr|split;[rewrite Old by(rewrite Addr by lia;lia);exact Len|]].
split;[rewrite D;exact Pd|split;[rewrite D;exact Ld|split]].
- intros a[Fields|[[Pos ->]|V]];[specialize(Leaves a(or_introl Fields));lia|lia|specialize(Leaves a(or_intror V));lia].
- rewrite Count;change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64)with 18446744073709551616 in *;unfold count in *;repeat split;lia.
Qed.
End Qa1F.

Module QaF2.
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
Import Qaqg QaA0 Qaw.
Example scan_preserves_pointer key:In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
call_global_check key(preserves_key key 4)Ywk=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Theorem YbvA {F} (s t:state 64 F)sp q rest:
code s=Yi ->YmP s sp(q::rest) ->evaluate(Ywk,s)=(None,t) ->
YmP t sp(q::rest).
Proof.
intros C(Sp & Low & Top & Links)E.
pose proof(Yaoj _ _ _ Links)as Bound.
destruct Links as(Base & NZ & Link & Tail).
pose proof(Yaoj _ _ _ Tail)as Room.
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
assert(Index:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
split;[rewrite <-Sp;apply(YbD _ _(Ybw _ 4)_(scan_preserves_pointer _ ltac:(cbn;auto))_ _ _ C E)|].
split;[exact Low|split;[unfold Ya;rewrite(Ybl YbF Ywk eq_refl _ _ _ E Logic.I);exact Top|]].
split;[exact Base|split;[exact NZ|split]].
- rewrite(Ycan s t q q C Top);[exact Link|intro Eq;apply(f_equal w2n)in Eq;lia|exact E].
- apply(YeOJ(memory s)(memory t)rest(w2n q+48) (w2n q+48) (N.le_refl _)Tail).
intros a Above;apply(Ycan s t q a C Top);[intro Eq;subst a;lia|exact E].
Qed.

Theorem YeOO {F} (s u t:state 64 F)hp fp sp q rest:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->
YmP s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->
evaluate(Ywk,s)=(None,u) ->
(forall mid,evaluate(YGn,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p) ->
evaluate(If YbGF YXy Y5w,u)=(None,t) ->
exists next after,YmP t next after /\YbMI sp next(q::rest)after.
Proof.
intros C(Hp & Fp & Sp) (_ & Fit & Low & Order & High & _)Stack Init Scan Protect Choice.
pose proof(YbvA s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
destruct(YbfW _ _ _ _ _ Choice)as[Push|Pop].
- destruct(YbzS s u Ywk _ _ eq_refl Init Scan)as(node & Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbD _ _(Ybw _ 4)Ywk(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su & _ & Top & Links).
destruct(Yb5z u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)
as(new & Above & Drop & _ & New & _).
exists new,(new::q::rest);split;[exact New|left;exists new;auto].
- exists sp,rest;exact(Ycux u t sp q rest Cu Packed Protect Pop).
Qed.
End QaF2.

Module Qayf.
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
Import QaF2 Qaqg QaA0 Qaw.
Definition Y6V:=If YbGF YXy Y5w.
Definition Ya7p {F} root(start:state 64 F):=
forall u sp q rest,reached root start Y6V u ->YmP u sp(q::rest) ->
forall mid,evaluate(YGn,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p.
Lemma YbLB {F} (s t:state 64 F)key sp frames:key<>YbF ->
YmP t sp frames ->YmP(YcP s t key)sp frames.
Proof. intros N(G & L & T & M);split;[exact G|split;[exact L|split;[apply YcI;assumption|exact M]]]. Qed.

Theorem Yj0S {F} root(start s t:state 64 F)sp q rest:
reached root start Yj0 s ->code s=Yi ->Y7 s ->YmP s sp(q::rest) ->
Ya7p root start ->evaluate(Yj0,s)=(None,t) ->
exists next after,YmP t next after /\YbMI sp next(q::rest)after.
Proof.
intros Here C(hp & fp & ptr & (Hp & Fp & Sp) & Ordered)Packed Protect Run.
destruct Packed as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(YdH _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
destruct(Yhm _ _ _ Read)as(node & ->).
destruct(YdH _ _ _ _ _ _ A)as(kind & b & Tag & B & ->).
destruct(Yhm _ _ _ Tag)as(k & ->).
destruct(YdH _ _ _ _ _ _ B)as(child & c & [= <-] & D & ->).
destruct(YdH _ _ _ _ _ _ D)as(found & last & [= <-] & E & ->).
destruct(Ya3 _ _ _ _ E)as(mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry YbF q /\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmP entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start Y6V mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ Here
(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H1
(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H2
(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbvA entry mid sp q rest C Initial Scan)as Mid.
destruct(YeOO entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial
(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next & after & Final & Move).
exists next,after;split;[repeat(apply YbLB;[discriminate|]);exact Final|exact Move].
Qed.
End Qayf.

Module Qpt.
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
Definition Yb2s {F} (s:state 64 F) (hp node:word64):=exists value vlen vf,
memory s node=panSem.Word(n2w 1) /\w2n node+64<=w2n hp /\
memory s(node+n2w 48)%w=panSem.Word value /\memory s(node+n2w 56)%w=panSem.Word vlen /\
memaddrs s(node+n2w 48)%w /\memaddrs s(node+n2w 56)%w /\Yp9 s value vlen vf /\
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) /\w2n vlen<=heapEnd.
Lemma Yjrs {F} (s t:state 64 F)hp node:
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yb2s s hp node ->Yb2s t hp node.
Proof.
intros D BE Same(v & n & f & Kind & Before & V & L & VD & LD & First & Sep & Bound).
assert(Field:forall i,i<=56 ->memory t(node+n2w i)%w=memory s(node+n2w i)%w).
{ intros;apply Same;rewrite Yq;[lia|pose proof(w2n_lt hp);lia]. }
exists v,n,f;rewrite Same by lia;rewrite(Field 48 ltac:(lia)),(Field 56 ltac:(lia)),D.
split;[exact Kind|split;[exact Before|split;[exact V|split;[exact L|split;[exact VD|split;[exact LD|split;[|auto]]]]]]].
destruct((n2w 0<+n)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s t _ _ _ D BE);[apply Same,Sep;reflexivity|exact First].
Qed.
End Qpt.

Module QaSg.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Definition Ycer rhs:prog 64:=Seq(panLang.Store(Op Add[local_arg "stp";local_arg "i"])(Op Xor rhs))
(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))).
Definition Ygf0(p:prog 64):=match p with Seq(panLang.Store _(Op Xor rhs))_=>rhs|_=>[]end.
Example absorb_writes_checked:Ycfn=Ycer(Ygf0 Ycfn) /\YcEy=Ycer(Ygf0 YcEy).
Proof. split;reflexivity. Qed.
Lemma Yhte {F} rhs(s t:state 64 F)base i:
Ya s(strlit "stp")base ->Ya s(strlit "i")i ->
evaluate(Ycer rhs,s)=(None,t) ->Ya t(strlit "stp")base /\
Ya t(strlit "i")(i+n2w 8)%w /\forall a,a<>(base+i)%w ->memory t a=memory s a.
Proof.
intros B I E;destruct(Ya3 _ _ _ _ E)as(u & W & Next).
destruct(Yuk _ _ _ _ W)as(v & V);destruct(Yxb _ _ _ _ V)as(w & ->).
destruct(YbE _ _ _ _ _ _(YaWb s "stp" base i B I)V W)as(_ & _ & Clean).
pose proof(proj1(Ybi _ _ _ _ W))as Lu.
assert(Iu:Ya u(strlit "i")i)by(unfold Ya;rewrite Lu;exact I).
destruct(YcU _ _ _ _ Next)as(x & A & ->);rewrite(Ybc _ _ _ _ Iu)in A;injection A as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lu;auto.
Qed.
Lemma Yhtf {F} rhs fuel:forall i(s t:state 64 F)base,
(i+fuel=17)%nat ->Ya s(strlit "stp")base ->Ya s(strlit "i")(n2w(8*N.of_nat i)) ->
evaluate(While absorb_guard(Ycer rhs),s)=(None,t) ->
Ya t(strlit "stp")base /\Yva(keccak_lanes base)(memory s)(memory t).
Proof.
induction fuel as[|fuel IH];intros i s t base Count B I E.
- assert(i=17%nat)by lia;subst i;rewrite evaluate_eqn in E;cbn[evaluate_body absorb_guard eval local_arg]in E;rewrite I in E.
change((@None(result 64),s)=(None,t))in E;injection E as <-;split;[exact B|intros a _;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s absorb_guard)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as <-;split;[exact B|intros a _;reflexivity]].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycer rhs,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yaod(Ycer rhs)eq_refl(dec_clock s)u _ Body)as Flow;destruct r;contradiction || discriminate E. }
destruct(Yhte rhs(dec_clock s)u base _ B I Body)as(Bu & Iu & Clean).
rewrite word_add_n2w in Iu;replace(8*N.of_nat i+8)with(8*N.of_nat(S i))in Iu by(rewrite Nat2N.inj_succ;lia).
destruct(IH(S i)u t base ltac:(lia)Bu Iu E)as(Bt & Later).
split;[exact Bt|intros a Out;rewrite(Later a Out);apply Clean;intro Eq;apply Out].
exists(8*N.of_nat i);split;[unfold keccak_lane_offsets;apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia]|exact Eq].
Qed.

Import Qh2 Qav.
Theorem Yhtb {F} (s t:state 64 F)base ret:
code s=Yi ->Ya s(strlit "stp")base ->evaluate(absorb,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame D Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(branch:=If YcGh(While absorb_guard Ycfn)(While absorb_guard YcEy)).
change(evaluate(Seq branch YcGg,entry)=(Some(panSem.Return ret),last))in Body.
destruct(Ydl branch YcGg entry last ret(fun a b rv R=>Ywh branch eq_refl a b _ R)Body)as(u & Loop & Tail).
assert(P:Ya entry(strlit "stp")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "stp")base /\Yva(keccak_lanes base)(memory entry)(memory u)).
{ unfold branch in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;destruct(eval entry YcGh)as[[[w]| |]|];try discriminate Loop.
destruct(negb _)in Loop;[rewrite(proj1 absorb_writes_checked)in Loop|rewrite(proj2 absorb_writes_checked)in Loop];
exact(Yhtf _ 17 0 entry u base eq_refl P I Loop). }
destruct A as(Pu & W).
destruct(Yp5 _ _ _ _ _ _ Tail)as(args & pc & ls & sh & val & mid & Args & L & Perm & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu in Args;injection Args as <-.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C).
assert(Fn:FLOOKUP Yi(strlit "keccak_f1600")=Some([(strlit "stp",One)],(Yh guestFn_keccak_f1600,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
eapply(permutation_frame(set_locals(FEMPTY |++ [(strlit "stp",ValWord base)])(dec_clock u))mid base val);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Perm|exact D|].
exact(Y1c frame _ _ _ W D Own).
Qed.
End QaSg.

Module QaSU.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Lemma YdYz {F} (s t:state 64 F)e1 e2 base:
code s=Yi ->eval s e1=Some(ValWord base) ->
evaluate(discard "keccak_absorb_block"[e1;e2],s)=(None,t) ->
forall frame,Yh8(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame Sep Own;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in A;rewrite B in A;destruct(eval s e2)as[blk|];[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(absorb,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>refine(Yhtb st mid base rv C _ Run frame Sep Own)end.
Unshelve. unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ylhy {F} (s:state 64 F)n i:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+136<dimword 64 ->
eval s(fst(fst YbHJ))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybc _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+136)),(N.leb_spec(i+136)n);try lia;reflexivity.
Qed.

Theorem Yh7w {F} (s t:state 64 F)base n i:
code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "stp")base ->i<=n ->n+136<dimword 64 ->evaluate(YXF,s)=(None,t) ->
exists blocks,let end_:=i+136*blocks in
Ya t(strlit "i")(n2w end_) /\end_<=n /\n-end_<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,Yh8(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(n-i)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> C Nw I B Le Fit E;unfold YXF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ylhy s n i Nw I Le Fit)in E;destruct(N.leb_spec(i+136)n)as[More|Done].
2:{ injection E as <-;exists 0;cbn zeta;replace(i+136*0)with i by lia;split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ywh hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YEy])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(v & Call & Next).
pose proof(Yhv _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(YcU _ _ _ _ Next)as(w & V & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(IH(n-(i+136))ltac:(lia)next t(i+136)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)
ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)Inext
ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k & Id & Bound & Small & Later & Keep).
exists(1+k);cbn zeta;replace(i+136*(1+k))with(i+136+136*k)by lia.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YdYz(dec_clock s)v(local_arg "stp")YEy base C B Call frame D Own).
Qed.
End QaSU.

Module Qee.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Definition YnM(base size:N):footprint:=fun a=>w2n a<base+size /\ base<w2n a+8.
Lemma YaHj {F} (s t:state 64 F)base size:
YdA s t base size ->forall frame,
Yh8(cells frame)(YnM base size) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros W frame;apply Y1c;intros a Outside;apply W;unfold YnM in Outside;lia.
Qed.
Lemma copy_call_range {F} (s t:state 64 F)dst src len base n :
code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n base+n<=dimword 64 ->
evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->YdA s t(w2n base)n.
Proof.
intros C D N Fit Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,N in Args;destruct(eval s src)as[v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>refine(YVH st mid base n rv _ _ Fit Room R)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Fixpoint digest_store_check(p:prog 64):bool:=match p with
|panLang.Store a(panLang.Load One _)=>match YyK(strlit "out")a with Some k=>k<=?24|_=>false end
|Seq a b=>digest_store_check a && digest_store_check b
|_=>false end.
Lemma Yit9 {F} p:digest_store_check p=true ->forall(s t:state 64 F)out,
Ya s(strlit "out")out -> w2n out+32<=dimword 64 ->evaluate(p,s)=(None,t) ->
locals t=locals s /\YdA s t(w2n out)32.
Proof.
induction p;cbn[digest_store_check];intro Ch;try discriminate Ch;intros s t out D Fit E.
- destruct e0;try discriminate Ch;destruct s0;try discriminate Ch.
destruct(YyK _ _)as[off|]eqn:A;[|discriminate Ch];apply N.leb_le in Ch.
destruct(Yuk _ _ _ _ E)as(v & V);destruct(Yhm _ _ _ V)as(w & ->).
destruct(YbE _ _ _ _ _ _(YamU _ _ _ _ _ A D)V E)as(_ & _ & Keep).
split;[exact(proj1(Ybi _ _ _ _ E))|intros a Outside;apply Keep;intro Eq;subst a;rewrite Yq in Outside by lia;lia].
- apply andb_true_iff in Ch as(Left & Right);destruct(Ya3 _ _ _ _ E)as(u & Part & Tail).
destruct(IHp1 Left _ _ _ D Fit Part)as(Lu & A).
destruct(IHp2 Right _ _ out ltac:(unfold Ya;rewrite Lu;exact D)Fit Tail)as(Lt & B).
split;[congruence|intros a Outside;rewrite(B a Outside);exact(A a Outside)].
Qed.
Definition YcOq:=match hash_tail with Seq _(Seq _(Seq _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YfPJ:=match YcOq with If _ a _=>a|_=>panLang.Skip end.
Example digest_store_sites:digest_store_check YfPJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiua {F} (s t:state 64 F)out:
code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(YcOq,s)=(None,t) ->forall frame,Yh8(cells frame)(YnM(w2n out)32) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C D Room E;apply YaHj.
change(evaluate(If(match YcOq with If g _ _=>g|_=>panLang.Const(n2w 0)end)YfPJ
(discard "memcpy"[local_arg "out";local_arg "stp";panLang.Const(n2w 32)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(proj2(Yit9 _ digest_store_sites s t out D Room E))|].
apply(copy_call_range _ _(local_arg "out")(local_arg "stp")(panLang.Const(n2w 32))out 32 C D eq_refl ltac:(vm_compute;reflexivity)Room E).
Qed.
End Qee.

Module Qmj.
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
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import QoA.
Import Qex QaY Qol QaA0 QiC.
Import Qmq QaB Qa0.
Import Q1f Qna.
Fixpoint ends_in_return(p:prog 64):bool:=match p with panLang.Return _=>true|Seq _ b=>ends_in_return b|_=>false end.
Lemma YdSJ {F} p:ends_in_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intros Q st t E;try discriminate Q.
- destruct(Ya3 _ _ _ _ E)as(u & _ & Tail);exact(IHp2 Q u t Tail).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma Y3u {F} (s t:state 64 F)g early later val:
ends_in_return early=true ->evaluate(Seq(If g early panLang.Skip)later,s)=(Some(panSem.Return val),t) ->
exists w,eval s g=Some(ValWord w) /\
(if bool_decide(w=n2w 0)then evaluate(later,s)else evaluate(early,s))=(Some(panSem.Return val),t).
Proof.
intros Ends Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;
cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
exists w;split;[reflexivity|];destruct(bool_decide(w=n2w 0));cbn[negb]in Run.
- rewrite(evaluate_eqn panLang.Skip)in Run;exact Run.
- destruct(evaluate(early,s))as[[r|]u]eqn:A;[exact Run|exfalso;exact(YdSJ _ Ends s u A)].
Qed.
Definition Ycym(tag len:word 64):word 64:=
if bool_decide(tag=n2w 0)then n2w 33 else if(len<+n2w 32)%w then len else n2w 33.
Definition Y6q(child tag len:word 64):word 64:=if bool_decide(child=n2w 0)then n2w 1 else Ycym tag len.
Lemma YcGa {F} (s:state 64 F)key a w:
Ya s key a ->eval s(Cmp Equal(Var Local key)(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros A;cbn[eval];rewrite A;cbn[ValWord word_cmp];destruct(bool_decide(a=n2w 0));intros[= <-];reflexivity.
Qed.
Lemma YfkU {F} (s:state 64 F)key base off a w:
Ya s key base ->memory s(base+n2w off)%w=panSem.Word a ->
eval s(Cmp Equal(panLang.Load One(increment key(n2w off)))(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros Base Cell G;change(match eval s(panLang.Load One(increment key(n2w off)))with
|Some(Val(Word x))=>Some(ValWord(if word_cmp Equal x(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord w))in G.
destruct(eval s(panLang.Load One(increment key(n2w off))))as[[[v]| |]|]eqn:Read;try discriminate G.
rewrite(YbGP s key base off a v Base Cell Read)in G;cbn[word_cmp]in G;destruct(bool_decide(a=n2w 0));injection G as <-;reflexivity.
Qed.

Ltac reference_prefix C Child Tag Run Rest :=
let w1 := fresh "w1" in let G1 := fresh "G1" in let R1 := fresh "R1" in let w2 := fresh "w2" in let G2 := fresh "G2" in let R2 := fresh "R2" in let Tag0 := fresh "Tag0" in let mid := fresh "mid" in let Guard := fresh "Guard" in
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,?st)=_ =>
destruct(Y3u st _ g p q _ eq_refl Run)as(w1 & G1 & R1)end;
rewrite(YcGa _ _ _ _ Child G1)in R1;
unfold Y6q;
lazymatch type of Child with Ya _ _ ?c=>destruct(bool_decide(c=n2w 0))eqn:IsZero end;
[lazymatch type of R1 with context[evaluate(?p,_)]=>let E:=fresh in
pose proof R1 as E;cbn[negb]in E;lazymatch type of E with evaluate(?a,_)=_=>exact(YczE(n2w 1)a eq_refl _ _ _ E)end end|];
cbn[negb]in R1;
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,?st)=_ =>
destruct(Y3u st _ g p q _ eq_refl R1)as(w2 & G2 & R2)end;
lazymatch type of Tag with memory ?st ?c=panSem.Word ?tag =>
assert(Tag0:memory st(c+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag);
rewrite(YfkU st _ c 0 tag w2 Child Tag0 G2)in R2;
unfold Ycym;destruct(bool_decide(tag=n2w 0))eqn:IsHash end;
cbn[negb]in R2;
[lazymatch type of R2 with evaluate(?p,_)=_=>exact(YczE(n2w 33)p eq_refl _ _ _ R2)end|];
lazymatch type of R2 with evaluate(Seq ?p ?q,?st)=_=>destruct(Ydl p q _ _ _(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)R2)as(mid & Guard & Rest)end;
apply YMq in Guard;[subst mid|exact C].
Theorem Ygn6 {F} (s t:state 64 F)child tag len ret:code s=Yi ->
Ya s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(Yh guestFn_node_ref_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y6q child tag len).
Proof.
intros Code Child Tag Len Run;cbv[Yh guestFn_node_ref_len body]in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & last & Read & Check & _).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(YbGP s _ child 16 len w Child Len Read)as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in *;
destruct(Y3u entry _ g p q _ eq_refl Check)as(result & G & Out)end.
assert(W:Ya entry(strlit "rl")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite W in G;cbn[ValWord word_cmp]in G;destruct((len<+n2w 32)%w);injection G as <-.
- change(evaluate(panLang.Return(Var Local(strlit "rl")),entry)=(Some(panSem.Return ret),last))in Out.
apply Yuw in Out;change(FLOOKUP(locals entry)(strlit "rl")=Some ret)in Out;rewrite W in Out;now injection Out.
- change(evaluate(panLang.Return(panLang.Const(n2w 33)),entry)=(Some(panSem.Return ret),last))in Out;apply Yuw in Out;now injection Out.
Qed.

Theorem Yhsz {F} (s t:state 64 F)child tag len ret:code s=Yi ->
Ya s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y6q child tag len).
Proof.
intros Code Child Tag Len Run;cbv[Yh guestFn_node_write_ref body]in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(ptr & after & _ & Next & _).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v & last & Read & Check & _).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in * end.
assert(Ptr:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(YbGP saved _ child 16 len w Ptr Len Read)as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in *;
destruct(Y3u entry _ g p q _ eq_refl Check)as(result & G & Out)end.
assert(W:Ya entry(strlit "rl")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite W in G;cbn[ValWord word_cmp]in G;destruct((len<+n2w 32)%w);injection G as <-.
- cbn[bool_decide]in Out || idtac.
lazymatch type of Out with context[evaluate(Seq ?p(panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p(panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last))in Out;
destruct(YaB p _ _ _ _ eq_refl Out)as(u & Copy & Ret);
pose proof(Ybl(strlit "rl")p eq_refl _ _ _ Copy I)as Kept end.
apply Yuw in Ret;change(FLOOKUP(locals u)(strlit "rl")=Some ret)in Ret;rewrite Kept,W in Ret;now injection Ret.
- lazymatch type of Out with context[evaluate(DecCall ?k ?sh ?f ?es ?p,_)] =>
change(evaluate(DecCall k sh f es p,entry)=(Some(panSem.Return ret),last))in Out end.
destruct(Ya8 _ _ _ _ _ _ _ _ Out)as(args & pc & ls & sh & h & u1 & u2 & _ & _ & _ & Tail & _).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(YczE(n2w 33)p eq_refl _ _ _ Tail)end.
Qed.
End Qmj.

Module Qff.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Definition YxZ frame(st pad out:word64) :=
Yh8(cells frame)(YnM(w2n st)200) /\
Yh8(cells frame)(YnM(w2n pad)136) /\
Yh8(cells frame)(YnM(w2n out)32).
Lemma YdCI frame st:
w2n st+200<=dimword 64 -> Yh8(cells frame)(YnM(w2n st)200) ->
Yh8(cells frame)(keccak_lanes st).
Proof.
intros Room D a H(off & In & ->);apply(D _ H);unfold keccak_lane_offsets in In;apply in_map_iff in In as(i & <- & Inside).
apply in_seq in Inside;unfold YnM;rewrite Yq by lia;lia.
Qed.
Definition Yee7 e v:=panLang.StoreByte e v:prog 64.
Lemma YhgJ {F} (s t:state 64 F)e v addr(pad:word64):
eval s e=Some(ValWord addr) ->w2n pad<=w2n addr<w2n pad+136 ->evaluate(Yee7 e v,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall frame,Yh8(cells frame)(YnM(w2n pad)136) ->
holds frame(memory s) ->holds frame(memory t).
Proof. intros A Bound E;destruct(YDQ _ _ _ _ _ _ _ A Bound E)as(L & G & W);split;[exact L|split;[exact G|apply YaHj,W]]. Qed.
Definition Yfdy:exp 64:=Op Add[Ya4I;local_arg "rem"].
Definition YhgI:exp 64:=Op Add[Ya4I;panLang.Const(n2w 135)].
Definition YlvC:exp 64:=Op Or[LoadByte YhgI;panLang.Const(n2w 128)].
Definition Ygf6:=discard "keccak_absorb_block"[local_arg "stp";Ya4I].
Definition YfXY:=Seq YcOq(panLang.Return(panLang.Const(n2w 0))).
Theorem Yj15 {F} (s t:state 64 F)st pad out rem ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "rem")(n2w rem) ->
rem<136 ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_tail,s)=(Some(panSem.Return ret),t) ->forall frame,YxZ frame st pad out ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Rs Rp Ro E frame(Fs & Fp & Fo)Own.
set(tag1:=Yee7 Yfdy(panLang.Const(n2w 1)));set(tag2:=Yee7 YhgI YlvC).
change(evaluate(Seq tag1(Seq tag2(Seq Ygf6 YfXY)),s)=(Some(panSem.Return ret),t))in E.
destruct(Ydl tag1 _ s t ret(fun a b v R=>YY6 tag1 eq_refl a b _ R)E)as(u & T1 & Rest).
assert(A:eval s Yfdy=Some(ValWord(pad+n2w rem)%w)).
{ unfold Yfdy,Ya4I,local_arg;cbn[eval extra.OPT_MMAP];rewrite Pad,Rem;change(Some(ValWord(pad+(n2w rem+n2w 0))%w)=Some(ValWord(pad+n2w rem)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YhgJ _ _ _ _ _ pad A ltac:(rewrite Yq by lia;lia)T1)as(Lu & Gu & Keep1).
destruct(Ydl tag2 _ u t ret(fun a b v R=>YY6 tag2 eq_refl a b _ R)Rest)as(z & T2 & Tail).
assert(Pu:FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite Gu;exact Pad).
pose proof(Ydy u _ _ 135 Pu)as Addr.
destruct(YhgJ _ _ _ _ _ pad Addr ltac:(rewrite Yq by lia;lia)T2)as(Lz & Gz & Keep2).
destruct(YaB Ygf6 YfXY z t ret eq_refl Tail)as(v & Abs & End).
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ T2),(evaluate_code_invariant _ _ _ _ T1);exact C).
assert(Sz:eval z(local_arg "stp")=Some(ValWord st))by(cbn[eval local_arg];rewrite Lz,Lu;exact St).
pose proof(YdYz z v(local_arg "stp")Ya4I st Cz Sz Abs frame(YdCI frame st Rs Fs)
(Keep2 frame Fp(Keep1 frame Fp Own)))as Final.
destruct(YaB YcOq _ v t ret eq_refl End)as(last & W & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
refine(Yiua v last out(eq_trans(evaluate_code_invariant _ _ _ _ Abs)Cz)_ Ro W frame Fo Final).
unfold Ya;rewrite(Yhv _ _ _ _ Abs),Lz,Lu;exact Out.
Qed.
End Qff.

Module QaWA.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Import Qff Qat.
Lemma Ydnn {F} (s t:state 64 F)dst size(base:word64) :
code s=Yi ->eval s dst=Some(ValWord base) ->
size+32<dimword 64 ->YzR(YzR 0 size 32)size 8=size ->
aligned 3 base ->w2n base+size<=dimword 64 ->
evaluate(discard "memzero"[dst;panLang.Const(n2w size)],s)=(None,t) ->
globals t=globals s /\ YdA s t(w2n base)size.
Proof.
intros C D Fit End Al Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D in Args;injection Args as <-.
destruct(Y2T s mid size base pc ls sh rv Fit End C L Al Room R)as(G & W).
split;[exact G|intros a Sep;apply W;unfold YwE;lia].
Qed.
Theorem Yj13 {F} (s t:state 64 F)st pad out rem ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "rem")(n2w rem) ->
rem<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Seq YcuP(Seq YcMj hash_tail),s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Al Rs Rp Ro E frame P Own.
destruct(YaB YcuP _ s t ret eq_refl E)as(u & Clear & Rest).
destruct(YaB YcMj _ u t ret eq_refl Rest)as(v & Copy & Tail).
destruct(Ydnn s u Ya4I 136 pad C Pad eq_refl eq_refl Al Rp Clear)as(Gu & Wu).
pose proof(Yhv _ _ _ _ Clear)as Lu.
pose proof(Yhv _ _ _ _ Copy)as Lv.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Clear);exact C).
assert(Pu:eval u Ya4I=Some(ValWord pad))by(cbn[Ya4I eval];rewrite Gu;exact Pad).
assert(Ru:eval u(local_arg "rem")=Some(ValWord(n2w rem)))by(cbn[local_arg eval];rewrite Lu;exact Rem).
pose proof(Qee.copy_call_range u v _ _ _ pad rem Cu Pu Ru ltac:(change(rem+32<18446744073709551616);lia)ltac:(lia)Copy)as Wv.
pose proof(YbD(strlit "keccak_pad")_(@Ybw F _ 4)YcMj eq_refl u v None Cu Copy)as Gv.
apply(Yj15 v t st pad out rem ret);try assumption.
- rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu.
- rewrite Gv,Gu;exact Pad.
- unfold Ya;rewrite Lv,Lu;exact St.
- unfold Ya;rewrite Lv,Lu;exact Out.
- unfold Ya;rewrite Lv,Lu;exact Rem.
- apply(YaHj u v _ _ Wv);[intros a H[A B];apply(proj1(proj2 P)a H);unfold YnM;lia|].
exact(YaHj s u _ _ Wu frame(proj1(proj2 P))Own).
Qed.
End QaWA.

Module Qrn.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Import Qff Qat.
Import QaWA QN.
Lemma Yexx {F} (s t:state 64 F)st pad out n i ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->
i<=n ->n<dimword 64 ->n-i<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yb8N,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw I Le Fit Small Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value & last & V & Body & ->).
cbn[eval extra.OPT_MMAP local_arg]in V;rewrite Nw,I in V.
change(Some(ValWord(n2w n-n2w i)%w)=Some value)in V;injection V as <-.
assert(D:(n2w n-n2w i:word64)%w=n2w(n-i)).
{ rewrite <- (n2w_w2n(n2w n-n2w i:word64)%w)at 1.
rewrite word_sub_w2n;[|apply WORD_LS];rewrite !w2n_n2w,!N.mod_small by lia;auto. }
rewrite D in Body;refine(Yj13(set_var(strlit "rem")(ValWord(n2w(n-i)))s)last st pad out(n-i)ret C Pad _ _ _ Small Al Rs Rp Ro Body frame P Own).
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[exact St|exact Out|reflexivity].
Qed.
Lemma Yi91 {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ybfq,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & last & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(Ydl YXF Yb8N entry last ret(fun a b v R=>Ywh YXF eq_refl a b _ R)Body)as(u & Loop & Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh7w entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks & Idx & Le & Small & Other & W).
pose proof(YbD(strlit "keccak_pad")_(@Ybw F _ 6)YXF eq_refl entry u None C Loop)as Gu.
refine(Yexx u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YdCI frame st Rs(proj1 P))Own).
Qed.
Theorem YgeN {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yt1,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change Yt1 with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ybgp Ybfq))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value & last & V & Body & ->).
cbn[eval]in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in *.
destruct(YaB Ybgp _ entry last ret eq_refl Body)as(u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ydnn entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu & W).
pose proof(Yhv _ _ _ _ Clear)as Lu.
refine(Yi91 u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YaHj entry u _ _ W frame(proj1 P)Own).
Qed.
End Qrn.

Module QAm.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qae Qaw QhD Qdw QN QQ QU QaM QJ QT Qag Qav QaB Qc2 Qaa Qa8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybux key size(tail:prog 64) :=
DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[Const(n2w size)]tail).




Import Qbl QA2 Qbc Qdr QZ.
Definition YaJV:=Yh guestFn_recover_sender_with_chain_id.
Definition Y6i:=Yh guestFn_recover_transaction_public_key.
Definition YgPu:=match YaJV with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YlvL:=Seq(StoreByte(loc "pk")(Const(n2w 4)))YgPu.
Definition YdNS:=match Y6i with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QAm.

Module QbY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QN Qae Qat QaM Qik.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yk2 key size:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w size)].
Lemma Yr6 {F} (s t:state 64 F)key size hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->size<dimword 64 ->evaluate(Yk2 key size,s)=(None,t) ->
let next:=Yaa hp(n2w size)in
w2n hp+size<=w2n next /\w2n next<=w2n Yy /\aligned 3 next /\
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp).
Proof.
intros C Hp Hi Fit E;unfold Yk2 in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK entry z _ _ C Bytes B)as(base & At & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
split;[exact Room|split;[exact Lim|split;[apply aligned_align|]]].
change((globals z |+ (key,ValWord hp))=((globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w size)))) |+ (key,ValWord hp)));rewrite G;reflexivity.
Qed.
Definition Yf91:=match Yh guestFn_keccak_init with Seq _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition YbY {F} (s:state 64 F) (st pad frontier:word 64):=
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=w2n pad /\w2n pad+136<=w2n frontier.
Theorem YgeV {F} (s t:state 64 F)hp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->evaluate(Yh guestFn_keccak_init,s)=(Some(panSem.Return ret),t) ->
let st:=Yaa hp(n2w 192)in let pad:=Yaa st(n2w 200)in let frontier:=Yaa pad(n2w 136)in
YbY t st pad frontier /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\w2n hp+192<=w2n st.
Proof.
intros C Hp Hi E st pad frontier.
change(evaluate(Seq(Yk2(strlit "keccak_rc")192)(Seq(Yk2(strlit "keccak_st")200)
(Seq(Yk2(strlit "keccak_pad")136)Yf91)),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB(Yk2(strlit "keccak_rc")192)_ s t ret eq_refl E)as(a & Rc & E1).
destruct(YaB(Yk2(strlit "keccak_st")200)_ a t ret eq_refl E1)as(b & State & E2).
destruct(YaB(Yk2(strlit "keccak_pad")136)_ b t ret eq_refl E2)as(c & Pad & End).
destruct(Yr6 s a _ 192 hp C Hp Hi eq_refl Rc)as(R1 & Hi1 & Al1 & G1).
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Rc)C).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord st))by(rewrite G1,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 a b _ 200 st Ca Ha Hi1 eq_refl State)as(R2 & Hi2 & Al2 & G2).
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ State)Ca).
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord pad))by(rewrite G2,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 b c _ 136 pad Cb Hb Hi2 eq_refl Pad)as(R3 & Hi3 & Al3 & G3).
assert(Cc:code c=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pad)Cb).
assert(G:globals t=globals c).
{ eapply(globals_check_sound(fun _=>false)_ Yf91 eq_refl c t _ Cc End).
Unshelve. intros f H;discriminate H. }
unfold YbY;rewrite G,G3,G2,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End QbY.

Module QnW.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Import Qff Qat.
Import QaWA QN.
Import Qrn QAm QDR Qdw Qfk Qam QtR QMr QaL Qae QhD Qdl.
Lemma YgeQ {F} (s t:state 64 F)src len dst st pad out n:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(YgeN entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YfnO:=discard "keccak256"[Op Add[local_arg "pubkey65";panLang.Const(n2w 1)];panLang.Const(n2w 64);local_arg "h"].
Definition YfnK:=discard "memcpy"[local_arg "out20";Op Add[local_arg "h";panLang.Const(n2w 12)];panLang.Const(n2w 20)].
Definition YbBW:=discard "heap_release"[local_arg "mark"].
Definition YhxJ:=Seq YfnO(Seq YfnK(Seq YbBW(panLang.Return(panLang.Const(n2w 0))))).


Theorem Yk6l {F} (s t:state 64 F)hp out st pad ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "out20")out ->w2n hp<=w2n Yy ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+20<=dimword 64 ->
evaluate(Yh guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad hp ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp St Pad Out Hi As Ap Rs Rp Ro E frame P D Own.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yet in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in * end.
assert(Bytes:Ya alloc(strlit "n")(n2w 32))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK alloc z1 _ tmp C Bytes Allocate)as(base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(Ch:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
assert(H:Ya entry(strlit "h")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Room32:w2n hp+32<=dimword 64)by(specialize(Room Hi);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room;pose proof(w2n_lt(Yaa hp(n2w 32)));lia).
change(evaluate(YhxJ,entry)=(Some(panSem.Return ret),t1))in E1.
destruct(YaB YfnO _ entry t1 ret eq_refl E1)as(u & Hash & E2).
assert(Sg:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact St).
assert(Pg:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact Pad).
assert(Own1:holds frame(memory entry))by(change(memory entry)with(memory z1);rewrite Mem1;exact Own).
pose proof(YgeQ entry u(Op Add[local_arg "pubkey65";panLang.Const(n2w 1)]) (panLang.Const(n2w 64)) (local_arg "h")st pad hp 64 Ch Sg Pg H eq_refl eq_refl As Ap Rs Rp Room32 Hash frame P Own1)as Hu.
destruct(YaB YfnK _ u t1 ret eq_refl E2)as(v & Copy & E3).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Ch).
assert(Ou:Ya u(strlit "out20")out)by(unfold Ya;rewrite(Yhv _ _ _ _ Hash);unfold entry,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
pose proof(Qee.copy_call_range u v(local_arg "out20") (Op Add[local_arg "h";panLang.Const(n2w 12)]) (panLang.Const(n2w 20))out 20 Cu Ou eq_refl eq_refl Ro Copy)as W.
pose proof(YaHj u v _ _ W frame D Hu)as Hv.
destruct(YaB YbBW _ v t1 ret eq_refl E3)as(z & Release & End).
destruct(YbI _ _ _ _ _ Release Logic.I)as(vs & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu).
assert(Saved:Ya v(strlit "mark")hp)by(unfold Ya;rewrite(Yhv _ _ _ _ Copy),(Yhv _ _ _ _ Hash);unfold entry,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Saved in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cv,YbfC in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(rel:=a)in * end.
assert(Arg:Ya rel(strlit "m")hp)by(unfold rel,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YeZu rel last hp rv Arg Run)as(_ & Mem).
destruct(Yly(set_locals(locals v)last)t1(panLang.Const(n2w 0)) (n2w 0)ret eq_refl End)as(-> & ->).
change(holds frame(memory last));rewrite Mem;exact Hv.
Qed.

Import QbY.
Corollary Yk6k {F} (s t:state 64 F)hp out st pad frontier ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
YbY s st pad frontier ->Ya s(strlit "out20")out ->
w2n hp<=w2n Yy ->w2n out+20<=dimword 64 ->
evaluate(Yh guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp(St & Pad & As & Ap & Left & Right)Out Hi Fit E frame Above Below D Own.
pose proof(w2n_lt frontier)as Bound.
refine(Yk6l s t hp out st pad ret C Hp St Pad Out Hi As Ap ltac:(lia)ltac:(lia)Fit E frame _ D Own).
unfold YxZ,Yh8,YnM;repeat split;intros a Cell[L R];
specialize(Above a Cell);specialize(Below a Cell);lia.
Qed.
End QnW.

Module QaJA.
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
Import QnW Qff QaL.
Definition YfyY:=match Yh guestFn_node_hash_cached with
|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem Yi0i {F} (s t:state 64 F)node dst st pad n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(Yle 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(YfyY,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=panSem.Word dst /\
forall frame,YxZ frame st pad dst ->~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Node Dst Len Fit As Ap Rs Rp Ro E.
lazymatch type of E with evaluate(?body,_)=_=>unfold YfyY in E end.
lazymatch type of E with evaluate(_,?src)=_=>change(evaluate(Seq(discard "keccak256"[Yle 8;Yle 16;Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),src)=(Some(panSem.Return ret),t))in E end.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl E)as(u & Hash & Tail);
pose proof(Ybl(strlit "node")p eq_refl s u _ Hash Logic.I)as LN;
pose proof(Ybl(strlit "h")p eq_refl s u _ Hash Logic.I)as LD end.
destruct(YcM _ _ _ _ _ _ Tail)as(v & Store & Done).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite LN;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite LD;exact Dst).
destruct(YbE u v _(Var Local(strlit "h"))_ dst(Ybc u _ _ _ Nu)Du Store)as(_ & W & Away).
pose proof(proj1(Ybi _ _ _ _ Store))as Lv.
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yly v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
intros frame Perm Sep Own;apply(holds_local frame(memory u));[intros a Ha;apply Away;intro Eq;subst a;contradiction|].
exact(YgeQ s u(Yle 8)(Yle 16)(Var Local(strlit "h"))st pad dst n C St Pad Dst Len Fit As Ap Rs Rp Ro Hash frame Perm Own).
Qed.
End QaJA.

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
Theorem YhTe {F} (s t:state 64 F)node hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Ya s(strlit "node")node ->eval s(Yle 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->
evaluate(Yh guestFn_node_hash_cached,s)=(Some(panSem.Return ret),t) ->
exists hash,ret=ValWord hash /\forall frame,(w2n hp+32<=w2n Yy ->YxZ frame st pad hp) ->
~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Node Len Size Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
destruct(Yhm _ _ _ Read)as(cached & ->).
lazymatch type of Body with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;
destruct(Y3u entry last g early later ret eq_refl Body)as(w & G & More)end.
assert(K:Ya entry(strlit "cached")cached)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Z;injection G as <-.
- lazymatch type of More with context[evaluate(Seq ?guard(DecCall ?key ?sh ?fn ?args ?tail),_)] =>
change(evaluate(Seq guard(DecCall key sh fn args tail),entry)=(Some(panSem.Return ret),last))in More;
destruct(Ydl guard _ _ _ _(fun a b v R=>Ywh guard eq_refl a b(Some(panSem.Return v))R)More)as(mid & Test & AllocBody)end.
apply YMq in Test;[subst mid|exact(proj1 Map)].
destruct(Ya8 _ _ _ _ _ _ _ _ AllocBody)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite(proj1 Map)in L.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
apply(YdK _ _(n2w 32)_)in Alloc;[|exact(proj1 Map)|exact A].
destruct Alloc as(p & Gp & Room & Lim & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Fit);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(out:=st)in Tail end.
assert(Keys:Ya out(strlit "node")node /\Ya out(strlit "h")hp).
{ unfold out,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Ost:FLOOKUP(globals out)(strlit "keccak_st")=Some(ValWord st))by(change(globals out)with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact St).
assert(Opad:FLOOKUP(globals out)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals out)with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact Pad).
assert(LenOut:eval out(Yle 16)=Some(ValWord(n2w n))).
{ rewrite(Y1k s out node 16 Node(proj1 Keys)Dz);[exact Len|exact(f_equal(fun m=>m(node+n2w 16)%w)Mem)]. }
destruct(Yi0i out fin node hp st pad n ret(eq_trans Cz(proj1 Map))Ost Opad(proj1 Keys)(proj2 Keys)
LenOut Size As Ap Rs Rp ltac:(pose proof(w2n_lt Yy);lia)Tail)as(-> & W & Keep).
exists hp;split;[reflexivity|];intros frame Perm Sep Own;apply(Keep frame(Perm ltac:(lia))Sep).
change(holds frame(memory z));rewrite Mem;exact Own.
- change(evaluate(panLang.Return(Var Local(strlit "cached")),entry)=(Some(panSem.Return ret),last))in More.
destruct(Yly entry last(Var Local(strlit "cached"))cached ret K More)as[-> ->].
exists cached;split;[reflexivity|intros;assumption].
Qed.
End QaYv.
