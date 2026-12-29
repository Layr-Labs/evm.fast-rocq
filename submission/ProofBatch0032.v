From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0029 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0031 ProofBatch0030 ProofBatch0023 ProofBatch0024 ProofBatch0026 ProofBatch0020.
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

Module Qa8X.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C Qa8N QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2.
Import Qfu Qhq ProtectedGlobal.
Import Qa8S Qa8V Qa8W QpE.
Example begin_stores_keep_hp:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")0)YbEo=true.
Proof. reflexivity. Qed.
Theorem YbHr {F} (s t:state 64 F)fr node hp fp sp kind ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
eval s YbEr=Some(ValWord kind) ->(kind=n2w 1 \/kind=n2w 2) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yz.
Proof.
intros M P Ord Fr Node Tag Which Run;destruct(YbHi s t fr node kind ret Fr Node Tag Which Run)as
(entry&mid&last&Prep&Stores&Out&Mem&G&D&BE&C&Ne&K&Fm&Go).
assert(Me:mapped entry)by(split;[rewrite C;apply M|rewrite D;apply M]).
destruct(YbHq entry mid hp fp sp Me ltac:(unfold YaL;rewrite G;exact P)Ord Prep)as(next&Next&Bounds).
exists next;split;[rewrite Go;rewrite(YbG _ _(Ybx _ 0)YbEo begin_stores_keep_hp mid last _(eq_trans(evaluate_code_invariant _ _ _ _ Prep)(proj1 Me))Stores);exact Next|exact Bounds].
Qed.
End Qa8X.

Module Qa8Y.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M.
Theorem YbHs {F} (s t:state 64 F)node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->
Ya s(strlit "hl")(n2w(Ykr payload)) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
YpK s compact clen cf ->YpK s value vlen vf ->
eval s(Ykg 48)=Some(ValWord value) ->eval s(Ykg 56)=Some(ValWord vlen) ->
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=YoG clen cf+YoG vlen vf ->
evaluate(YbEy,s)=(Some(panSem.Return ret),t) ->
let bytes:=Ykr payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yz/\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Hl Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E bytes.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Alloc&Run& ->).
assert(Add:eval s YbEx=Some(ValWord(n2w bytes))).
{ unfold YbEx;cbn[eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(Ykr payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Map),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D&_&BE&_).
pose proof(YQ _ _ _ _ Alloc Map)as Mz.
apply(YdT _ _(n2w bytes)_)in Alloc;[|exact(proj1 Map)|reflexivity].
destruct Alloc as(base&Gp&Space&Limit& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Gp;rewrite Hp in Gp;injection Gp as<-.
specialize(Space Fit);assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbH5 payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")hp/\
Ya entry(strlit "hl")(n2w(Ykr payload)) /\Ya entry(strlit "payload")payload/\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&Ke&Buf&He&Pa&Co&Le).
assert(Fir:forall ptr n f,YpK s ptr n f ->YpK entry ptr n f).
{ intros;apply(Y45 s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(Ykg i)=eval s(Ykg i)).
{ intro;apply(YXw s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(B:w2n hp+bytes<=w2n Yz)by lia.
assert(Room:w2n hp+Ykr payload+YoG clen cf+128<dimword 64).
{ change(w2n Yz)with 2952790016 in B;change(dimword 64)with 18446744073709551616;unfold bytes in B;lia. }
destruct(YbHZ entry fin node hp payload compact clen cf value vlen vf ret Mz Ne Ke Buf He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48)Ptr) (eq_trans(Field 56)Size)Sep CS VS Room Run)
as(-> &Cache&Count&Away).
assert(Eq:Ykr payload+YoG clen cf+YoG vlen vf=bytes)by(unfold bytes;lia).
rewrite Eq in Count;split;[reflexivity|split;[exact Cache|split;[exact Count|split;[exact B|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away.
- exact(f_equal(fun m=>m a)Mem).
- intro Same;subst a;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
- intro Same;subst a;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
- right;unfold bytes in B;lia.
Qed.
End Qa8Y.

Module Qa8Z.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qa8Y Qa84 QnD QbJ Qa88 QoE QfI.
Theorem YbHt {F} (s t:state 64 F)node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->
Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
YpK s compact clen cf ->YpK s value vlen vf ->
eval s(Ykg 48)=Some(ValWord value) ->eval s(Ykg 56)=Some(ValWord vlen) ->
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=YoG clen cf+YoG vlen vf ->
evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->
let bytes:=Ykr payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yz/\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y3z F(Yh guestFn_rlp_list_header_len)).
{ apply(YSG(arithmetic_function 4) (Yta 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbGz(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YQ _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\
Ya entry(strlit "hl")(n2w(Ykr payload)) /\Ya entry(strlit "payload")payload/\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&Ke&He&Pa&Co&Le).
assert(Fir:forall ptr n f,YpK s ptr n f ->YpK entry ptr n f).
{ intros;apply(Y45 s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(Ykg i)=eval s(Ykg i)).
{ intro;apply(YXw s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(globals entry)with(globals z);rewrite Gl;exact Hp).
destruct(YbHs entry fin node hp payload compact clen cf value vlen vf ret Mz H Fit Ne Ke He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48)Ptr) (eq_trans(Field 56)Size)Sep Before CS VS PS Sum Run)
as(Zero&Cache&Count&Bound&Away).
split;[exact Zero|split;[exact Cache|split;[exact Count|split;[exact Bound|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away by exact High;exact(f_equal(fun m=>m a)Mem).
Qed.
End Qa8Z.

Module Qa8a.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qa8Y Qa84 QnD QbJ Qa88 QoE QfI Qa8Z Qoj Qp9 Qn3 Qp4.
Lemma YFa {F} (s:state 64 F)key base slot w v:
Ya s key base ->memory s(base+n2w slot)%w=panSem.Word w ->
eval s(panLang.Load One(increment key(n2w slot)))=Some v ->v=ValWord w.
Proof.
intros P M Read;destruct(Yg0 _ _ _ Read)as(got& ->).
rewrite(YbF2 _ _ _ _ _ _ P M Read);reflexivity.
Qed.
Lemma YbHu {F} (s t:state 64 F)tag p:tag=2 \/tag=3 ->Ya s(strlit "k")(n2w 1) ->
evaluate(YCg tag p,s)=(None,t) ->t=s.
Proof.
intros Tag K Run;rewrite evaluate_eqn in Run;cbn[YCg evaluate_body eval]in Run;rewrite K in Run.
destruct Tag as[->| ->];change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.
Theorem YbHv {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
YpK s compact clen cf ->YpK s value vlen vf ->
eval s(Ykg 48)=Some(ValWord value) ->eval s(Ykg 56)=Some(ValWord vlen) ->
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=YoG clen cf+YoG vlen vf ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let bytes:=Ykr payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yz/\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YFa s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YFa st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YCg 2 YUy)(Seq(YCg 3 YUc)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 2 YUy)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\
Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbHu _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(Ydq _ _ _ _ _(fun a b v R=>YuI(YCg 3 YUc)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbHu _ _ _ _(or_intror eq_refl)K Branch)as ->.
assert(Fi:forall i,eval entry(Ykg i)=eval s(Ykg i))by(intro;apply(YXw s entry node i Node Ne);reflexivity).
exact(YbHt entry last node hp payload compact clen cf value vlen vf ret Map Hp Fit Ne K Pa Co Cl CF VF
(eq_trans(Fi 48)Ptr) (eq_trans(Fi 56)Size)Sep Before CS VS PS Sum Header).
Qed.
End Qa8a.

Module Qa8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr.
Definition YEJ:=match Y68 with Seq p _=>p|_=>panLang.Skip end.
Example scratch_after_finish:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)YEJ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbHw m m' low q rest:
packed_rlp_links m low(q::rest) ->(forall p,In p(q::rest) ->m' p=m p) ->
m' q=panSem.Word(YEi rest) /\packed_rlp_links m' low rest.
Proof.
intros(Base&NZ&Link&Tail)Same;split;[rewrite Same by(left;reflexivity);exact Link|].
assert(Keep:forall chain bound,packed_rlp_links m bound chain ->(forall p,In p chain ->m' p=m p) ->
packed_rlp_links m' bound chain).
{ induction chain as[|h tl IH];intros bound H Stable;[exact H|];destruct H as(Lo&Valid&Parent&Rem).
split;[exact Lo|split;[exact Valid|split;[rewrite Stable by(left;reflexivity);exact Parent|]]].
apply(IH _ Rem);intros;apply Stable;right;assumption. }
assert(Saved:packed_rlp_links m' (w2n q+48)rest)by(apply(Keep _ _ Tail);intros;apply Same;right;assumption).
eapply(YbFm m' m' rest(w2n q+48)low ltac:(lia)Saved);auto.
Qed.
Lemma YbHx {F} (s t:state 64 F)sp q rest:
code s=Yi ->YmR s sp(q::rest) ->
(forall mid,evaluate(YEJ,s)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory s p) ->
evaluate(Y68,s)=(None,t) ->YmR t sp rest/\YbFi sp sp(q::rest)rest.
Proof.
intros C(Sp&Low&Top&Links)Protect Run;destruct(Ya4 _ _ _ _ Run)as(mid&Finish&Pop).
change(evaluate(YEJ,s)=(None,mid))in Finish.
pose proof(YbG(strlit "scratch_ptr")_(Ybx _ 16)YEJ scratch_after_finish s mid _ C Finish)as Scratch.
destruct(YbHw _ _ _ _ _ Links(Protect _ Finish))as(Parent&Saved).
assert(Tm:Ya mid YbJ q)by(unfold Ya;rewrite(Ybk YbJ YEJ eq_refl _ _ _ Finish Logic.I);exact Top).
destruct(YcX _ _ _ _ Pop)as(value&Read& ->).
assert(V:value=ValWord(YEi rest)).
{ change(eval mid(panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 0)]))=Some value)in Read.
apply(YQj mid q 0(YEi rest)value Tm);[rewrite(proj1 WORD_ADD_0);exact Parent|exact Read]. }
subst value;split;[split;[rewrite<-Sp;exact Scratch|split;[exact Low|split;[unfold YbJ,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Saved]]]|right;exists q;split;[reflexivity|lia]].
Qed.
End Qa8b.

Module Qa8c.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qa8Y Qa84 QnD QbJ Qa88 QoE QfI Qa8Z Qoj Qp9 Qn3 Qp4 Qa8a Qa8b QmB Qpi Qh1 Qfw.
Lemma YbHy m low frames:packed_rlp_links m low frames ->
forall a,In a frames ->low<=w2n a.
Proof.
revert low;induction frames as[|p rest IH];intros low Links a Member;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Member as[<-|InTail];[exact Base|specialize(IH _ Tail a InTail);lia].
Qed.
Definition YbHz {F} (s:state 64 F)fr node:=exists hp payload compact clen cf value vlen vf,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n Yz/\memory s node=panSem.Word(n2w 1) /\
memory s(fr+n2w 40)%w=panSem.Word payload/\memory s(fr+n2w 24)%w=panSem.Word compact/\memory s(fr+n2w 32)%w=panSem.Word clen/\
YpK s compact clen cf/\YpK s value vlen vf/\memory s(node+n2w 48)%w=panSem.Word value/\
memory s(node+n2w 56)%w=panSem.Word vlen/\ memaddrs s(node+n2w 48)%w/\memaddrs s(node+n2w 56)%w/\
(forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) /\w2n node+24<=w2n hp/\
w2n clen+9<dimword 64/\w2n vlen+9<dimword 64/\w2n payload+9<dimword 64/\w2n payload=YoG clen cf+YoG vlen vf.
Theorem YbI0 {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmR s sp(fr::rest) ->Ya s(strlit "nd")node ->YbHz s fr node ->
evaluate(YEJ,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&
CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Ykg i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Ykg;cbn[eval];rewrite(Ybd entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
destruct(YbHv entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run)
as(_&_&_&_&Away).
intros p InP;apply Away;pose proof(YbHy _ _ _ Links p InP);change(w2n Yz)with scratchStart;lia.
Qed.
End Qa8c.

Module Qa8d.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C Qa8N QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U QpE Qa8V Qa8X Qa8c.
Lemma YbI1 len first:YoG len first<=w2n len+9.
Proof. unfold YoG;destruct(YbH6 len first);pose proof(YbH5 len);lia. Qed.
Theorem YbI2 {F} (s t:state 64 F)fr node hp fp sp value vlen vf ret:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbEr=Some(ValWord(n2w 1)) ->
memory s node=panSem.Word(n2w 1) ->w2n node+64<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
memory s(node+n2w 48)%w=panSem.Word value ->memory s(node+n2w 56)%w=panSem.Word vlen ->
memaddrs s(node+n2w 48)%w ->memaddrs s(node+n2w 56)%w ->YpK s value vlen vf ->
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) ->w2n vlen<=heapEnd ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbHz t fr node.
Proof.
intros M P Ord Fr Node Tag Kind Before Low High Ptr Len Pd Ld First ValueBelow Vsize Run.
destruct(YbHr s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_introl eq_refl)Run)as(next&Next&Adv&Fit).
assert(Base:w2n hp<=w2n Yz)by lia.
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp)by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n Yz ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;change(w2n Yz)with scratchStart in Lo;lia. }
assert(Addr:forall i,i<=56 ->w2n(node+n2w i)%w=w2n node+i).
{ intros;apply Yq;pose proof(w2n_lt hp);lia. }
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Ykg i)=Some(ValWord w)).
{ intros i w V D;unfold Ykg;cbn[eval];rewrite(Ybd s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite V;reflexivity|contradiction]. }
assert(Leaves:forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value) ->w2n a+8<=w2n hp).
{ intros a[[<-|[<-|[]]]|[Pos ->]];[rewrite Addr by lia;lia|rewrite Addr by lia;lia|apply ValueBelow;exact Pos]. }
assert(Src:YbHm s(n2w 1)node hp(YoG vlen vf)).
{ right;split;[reflexivity|exists value,vlen,vf;split;[apply Field;assumption|split;[apply Field;assumption|split;[exact First|split;[intros a Live;left;exact(Leaves _ Live)|reflexivity]]]]]. }
destruct(YbHn s t fr node hp(n2w 1)_ ret M(proj1 P)Base Fr Node Tag Src(Apart(byte_align hp)ltac:(lia))Run)
as(clen&cf&Buf&Cl&Pay&Clsize&CF&Keep).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Below;apply Keep;[left;exact Below|apply Apart;lia]).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(VF:YpK t value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold YpK in*;rewrite Pos in*;exact First].
apply(Y45 s t _ _ _ D BE);[apply Old,ValueBelow;reflexivity|exact First]. }
set(count:=YoG clen cf+YoG vlen vf).
assert(Small:count+9<dimword 64).
{ unfold count;pose proof(YbI1 clen cf);pose proof(YbI1 vlen vf);change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64)with 18446744073709551616;lia. }
assert(Count:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
exists next,(n2w count),hp,clen,cf,value,vlen,vf;split;[exact Next|split;[exact Fit|split;[rewrite Old by lia;exact Kind|]]].
split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact VF|]]]]].
split;[rewrite Old by(rewrite Addr by lia;lia);exact Ptr|split;[rewrite Old by(rewrite Addr by lia;lia);exact Len|]].
split;[rewrite D;exact Pd|split;[rewrite D;exact Ld|split]].
- intros a[Fields|[[Pos ->]|V]];[specialize(Leaves a(or_introl Fields));lia|lia|specialize(Leaves a(or_intror V));lia].
- rewrite Count;change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64)with 18446744073709551616 in*;unfold count in*;repeat split;lia.
Qed.
End Qa8d.

Module Qa8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qa8b Qa85 Qav.
Example scan_preserves_pointer key:In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
call_global_check key(preserves_key key 4)YwP=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Theorem YbI3 {F} (s t:state 64 F)sp q rest:
code s=Yi ->YmR s sp(q::rest) ->evaluate(YwP,s)=(None,t) ->
YmR t sp(q::rest).
Proof.
intros C(Sp&Low&Top&Links)E.
pose proof(YbFe _ _ _ Links)as Bound.
destruct Links as(Base&NZ&Link&Tail).
pose proof(YbFe _ _ _ Tail)as Room.
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
assert(Index:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
split;[rewrite<-Sp;apply(YbG _ _(Ybx _ 4)_(scan_preserves_pointer _ ltac:(cbn;auto))_ _ _ C E)|].
split;[exact Low|split;[unfold Ya;rewrite(Ybk YbJ YwP eq_refl _ _ _ E Logic.I);exact Top|]].
split;[exact Base|split;[exact NZ|split]].
- rewrite(YbGc s t q q C Top);[exact Link|intro Eq;apply(f_equal w2n)in Eq;lia|exact E].
- apply(YbFm(memory s)(memory t)rest(w2n q+48) (w2n q+48) (N.le_refl _)Tail).
intros a Above;apply(YbGc s t q a C Top);[intro Eq;subst a;lia|exact E].
Qed.

Theorem YbI4 {F} (s u t:state 64 F)hp fp sp q rest:
code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
YmR s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->
evaluate(YwP,s)=(None,u) ->
(forall mid,evaluate(YEJ,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p) ->
evaluate(If Yb6a YY0 Y68,u)=(None,t) ->
exists next after,YmR t next after/\YbFi sp next(q::rest)after.
Proof.
intros C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbI3 s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
destruct(Yb4b _ _ _ _ _ Choice)as[Push|Pop].
- destruct(YbFa s u YwP _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbG _ _(Ybx _ 4)YwP(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbFn u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)
as(new&Above&Drop&_&New&_).
exists new,(new::q::rest);split;[exact New|left;exists new;auto].
- exists sp,rest;exact(YbHx u t sp q rest Cu Packed Protect Pop).
Qed.
End Qa8e.

Module Qa8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qa8e Qa8b Qa85 Qav.
Definition Y6t:=If Yb6a YY0 Y68.
Definition YbI5 {F} root(start:state 64 F):=
forall u sp q rest,reached root start Y6t u ->YmR u sp(q::rest) ->
forall mid,evaluate(YEJ,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p.
Lemma YbI6 {F} (s t:state 64 F)key sp frames:key<>YbJ ->
YmR t sp frames ->YmR(YcQ s t key)sp frames.
Proof. intros N(G&L&T&M);split;[exact G|split;[exact L|split;[apply YcJ;assumption|exact M]]]. Qed.

Theorem YbI7 {F} root(start s t:state 64 F)sp q rest:
reached root start Ykp s ->code s=Yi ->Y8 s ->YmR s sp(q::rest) ->
YbI5 root start ->evaluate(Ykp,s)=(None,t) ->
exists next after,YmR t next after/\YbFi sp next(q::rest)after.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Protect Run.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdU _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg0 _ _ _ Read)as(node& ->).
destruct(YdU _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg0 _ _ _ Tag)as(k& ->).
destruct(YdU _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdU _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya4 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbJ q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbJ,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmR entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start Y6t mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here
(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1
(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2
(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbI3 entry mid sp q rest C Initial Scan)as Mid.
destruct(YbI4 entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial
(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next&after&Final&Move).
exists next,after;split;[repeat(apply YbI6;[discriminate|]);exact Final|exact Move].
Qed.
End Qa8f.

Module Qqz.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qj9 Qa8a Qjr Qna Qa8d Qa8f Qa8e Qa8b Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot QjG Qp5 Qa8V.
Definition YbI8 {F} (s:state 64 F) (hp node:word64):=exists value vlen vf,
memory s node=panSem.Word(n2w 1) /\w2n node+64<=w2n hp/\
memory s(node+n2w 48)%w=panSem.Word value/\memory s(node+n2w 56)%w=panSem.Word vlen/\
memaddrs s(node+n2w 48)%w/\memaddrs s(node+n2w 56)%w/\YpK s value vlen vf/\
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) /\w2n vlen<=heapEnd.
Lemma YbI9 {F} (s t:state 64 F)hp node:
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbI8 s hp node ->YbI8 t hp node.
Proof.
intros D BE Same(v&n&f&Kind&Before&V&L&VD&LD&First&Sep&Bound).
assert(Field:forall i,i<=56 ->memory t(node+n2w i)%w=memory s(node+n2w i)%w).
{ intros;apply Same;rewrite Yq;[lia|pose proof(w2n_lt hp);lia]. }
exists v,n,f;rewrite Same by lia;rewrite(Field 48 ltac:(lia)),(Field 56 ltac:(lia)),D.
split;[exact Kind|split;[exact Before|split;[exact V|split;[exact L|split;[exact VD|split;[exact LD|split;[|auto]]]]]]].
destruct((n2w 0<+n)%w)eqn:Pos;[|unfold YpK in*;rewrite Pos in*;exact First].
apply(Y45 s t _ _ _ D BE);[apply Same,Sep;reflexivity|exact First].
Qed.
End Qqz.

Module Qa8g.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YbCf(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y2Y frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCm _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Definition YbIA rhs:prog 64:=Seq(panLang.Store(Op Add[local_arg "stp";local_arg "i"])(Op Xor rhs))
(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))).
Definition YbIB(p:prog 64):=match p with Seq(panLang.Store _(Op Xor rhs))_=>rhs|_=>[]end.
Example absorb_writes_checked:Ya5s=YbIA(YbIB Ya5s) /\Ya5t=YbIA(YbIB Ya5t).
Proof. split;reflexivity. Qed.
Lemma YbIC {F} rhs(s t:state 64 F)base i:
Ya s(strlit "stp")base ->Ya s(strlit "i")i ->
evaluate(YbIA rhs,s)=(None,t) ->Ya t(strlit "stp")base/\
Ya t(strlit "i")(i+n2w 8)%w/\forall a,a<>(base+i)%w ->memory t a=memory s a.
Proof.
intros B I E;destruct(Ya4 _ _ _ _ E)as(u&W&Next).
destruct(YtD _ _ _ _ W)as(v&V);destruct(Yw9 _ _ _ _ V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ya5w s "stp" base i B I)V W)as(_&_&Clean).
pose proof(proj1(Ybj _ _ _ _ W))as Lu.
assert(Iu:Ya u(strlit "i")i)by(unfold Ya;rewrite Lu;exact I).
destruct(YcX _ _ _ _ Next)as(x&A& ->);rewrite(Ybd _ _ _ _ Iu)in A;injection A as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lu;auto.
Qed.
Lemma YbID {F} rhs fuel:forall i(s t:state 64 F)base,
(i+fuel=17)%nat ->Ya s(strlit "stp")base ->Ya s(strlit "i")(n2w(8*N.of_nat i)) ->
evaluate(While absorb_guard(YbIA rhs),s)=(None,t) ->
Ya t(strlit "stp")base/\YvJ(keccak_lanes base)(memory s)(memory t).
Proof.
induction fuel as[|fuel IH];intros i s t base Count B I E.
- assert(i=17%nat)by lia;subst i;rewrite evaluate_eqn in E;cbn[evaluate_body absorb_guard eval local_arg]in E;rewrite I in E.
change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact B|intros a _;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s absorb_guard)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as<-;split;[exact B|intros a _;reflexivity]].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbIA rhs,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YaBd(YbIA rhs)eq_refl(dec_clock s)u _ Body)as Flow;destruct r;contradiction||discriminate E. }
destruct(YbIC rhs(dec_clock s)u base _ B I Body)as(Bu&Iu&Clean).
rewrite word_add_n2w in Iu;replace(8*N.of_nat i+8)with(8*N.of_nat(S i))in Iu by(rewrite Nat2N.inj_succ;lia).
destruct(IH(S i)u t base ltac:(lia)Bu Iu E)as(Bt&Later).
split;[exact Bt|intros a Out;rewrite(Later a Out);apply Clean;intro Eq;apply Out].
exists(8*N.of_nat i);split;[unfold keccak_lane_offsets;apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia]|exact Eq].
Qed.

Import Qip Qay.
Theorem YbIE {F} (s t:state 64 F)base ret:
code s=Yi ->Ya s(strlit "stp")base ->evaluate(absorb,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame D Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(branch:=If Ya5r(While absorb_guard Ya5s)(While absorb_guard Ya5t)).
change(evaluate(Seq branch Ya5u,entry)=(Some(panSem.Return ret),last))in Body.
destruct(Ydq branch Ya5u entry last ret(fun a b rv R=>YuI branch eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(P:Ya entry(strlit "stp")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "stp")base/\YvJ(keccak_lanes base)(memory entry)(memory u)).
{ unfold branch in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;destruct(eval entry Ya5r)as[[[w]| |]|];try discriminate Loop.
destruct(negb _)in Loop;[rewrite(proj1 absorb_writes_checked)in Loop|rewrite(proj2 absorb_writes_checked)in Loop];
exact(YbID _ 17 0 entry u base eq_refl P I Loop). }
destruct A as(Pu&W).
destruct(Yql _ _ _ _ _ _ Tail)as(args&pc&ls&sh&val&mid&Args&L&Perm&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu in Args;injection Args as<-.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C).
assert(Fn:FLOOKUP Yi(strlit "keccak_f1600")=Some([(strlit "stp",One)],(Yh guestFn_keccak_f1600,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
eapply(permutation_frame(set_locals(FEMPTY|++ [(strlit "stp",ValWord base)])(dec_clock u))mid base val);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Perm|exact D|].
exact(Y2Y frame _ _ _ W D Own).
Qed.
End Qa8g.

Module Qa8h.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YbCf(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y2Y frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCm _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8g QFQ Qay Qip QtG.
Lemma YbIF {F} (s t:state 64 F)e1 e2 base:
code s=Yi ->eval s e1=Some(ValWord base) ->
evaluate(discard "keccak_absorb_block"[e1;e2],s)=(None,t) ->
forall frame,Yij(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame Sep Own;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP]in A;rewrite B in A;destruct(eval s e2)as[blk|];[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(absorb,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>refine(YbIE st mid base rv C _ Run frame Sep Own)end.
Unshelve. unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YbIG {F} (s:state 64 F)n i:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+136<dimword 64 ->
eval s(fst(fst Ya14))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybd _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+136)),(N.leb_spec(i+136)n);try lia;reflexivity.
Qed.

Theorem YbIH {F} (s t:state 64 F)base n i:
code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "stp")base ->i<=n ->n+136<dimword 64 ->evaluate(YY7,s)=(None,t) ->
exists blocks,let end_:=i+136*blocks in
Ya t(strlit "i")(n2w end_) /\end_<=n/\n-end_<136/\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,Yij(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(n-i)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Nw I B Le Fit E;unfold YY7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YbIG s n i Nw I Le Fit)in E;destruct(N.leb_spec(i+136)n)as[More|Done].
2:{ injection E as<-;exists 0;cbn zeta;replace(i+136*0)with i by lia;split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YuI hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YFh])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya4 _ _ _ _ Body)as(v&Call&Next).
pose proof(YhE _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(YcX _ _ _ _ Next)as(w&V& ->);rewrite(Ybd _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(IH(n-(i+136))ltac:(lia)next t(i+136)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)
ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)Inext
ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists(1+k);cbn zeta;replace(i+136*(1+k))with(i+136+136*k)by lia.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIF(dec_clock s)v(local_arg "stp")YFh base C B Call frame D Own).
Qed.
End Qa8h.

Module Qex.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YbCf(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y2Y frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCm _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Definition Yny(base size:N):footprint:=fun a=>w2n a<base+size/\ base<w2n a+8.
Lemma YbII {F} (s t:state 64 F)base size:
YdH s t base size ->forall frame,
Yij(cells frame)(Yny base size) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros W frame;apply Y2Y;intros a Outside;apply W;unfold Yny in Outside;lia.
Qed.
Lemma copy_call_range {F} (s t:state 64 F)dst src len base n:
code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n base+n<=dimword 64 ->
evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->YdH s t(w2n base)n.
Proof.
intros C D N Fit Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,N in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>refine(YW9 st mid base n rv _ _ Fit Room R)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Fixpoint digest_store_check(p:prog 64):bool:=match p with
|panLang.Store a(panLang.Load One _)=>match Yyi(strlit "out")a with Some k=>k<=?24|_=>false end
|Seq a b=>digest_store_check a&&digest_store_check b
|_=>false end.
Lemma YbIJ {F} p:digest_store_check p=true ->forall(s t:state 64 F)out,
Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(p,s)=(None,t) ->
locals t=locals s/\YdH s t(w2n out)32.
Proof.
induction p;cbn[digest_store_check];intro Ch;try discriminate Ch;intros s t out D Fit E.
- destruct e0;try discriminate Ch;destruct s0;try discriminate Ch.
destruct(Yyi _ _)as[off|]eqn:A;[|discriminate Ch];apply N.leb_le in Ch.
destruct(YtD _ _ _ _ E)as(v&V);destruct(Yg0 _ _ _ V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Yae5 _ _ _ _ _ A D)V E)as(_&_&Keep).
split;[exact(proj1(Ybj _ _ _ _ E))|intros a Outside;apply Keep;intro Eq;subst a;rewrite Yq in Outside by lia;lia].
- apply andb_true_iff in Ch as(Left&Right);destruct(Ya4 _ _ _ _ E)as(u&Part&Tail).
destruct(IHp1 Left _ _ _ D Fit Part)as(Lu&A).
destruct(IHp2 Right _ _ out ltac:(unfold Ya;rewrite Lu;exact D)Fit Tail)as(Lt&B).
split;[congruence|intros a Outside;rewrite(B a Outside);exact(A a Outside)].
Qed.
Definition YbIK:=match hash_tail with Seq _(Seq _(Seq _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YbIL:=match YbIK with If _ a _=>a|_=>panLang.Skip end.
Example digest_store_sites:digest_store_check YbIL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbIM {F} (s t:state 64 F)out:
code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(YbIK,s)=(None,t) ->forall frame,Yij(cells frame)(Yny(w2n out)32) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C D Room E;apply YbII.
change(evaluate(If(match YbIK with If g _ _=>g|_=>panLang.Const(n2w 0)end)YbIL
(discard "memcpy"[local_arg "out";local_arg "stp";panLang.Const(n2w 32)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(proj2(YbIJ _ digest_store_sites s t out D Room E))|].
apply(copy_call_range _ _(local_arg "out")(local_arg "stp")(panLang.Const(n2w 32))out 32 C D eq_refl ltac:(vm_compute;reflexivity)Room E).
Qed.
End Qex.

Module Qmd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Ql8 Qag Qp9 Qa7q Qn3 Qa84 QcX QpE Qeg Qa0 Qp4 Qa85 Qjr Qmg QaB Qa1 Q4Z Qoj.
Fixpoint ends_in_return(p:prog 64):bool:=match p with panLang.Return _=>true|Seq _ b=>ends_in_return b|_=>false end.
Lemma YbIN {F} p:ends_in_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intros Q st t E;try discriminate Q.
- destruct(Ya4 _ _ _ _ E)as(u&_&Tail);exact(IHp2 Q u t Tail).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma Y5f {F} (s t:state 64 F)g early later val:
ends_in_return early=true ->evaluate(Seq(If g early panLang.Skip)later,s)=(Some(panSem.Return val),t) ->
exists w,eval s g=Some(ValWord w) /\
(if bool_decide(w=n2w 0)then evaluate(later,s)else evaluate(early,s))=(Some(panSem.Return val),t).
Proof.
intros Ends Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;
cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
exists w;split;[reflexivity|];destruct(bool_decide(w=n2w 0));cbn[negb]in Run.
- rewrite(evaluate_eqn panLang.Skip)in Run;exact Run.
- destruct(evaluate(early,s))as[[r|]u]eqn:A;[exact Run|exfalso;exact(YbIN _ Ends s u A)].
Qed.
Definition YbIO(tag len:word 64):word 64:=
if bool_decide(tag=n2w 0)then n2w 33 else if(len<+n2w 32)%w then len else n2w 33.
Definition Y3F(child tag len:word 64):word 64:=if bool_decide(child=n2w 0)then n2w 1 else YbIO tag len.
Lemma YbIP {F} (s:state 64 F)key a w:
Ya s key a ->eval s(Cmp Equal(Var Local key)(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros A;cbn[eval];rewrite A;cbn[ValWord word_cmp];destruct(bool_decide(a=n2w 0));intros[= <-];reflexivity.
Qed.
Lemma YbIQ {F} (s:state 64 F)key base off a w:
Ya s key base ->memory s(base+n2w off)%w=panSem.Word a ->
eval s(Cmp Equal(panLang.Load One(increment key(n2w off)))(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros Base Cell G;change(match eval s(panLang.Load One(increment key(n2w off)))with
|Some(Val(Word x))=>Some(ValWord(if word_cmp Equal x(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord w))in G.
destruct(eval s(panLang.Load One(increment key(n2w off))))as[[[v]| |]|]eqn:Read;try discriminate G.
rewrite(YbF2 s key base off a v Base Cell Read)in G;cbn[word_cmp]in G;destruct(bool_decide(a=n2w 0));injection G as<-;reflexivity.
Qed.

Ltac reference_prefix C Child Tag Run Rest:=
let w1:=fresh "w1" in let G1:=fresh "G1" in let R1:=fresh "R1" in let w2:=fresh "w2" in let G2:=fresh "G2" in let R2:=fresh "R2" in let Tag0:=fresh "Tag0" in let mid:=fresh "mid" in let Guard:=fresh "Guard" in
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>
destruct(Y5f st _ g p q _ eq_refl Run)as(w1&G1&R1)end;
rewrite(YbIP _ _ _ _ Child G1)in R1;
unfold Y3F;
lazymatch type of Child with Ya _ _ ?c=>destruct(bool_decide(c=n2w 0))eqn:IsZero end;
[lazymatch type of R1 with context[evaluate(?p,_)]=>let E:=fresh in
pose proof R1 as E;cbn[negb]in E;lazymatch type of E with evaluate(?a,_)=_=>exact(Ya1Y(n2w 1)a eq_refl _ _ _ E)end end|];
cbn[negb]in R1;
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>
destruct(Y5f st _ g p q _ eq_refl R1)as(w2&G2&R2)end;
lazymatch type of Tag with memory ?st ?c=panSem.Word ?tag=>
assert(Tag0:memory st(c+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag);
rewrite(YbIQ st _ c 0 tag w2 Child Tag0 G2)in R2;
unfold YbIO;destruct(bool_decide(tag=n2w 0))eqn:IsHash end;
cbn[negb]in R2;
[lazymatch type of R2 with evaluate(?p,_)=_=>exact(Ya1Y(n2w 33)p eq_refl _ _ _ R2)end|];
lazymatch type of R2 with evaluate(Seq ?p ?q,?st)=_=>destruct(Ydq p q _ _ _(fun a b v R=>YuI p eq_refl a b(Some(panSem.Return v))R)R2)as(mid&Guard&Rest)end;
apply YMt in Guard;[subst mid|exact C].
Theorem YbIR {F} (s t:state 64 F)child tag len ret:code s=Yi ->
Ya s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(Yh guestFn_node_ref_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y3F child tag len).
Proof.
intros Code Child Tag Len Run;cbv[Yh guestFn_node_ref_len body]in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&last&Read&Check&_).
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(YbF2 s _ child 16 len w Child Len Read)as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;
destruct(Y5f entry _ g p q _ eq_refl Check)as(result&G&Out)end.
assert(W:Ya entry(strlit "rl")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite W in G;cbn[ValWord word_cmp]in G;destruct((len<+n2w 32)%w);injection G as<-.
- change(evaluate(panLang.Return(Var Local(strlit "rl")),entry)=(Some(panSem.Return ret),last))in Out.
apply YtR in Out;change(FLOOKUP(locals entry)(strlit "rl")=Some ret)in Out;rewrite W in Out;now injection Out.
- change(evaluate(panLang.Return(panLang.Const(n2w 33)),entry)=(Some(panSem.Return ret),last))in Out;apply YtR in Out;now injection Out.
Qed.

Theorem YbIS {F} (s t:state 64 F)child tag len ret:code s=Yi ->
Ya s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y3F child tag len).
Proof.
intros Code Child Tag Len Run;cbv[Yh guestFn_node_write_ref body]in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(ptr&after&_&Next&_).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&last&Read&Check&_).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in*end.
assert(Ptr:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(YbF2 saved _ child 16 len w Ptr Len Read)as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;
destruct(Y5f entry _ g p q _ eq_refl Check)as(result&G&Out)end.
assert(W:Ya entry(strlit "rl")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite W in G;cbn[ValWord word_cmp]in G;destruct((len<+n2w 32)%w);injection G as<-.
- cbn[bool_decide]in Out||idtac.
lazymatch type of Out with context[evaluate(Seq ?p(panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p(panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last))in Out;
destruct(YaD p _ _ _ _ eq_refl Out)as(u&Copy&Ret);
pose proof(Ybk(strlit "rl")p eq_refl _ _ _ Copy I)as Kept end.
apply YtR in Ret;change(FLOOKUP(locals u)(strlit "rl")=Some ret)in Ret;rewrite Kept,W in Ret;now injection Ret.
- lazymatch type of Out with context[evaluate(DecCall ?k ?sh ?f ?es ?p,_)] =>
change(evaluate(DecCall k sh f es p,entry)=(Some(panSem.Return ret),last))in Out end.
destruct(Ya8 _ _ _ _ _ _ _ _ Out)as(args&pc&ls&sh&h&u1&u2&_&_&_&Tail&_).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(Ya1Y(n2w 33)p eq_refl _ _ _ Tail)end.
Qed.
End Qmd.

Module QfE.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YbCf(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y2Y frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCm _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Import Qex QQt Qa5o Qa5n ProtectedGlobal Qa3 QzH Qak QaK QZ.
Import alignment.
Definition YxW frame(st pad out:word64) :=
Yij(cells frame)(Yny(w2n st)200) /\
Yij(cells frame)(Yny(w2n pad)136) /\
Yij(cells frame)(Yny(w2n out)32).
Lemma YbIT frame st:
w2n st+200<=dimword 64 ->Yij(cells frame)(Yny(w2n st)200) ->
Yij(cells frame)(keccak_lanes st).
Proof.
intros Room D a H(off&In& ->);apply(D _ H);unfold keccak_lane_offsets in In;apply in_map_iff in In as(i& <- &Inside).
apply in_seq in Inside;unfold Yny;rewrite Yq by lia;lia.
Qed.
Definition YbIU e v:=panLang.StoreByte e v:prog 64.
Lemma YbIV {F} (s t:state 64 F)e v addr(pad:word64):
eval s e=Some(ValWord addr) ->w2n pad<=w2n addr<w2n pad+136 ->evaluate(YbIU e v,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\forall frame,Yij(cells frame)(Yny(w2n pad)136) ->
holds frame(memory s) ->holds frame(memory t).
Proof. intros A Bound E;destruct(YEE _ _ _ _ _ _ _ A Bound E)as(L&G&W);split;[exact L|split;[exact G|apply YbII,W]]. Qed.
Definition YbIW:exp 64:=Op Add[Ya15;local_arg "rem"].
Definition YbIX:exp 64:=Op Add[Ya15;panLang.Const(n2w 135)].
Definition YbIY:exp 64:=Op Or[LoadByte YbIX;panLang.Const(n2w 128)].
Definition YbIZ:=discard "keccak_absorb_block"[local_arg "stp";Ya15].
Definition YbIa:=Seq YbIK(panLang.Return(panLang.Const(n2w 0))).
Theorem YbIb {F} (s t:state 64 F)st pad out rem ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "rem")(n2w rem) ->
rem<136 ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_tail,s)=(Some(panSem.Return ret),t) ->forall frame,YxW frame st pad out ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Rs Rp Ro E frame(Fs&Fp&Fo)Own.
set(tag1:=YbIU YbIW(panLang.Const(n2w 1)));set(tag2:=YbIU YbIX YbIY).
change(evaluate(Seq tag1(Seq tag2(Seq YbIZ YbIa)),s)=(Some(panSem.Return ret),t))in E.
destruct(Ydq tag1 _ s t ret(fun a b v R=>Y0D tag1 eq_refl a b _ R)E)as(u&T1&Rest).
assert(A:eval s YbIW=Some(ValWord(pad+n2w rem)%w)).
{ unfold YbIW,Ya15,local_arg;cbn[eval extra.OPT_MMAP];rewrite Pad,Rem;change(Some(ValWord(pad+(n2w rem+n2w 0))%w)=Some(ValWord(pad+n2w rem)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbIV _ _ _ _ _ pad A ltac:(rewrite Yq by lia;lia)T1)as(Lu&Gu&Keep1).
destruct(Ydq tag2 _ u t ret(fun a b v R=>Y0D tag2 eq_refl a b _ R)Rest)as(z&T2&Tail).
assert(Pu:FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite Gu;exact Pad).
pose proof(Ydx u _ _ 135 Pu)as Addr.
destruct(YbIV _ _ _ _ _ pad Addr ltac:(rewrite Yq by lia;lia)T2)as(Lz&Gz&Keep2).
destruct(YaD YbIZ YbIa z t ret eq_refl Tail)as(v&Abs&End).
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ T2),(evaluate_code_invariant _ _ _ _ T1);exact C).
assert(Sz:eval z(local_arg "stp")=Some(ValWord st))by(cbn[eval local_arg];rewrite Lz,Lu;exact St).
pose proof(YbIF z v(local_arg "stp")Ya15 st Cz Sz Abs frame(YbIT frame st Rs Fs)
(Keep2 frame Fp(Keep1 frame Fp Own)))as Final.
destruct(YaD YbIK _ v t ret eq_refl End)as(last&W&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
refine(YbIM v last out(eq_trans(evaluate_code_invariant _ _ _ _ Abs)Cz)_ Ro W frame Fo Final).
unfold Ya;rewrite(YhE _ _ _ _ Abs),Lz,Lu;exact Out.
Qed.
End QfE.

Module Qa8i.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YbCf(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y2Y frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCm _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Import Qex QQt Qa5o Qa5n ProtectedGlobal Qa3 QzH Qak QaK QZ.
Import alignment.
Import QfE Qaw.
Lemma YbIc {F} (s t:state 64 F)dst size(base:word64) :
code s=Yi ->eval s dst=Some(ValWord base) ->
size+32<dimword 64 ->YAE(YAE 0 size 32)size 8=size ->
aligned 3 base ->w2n base+size<=dimword 64 ->
evaluate(discard "memzero"[dst;panLang.Const(n2w size)],s)=(None,t) ->
globals t=globals s/\ YdH s t(w2n base)size.
Proof.
intros C D Fit End Al Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D in Args;injection Args as<-.
destruct(Y4L s mid size base pc ls sh rv Fit End C L Al Room R)as(G&W).
split;[exact G|intros a Sep;apply W;unfold Yxa;lia].
Qed.
Theorem YbId {F} (s t:state 64 F)st pad out rem ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "rem")(n2w rem) ->
rem<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Seq Ya17(Seq Ya16 hash_tail),s)=(Some(panSem.Return ret),t) ->
forall frame,YxW frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Al Rs Rp Ro E frame P Own.
destruct(YaD Ya17 _ s t ret eq_refl E)as(u&Clear&Rest).
destruct(YaD Ya16 _ u t ret eq_refl Rest)as(v&Copy&Tail).
destruct(YbIc s u Ya15 136 pad C Pad eq_refl eq_refl Al Rp Clear)as(Gu&Wu).
pose proof(YhE _ _ _ _ Clear)as Lu.
pose proof(YhE _ _ _ _ Copy)as Lv.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Clear);exact C).
assert(Pu:eval u Ya15=Some(ValWord pad))by(cbn[Ya15 eval];rewrite Gu;exact Pad).
assert(Ru:eval u(local_arg "rem")=Some(ValWord(n2w rem)))by(cbn[local_arg eval];rewrite Lu;exact Rem).
pose proof(Qex.copy_call_range u v _ _ _ pad rem Cu Pu Ru ltac:(change(rem+32<18446744073709551616);lia)ltac:(lia)Copy)as Wv.
pose proof(YbG(strlit "keccak_pad")_(@Ybx F _ 4)Ya16 eq_refl u v None Cu Copy)as Gv.
apply(YbIb v t st pad out rem ret);try assumption.
- rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu.
- rewrite Gv,Gu;exact Pad.
- unfold Ya;rewrite Lv,Lu;exact St.
- unfold Ya;rewrite Lv,Lu;exact Out.
- unfold Ya;rewrite Lv,Lu;exact Rem.
- apply(YbII u v _ _ Wv);[intros a H[A B];apply(proj1(proj2 P)a H);unfold Yny;lia|].
exact(YbII s u _ _ Wu frame(proj1(proj2 P))Own).
Qed.
End Qa8i.

Module Qsw.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YbCf(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yij(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y2Y frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCm _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Import Qex QQt Qa5o Qa5n ProtectedGlobal Qa3 QzH Qak QaK QZ.
Import alignment.
Import QfE Qaw Qa8i QN.
Lemma YbIe {F} (s t:state 64 F)st pad out n i ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->
i<=n ->n<dimword 64 ->n-i<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ya1A,s)=(Some(panSem.Return ret),t) ->
forall frame,YxW frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw I Le Fit Small Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval extra.OPT_MMAP local_arg]in V;rewrite Nw,I in V.
change(Some(ValWord(n2w n-n2w i)%w)=Some value)in V;injection V as<-.
assert(D:(n2w n-n2w i:word64)%w=n2w(n-i)).
{ rewrite<- (n2w_w2n(n2w n-n2w i:word64)%w)at 1.
rewrite word_sub_w2n;[|apply WORD_LS];rewrite !w2n_n2w,!N.mod_small by lia;auto. }
rewrite D in Body;refine(YbId(set_var(strlit "rem")(ValWord(n2w(n-i)))s)last st pad out(n-i)ret C Pad _ _ _ Small Al Rs Rp Ro Body frame P Own).
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[exact St|exact Out|reflexivity].
Qed.
Lemma YbIf {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ya1D,s)=(Some(panSem.Return ret),t) ->
forall frame,YxW frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(Ydq YY7 Ya1A entry last ret(fun a b v R=>YuI YY7 eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbIH entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks&Idx&Le&Small&Other&W).
pose proof(YbG(strlit "keccak_pad")_(@Ybx F _ 6)YY7 eq_refl entry u None C Loop)as Gu.
refine(YbIe u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbIT frame st Rs(proj1 P))Own).
Qed.
Theorem YbIg {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yur,s)=(Some(panSem.Return ret),t) ->
forall frame,YxW frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change Yur with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0l Ya1D))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaD Ya0l _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbIc entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(YhE _ _ _ _ Clear)as Lu.
refine(YbIf u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbII entry u _ _ W frame(proj1 P)Own).
Qed.
End Qsw.

Module QBT.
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
Import QaO Qae Qav Qhq Qdy QN QQ QU QaN QJ QT Qag Qay QaB Qc5 Qaa Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbIh key size(tail:prog 64) :=
DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[Const(n2w size)]tail).




Import Qbi QzH Qbc Qdt QZ.
Definition YbIi:=Yh guestFn_recover_sender_with_chain_id.
Definition Y7V:=Yh guestFn_recover_transaction_public_key.
Definition YbIj:=match YbIi with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YbIk:=Seq(StoreByte(loc "pk")(Const(n2w 4)))YbIj.
Definition YbIl:=match Y7V with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QBT.

Module Qcb.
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
Import QaB QT QU QN Qae Qaw QaN QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ylk key size:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w size)].
Lemma Ysj {F} (s t:state 64 F)key size hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->size<dimword 64 ->evaluate(Ylk key size,s)=(None,t) ->
let next:=Yab hp(n2w size)in
w2n hp+size<=w2n next/\w2n next<=w2n Yz/\aligned 3 next/\
globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp).
Proof.
intros C Hp Hi Fit E;unfold Ylk in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdT entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
split;[exact Room|split;[exact Lim|split;[apply aligned_align|]]].
change((globals z|+ (key,ValWord hp))=((globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w size)))) |+ (key,ValWord hp)));rewrite G;reflexivity.
Qed.
Definition YbIm:=match Yh guestFn_keccak_init with Seq _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition Yb4 {F} (s:state 64 F) (st pad frontier:word 64):=
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st/\aligned 3 pad/\w2n st+200<=w2n pad/\w2n pad+136<=w2n frontier.
Theorem YbIn {F} (s t:state 64 F)hp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->evaluate(Yh guestFn_keccak_init,s)=(Some(panSem.Return ret),t) ->
let st:=Yab hp(n2w 192)in let pad:=Yab st(n2w 200)in let frontier:=Yab pad(n2w 136)in
Yb4 t st pad frontier/\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\w2n hp+192<=w2n st.
Proof.
intros C Hp Hi E st pad frontier.
change(evaluate(Seq(Ylk(strlit "keccak_rc")192)(Seq(Ylk(strlit "keccak_st")200)
(Seq(Ylk(strlit "keccak_pad")136)YbIm)),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD(Ylk(strlit "keccak_rc")192)_ s t ret eq_refl E)as(a&Rc&E1).
destruct(YaD(Ylk(strlit "keccak_st")200)_ a t ret eq_refl E1)as(b&State&E2).
destruct(YaD(Ylk(strlit "keccak_pad")136)_ b t ret eq_refl E2)as(c&Pad&End).
destruct(Ysj s a _ 192 hp C Hp Hi eq_refl Rc)as(R1&Hi1&Al1&G1).
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Rc)C).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord st))by(rewrite G1,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysj a b _ 200 st Ca Ha Hi1 eq_refl State)as(R2&Hi2&Al2&G2).
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ State)Ca).
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord pad))by(rewrite G2,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysj b c _ 136 pad Cb Hb Hi2 eq_refl Pad)as(R3&Hi3&Al3&G3).
assert(Cc:code c=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pad)Cb).
assert(G:globals t=globals c).
{ eapply(globals_check_sound(fun _=>false)_ YbIm eq_refl c t _ Cc End).
Unshelve. intros f H;discriminate H. }
unfold Yb4;rewrite G,G3,G2,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End Qcb.

Module Qpc.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsP QaO QZ QT QN QU.
Open Scope N_scope.
Import QIT Qa0 Qa1 QaP Qak QaG QaK Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Import Qex QQt Qa5o Qa5n ProtectedGlobal Qa3 QzH Qak QaK QZ.
Import alignment.
Import QfE Qaw Qa8i QN Qsw QBT QFA Qdy Qfo Qam Qul QPr QaO Qae Qhq QdI.
Lemma YbIo {F} (s t:state 64 F)src len dst st pad out n:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,YxW frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(YbIg entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YbIp:=discard "keccak256"[Op Add[local_arg "pubkey65";panLang.Const(n2w 1)];panLang.Const(n2w 64);local_arg "h"].
Definition YbIq:=discard "memcpy"[local_arg "out20";Op Add[local_arg "h";panLang.Const(n2w 12)];panLang.Const(n2w 20)].
Definition YbIr:=discard "heap_release"[local_arg "mark"].
Definition YbIs:=Seq YbIp(Seq YbIq(Seq YbIr(panLang.Return(panLang.Const(n2w 0))))).


Theorem YbIt {F} (s t:state 64 F)hp out st pad ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "out20")out ->w2n hp<=w2n Yz ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+20<=dimword 64 ->
evaluate(Yh guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,YxW frame st pad hp ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp St Pad Out Hi As Ap Rs Rp Ro E frame P D Own.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn L0)as ->.
destruct(YlZ(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&Allocate&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yew in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w 32))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdT alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem1&Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
lazymatch type of E1 with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Ch:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
assert(H:Ya entry(strlit "h")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Room32:w2n hp+32<=dimword 64)by(specialize(Room Hi);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room;pose proof(w2n_lt(Yab hp(n2w 32)));lia).
change(evaluate(YbIs,entry)=(Some(panSem.Return ret),t1))in E1.
destruct(YaD YbIp _ entry t1 ret eq_refl E1)as(u&Hash&E2).
assert(Sg:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact St).
assert(Pg:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact Pad).
assert(Own1:holds frame(memory entry))by(change(memory entry)with(memory z1);rewrite Mem1;exact Own).
pose proof(YbIo entry u(Op Add[local_arg "pubkey65";panLang.Const(n2w 1)]) (panLang.Const(n2w 64)) (local_arg "h")st pad hp 64 Ch Sg Pg H eq_refl eq_refl As Ap Rs Rp Room32 Hash frame P Own1)as Hu.
destruct(YaD YbIq _ u t1 ret eq_refl E2)as(v&Copy&E3).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Ch).
assert(Ou:Ya u(strlit "out20")out)by(unfold Ya;rewrite(YhE _ _ _ _ Hash);unfold entry,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
pose proof(Qex.copy_call_range u v(local_arg "out20") (Op Add[local_arg "h";panLang.Const(n2w 12)]) (panLang.Const(n2w 20))out 20 Cu Ou eq_refl eq_refl Ro Copy)as W.
pose proof(YbII u v _ _ W frame D Hu)as Hv.
destruct(YaD YbIr _ v t1 ret eq_refl E3)as(z&Release&End).
destruct(YbC _ _ _ _ _ Release Logic.I)as(vs&pc&ls&sh&rv&last&Args&L&Run&_& ->).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu).
assert(Saved:Ya v(strlit "mark")hp)by(unfold Ya;rewrite(YhE _ _ _ _ Copy),(YhE _ _ _ _ Hash);unfold entry,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Saved in Args;injection Args as<-.
unfold lookup_code in L;rewrite Cv,YafI in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(rel:=a)in*end.
assert(Arg:Ya rel(strlit "m")hp)by(unfold rel,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM rel last hp rv Arg Run)as(_&Mem).
destruct(YlZ(set_locals(locals v)last)t1(panLang.Const(n2w 0)) (n2w 0)ret eq_refl End)as(-> & ->).
change(holds frame(memory last));rewrite Mem;exact Hv.
Qed.

Import Qcb.
Corollary YbIu {F} (s t:state 64 F)hp out st pad frontier ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
Yb4 s st pad frontier ->Ya s(strlit "out20")out ->
w2n hp<=w2n Yz ->w2n out+20<=dimword 64 ->
evaluate(Yh guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp(St&Pad&As&Ap&Left&Right)Out Hi Fit E frame Above Below D Own.
pose proof(w2n_lt frontier)as Bound.
refine(YbIt s t hp out st pad ret C Hp St Pad Out Hi As Ap ltac:(lia)ltac:(lia)Fit E frame _ D Own).
unfold YxW,Yij,Yny;repeat split;intros a Cell[L R];
specialize(Above a Cell);specialize(Below a Cell);lia.
Qed.
End Qpc.

Module Qa8j.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qmd Qex Qa1 Qpc QfE QaO.
Definition YbIv:=match Yh guestFn_node_hash_cached with
|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem YbIw {F} (s t:state 64 F)node dst st pad n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(Ykg 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(YbIv,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst/\memory t(node+n2w 24)%w=panSem.Word dst/\
forall frame,YxW frame st pad dst ->~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Node Dst Len Fit As Ap Rs Rp Ro E.
lazymatch type of E with evaluate(?body,_)=_=>unfold YbIv in E end.
lazymatch type of E with evaluate(_,?src)=_=>change(evaluate(Seq(discard "keccak256"[Ykg 8;Ykg 16;Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),src)=(Some(panSem.Return ret),t))in E end.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl E)as(u&Hash&Tail);
pose proof(Ybk(strlit "node")p eq_refl s u _ Hash Logic.I)as LN;
pose proof(Ybk(strlit "h")p eq_refl s u _ Hash Logic.I)as LD end.
destruct(YcO _ _ _ _ _ _ Tail)as(v&Store&Done).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite LN;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite LD;exact Dst).
destruct(YbH u v _(Var Local(strlit "h"))_ dst(Ybd u _ _ _ Nu)Du Store)as(_&W&Away).
pose proof(proj1(Ybj _ _ _ _ Store))as Lv.
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(YlZ v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
intros frame Perm Sep Own;apply(holds_local frame(memory u));[intros a Ha;apply Away;intro Eq;subst a;contradiction|].
exact(YbIo s u(Ykg 8)(Ykg 16)(Var Local(strlit "h"))st pad dst n C St Pad Dst Len Fit As Ap Rs Rp Ro Hash frame Perm Own).
Qed.
End Qa8j.

Module Qa8k.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Q4Z Qoj.
Theorem YbIx {F} (s t:state 64 F)node hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Ya s(strlit "node")node ->eval s(Ykg 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->
evaluate(Yh guestFn_node_hash_cached,s)=(Some(panSem.Return ret),t) ->
exists hash,ret=ValWord hash/\forall frame,(w2n hp+32<=w2n Yz ->YxW frame st pad hp) ->
~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Node Len Size Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
destruct(Yg0 _ _ _ Read)as(cached& ->).
lazymatch type of Body with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;
destruct(Y5f entry last g early later ret eq_refl Body)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")cached)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Z;injection G as<-.
- lazymatch type of More with context[evaluate(Seq ?guard(DecCall ?key ?sh ?fn ?args ?tail),_)] =>
change(evaluate(Seq guard(DecCall key sh fn args tail),entry)=(Some(panSem.Return ret),last))in More;
destruct(Ydq guard _ _ _ _(fun a b v R=>YuI guard eq_refl a b(Some(panSem.Return v))R)More)as(mid&Test&AllocBody)end.
apply YMt in Test;[subst mid|exact(proj1 Map)].
destruct(Ya8 _ _ _ _ _ _ _ _ AllocBody)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite(proj1 Map)in L.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
apply(YdT _ _(n2w 32)_)in Alloc;[|exact(proj1 Map)|exact A].
destruct Alloc as(p&Gp&Room&Lim& -> &Mem&Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Gp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(out:=st)in Tail end.
assert(Keys:Ya out(strlit "node")node/\Ya out(strlit "h")hp).
{ unfold out,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Ost:FLOOKUP(globals out)(strlit "keccak_st")=Some(ValWord st))by(change(globals out)with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact St).
assert(Opad:FLOOKUP(globals out)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals out)with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact Pad).
assert(LenOut:eval out(Ykg 16)=Some(ValWord(n2w n))).
{ rewrite(YXw s out node 16 Node(proj1 Keys)Dz);[exact Len|exact(f_equal(fun m=>m(node+n2w 16)%w)Mem)]. }
destruct(YbIw out fin node hp st pad n ret(eq_trans Cz(proj1 Map))Ost Opad(proj1 Keys)(proj2 Keys)
LenOut Size As Ap Rs Rp ltac:(pose proof(w2n_lt Yz);lia)Tail)as(-> &W&Keep).
exists hp;split;[reflexivity|];intros frame Perm Sep Own;apply(Keep frame(Perm ltac:(lia))Sep).
change(holds frame(memory z));rewrite Mem;exact Own.
- change(evaluate(panLang.Return(Var Local(strlit "cached")),entry)=(Some(panSem.Return ret),last))in More.
destruct(YlZ entry last(Var Local(strlit "cached"))cached ret K More)as[-> ->].
exists cached;split;[reflexivity|intros;assumption].
Qed.
End Qa8k.

Module Qa8l.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qmd Qex Qa1.
Definition YbIy(src:exp 64):prog 64:=
Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 160)))
(Seq(discard "memcpy"[increment(strlit "dst")(n2w 1);src;panLang.Const(n2w 32)])(panLang.Return(panLang.Const(n2w 33)))).
Theorem YbIz {F} (s t:state 64 F)dst src ret:
code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
evaluate(YbIy src,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\YdH s t(w2n dst)33.
Proof.
intros C Dst Room Run;unfold YbIy in Run;
destruct(Yb90 _ _ _ _ _ _ Run)as(u&Lead&Tail).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl Tail)as(v&Copy&Ret)end.
destruct(YEE(Var Local(strlit "dst"))_ s u dst(w2n dst)1 Dst ltac:(lia)Lead)as(Loc&_&Frame).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Loc;exact Dst).
assert(Offset:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
pose proof(Qex.copy_call_range u v(increment(strlit "dst")(n2w 1))src(panLang.Const(n2w 32)) (dst+n2w 1)%w 32(eq_trans(evaluate_code_invariant _ _ _ _ Lead)C)
(Ybd _ _ _ _ Du)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Offset;lia)Copy)as Bytes.
destruct(YlZ v t(panLang.Const(n2w 33)) (n2w 33)ret eq_refl Ret)as[-> ->];split;[reflexivity|].
intros a Away;change(memory v a=memory s a);rewrite Bytes by(rewrite Offset;lia);apply Frame;lia.
Qed.
Theorem YbJ0 {F} (s t:state 64 F)dst ret:
Ya s(strlit "child")(n2w 0) ->Ya s(strlit "dst")dst ->
evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 1) /\YdH s t(w2n dst)1.
Proof.
intros Child Dst Run;cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y5f s t g p q ret eq_refl Run)as(w&G&Out)end.
rewrite(YbIP _ _ _ _ Child G)in Out;cbn[bool_decide negb]in Out.
change(evaluate(Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 128)))(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in Out.
destruct(Yb90 _ _ _ _ _ _ Out)as(u&Store&Done).
destruct(YEE(Var Local(strlit "dst"))_ s u dst(w2n dst)1 Dst ltac:(lia)Store)as(_&_&Frame).
destruct(YlZ u t(panLang.Const(n2w 1)) (n2w 1)ret eq_refl Done)as[-> ->];split;[reflexivity|exact Frame].
Qed.
End Qa8l.

Module Qa8m.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qmd Qex Qa1 Q4Z Qa8l Qoj QnD Qp4.
Theorem YbJ1 {F} (s t:state 64 F)child tag len dst ret:code s=Yi ->
Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->
evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(Y3F child tag len) /\YdH s t(w2n dst)(w2n(Y3F child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(YbIS s t child tag len ret C Child Tag Len Run)|].
unfold Y3F;destruct(bool_decide(child=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(YbJ0 s t dst ret Child Dst Run)).
- cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y5f s t g p q _ eq_refl Run)as(w1&G1&R1)end.
rewrite(YbIP _ _ _ _ Child G1),Z in R1;cbn[negb]in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y5f s t g p q _ eq_refl R1)as(w2&G2&R2)end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(YbIQ s _ child 0 tag w2 Child Tag0 G2)in R2.
unfold YbIO;destruct(bool_decide(tag=n2w 0))eqn:Hash;cbn[negb]in R2.
+exact(proj2(YbIz s t dst(panLang.Load One(increment(strlit "child")(n2w 24)))ret C Dst Room R2)).
+destruct Small as[Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(Ydq p q _ _ _(fun a b v R=>YuI p eq_refl a b(Some(panSem.Return v))R)R2)as(mid&Guard&Rest)end.
apply YMt in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rp&u&_&Next& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&last&Read&Choice& ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in*end.
assert(Ch:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(Yg0 _ _ _ Read)as(got& ->);pose proof(YbF2 saved _ child 16 len got Ch Len Read)as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;
destruct(Y5f entry _ g p q _ eq_refl Choice)as(w&G&Out)end.
assert(Keys:Ya entry(strlit "rl")len/\Ya entry(strlit "dst")dst).
{ unfold entry,saved,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn[eval]in G;rewrite(proj1 Keys)in G;cbn[ValWord asm.word_cmp]in G;rewrite Inline in G;injection G as<-.
lazymatch type of Out with context[evaluate(Seq ?p(panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p(panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last))in Out;
destruct(YaD p _ _ _ _ eq_refl Out)as(z&Copy&Ret)end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len))))by(rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32)in Inline.
pose proof(Qex.copy_call_range entry z(Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl"))dst(w2n len)
C(proj2 Keys)L ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Range.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval z _)as[rv|];[|discriminate];destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate].
exact Range.
Qed.
End Qa8m.

Module Qa8n.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Q4Z Qoj Qa8k Qa8l.
Definition YbJ2:=DecCall(strlit "h")One(strlit "node_hash_cached")[Var Local(strlit "child")]
(YbIy(Var Local(strlit "h"))).
Theorem YbJ3 {F} (s t:state 64 F)child dst hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
memory s(child+n2w 16)%w=panSem.Word(n2w n) ->memaddrs s(child+n2w 16)%w ->n+136<dimword 64 ->
evaluate(YbJ2,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\forall frame,(w2n hp+32<=w2n Yz ->YxW frame st pad hp) ->~cells frame(child+n2w 24)%w ->
Yij(cells frame)(Yny(w2n dst)33) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Ch Dst Room Cell Dom Size Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&fin&A&L&Hash&Write& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(Yh guestFn_node_hash_cached,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(a& [= <-] &Arg& ->).
lazymatch type of Hash with evaluate(_,?st)=_=>set(entry:=st)in Hash end.
assert(Len:eval entry(Ykg 16)=Some(ValWord(n2w n))).
{ unfold Ykg;cbn[eval];rewrite(Ybd entry _ _(n2w 16)Arg).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
pose proof(evaluate_code_invariant _ _ _ _ Hash)as Cz.
destruct(YbIx entry z child hp st pad n v Map Hp Fit St Pad As Ap Rs Rp Arg Len Size Hash)as(h& -> &Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(out:=st)in Write end.
assert(D:Ya out(strlit "dst")dst)by(unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dst).
destruct(YbIz out fin dst(Var Local(strlit "h"))ret(eq_trans Cz(proj1 Map))D Room Write)as(-> &Area).
split;[reflexivity|];intros frame Perm Sep Apart Own;exact(YbII out fin _ _ Area frame Apart(Keep frame Perm Sep Own)).
Qed.
End Qa8n.

Module Qa8o.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z.
Definition YWm(child tag len:word 64):=child<>n2w 0/\tag<>n2w 0/\(len<+n2w 32)%w=false.
Definition YbJ4 {F} (s:state 64 F) (child len:word 64)frame:=
exists hp st pad,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yz/\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\
memaddrs s(child+n2w 16)%w/\w2n len+136<dimword 64/\(w2n hp+32<=w2n Yz ->YxW frame st pad hp) /\~cells frame(child+n2w 24)%w.
Theorem YbJ5 {F} (s t:state 64 F)child tag len dst ret:
mapped s ->Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
w2n dst+33<=dimword 64 ->evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(Y3F child tag len) /\forall frame,
Yij(cells frame)(Yny(w2n dst)(w2n(Y3F child tag len))) ->
(YWm child tag len ->YbJ4 s child len frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Child Dst Tag Len Room Run;pose proof(proj1 Map)as C.
split;[exact(YbIS s t child tag len ret C Child Tag Len Run)|].
intros frame Apart Writable Own;destruct(classical_dec(child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true))as[Simple|Hard].
{ apply(YbII s t _ _(proj2(YbJ1 s t child tag len dst ret C Child Dst Tag Len Simple Room Run))frame Apart Own). }
assert(Z:bool_decide(child=n2w 0)=false)by(destruct(bool_decide(child=n2w 0))eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(T:bool_decide(tag=n2w 0)=false)by(destruct(bool_decide(tag=n2w 0))eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(Long:(len<+n2w 32)%w=false)by(destruct((len<+n2w 32)%w)eqn:B;[tauto|reflexivity]).
destruct(Writable ltac:(unfold YWm;tauto))as(hp&st&pad&Hp&Fit&St&Pad&As&Ap&Rs&Rp&Dom&Size&Perm&Sep).
unfold Y3F,YbIO in Apart;rewrite Z,T,Long in Apart.
cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y5f s t g p q _ eq_refl Run)as(w1&G1&R1)end.
rewrite(YbIP _ _ _ _ Child G1),Z in R1;cbn[negb]in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y5f s t g p q _ eq_refl R1)as(w2&G2&R2)end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(YbIQ s _ child 0 tag w2 Child Tag0 G2),T in R2;cbn[negb]in R2.
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(Ydq p q _ _ _(fun a b v R=>YuI p eq_refl a b(Some(panSem.Return v))R)R2)as(mid&Guard&Rest)end.
apply YMt in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rp&u&_&Next& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&last&Read&Choice& ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in*end.
assert(Ch:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(Yg0 _ _ _ Read)as(got& ->);pose proof(YbF2 saved _ child 16 len got Ch Len Read)as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;
destruct(Y5f entry _ g p q _ eq_refl Choice)as(w&G&Out)end.
assert(Keys:Ya entry(strlit "rl")len/\Ya entry(strlit "dst")dst/\Ya entry(strlit "child")child).
{ unfold entry,saved,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(W&DstE&ChildE).
cbn[eval]in G;rewrite W in G;cbn[ValWord asm.word_cmp]in G;rewrite Long in G;injection G as<-.
change(evaluate(YbJ2,entry)=(Some(panSem.Return ret),last))in Out.
assert(Cell:memory entry(child+n2w 16)%w=panSem.Word(n2w(w2n len)))by(rewrite n2w_w2n;exact Len).
exact(proj2(YbJ3 entry last child dst hp st pad(w2n len)ret Map Hp Fit St Pad As Ap Rs Rp
ChildE DstE Room Cell Dom Size Out)frame Perm Sep Apart Own).
Qed.
End Qa8o.

Module Qa8p.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav.
Definition YbJ6 {F} (s:state 64 F)child:=theWord(memory s child).
Definition child_length {F} (s:state 64 F)child:=theWord(memory s(child+n2w 16)%w).
Definition Y5V {F} (s:state 64 F)child:=Y3F child(YbJ6 s child)(child_length s child).
Lemma YbJ7(v:word_lab 64):v=panSem.Word(theWord v).
Proof. destruct v;reflexivity. Qed.

Theorem YbJ8 {F} (s t:state 64 F)key child_expr dst_expr tail child dst:
mapped s ->eval s child_expr=Some(ValWord child) ->eval s dst_expr=Some(ValWord dst) ->w2n dst+33<=dimword 64 ->
evaluate(DecCall key One(strlit "node_write_ref")[child_expr;dst_expr]tail,s)=(None,t) ->
exists mid last,evaluate(tail,mid)=(None,last) /\t=YcQ s last key/\
locals mid=locals s|+ (key,ValWord(Y5V s child)) /\mapped mid/\
(Y8 s ->Y8 mid) /\
forall frame,Yij(cells frame)(Yny(w2n dst)(w2n(Y5V s child))) ->
(YWm child(YbJ6 s child)(child_length s child) ->YbJ4 s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory mid).
Proof.
intros M Ch Out Room E;destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite Ch,Out in A;injection A as<-;rewrite(proj1 M)in L.
assert(Fn:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)))by(vm_compute;reflexivity).
assert(Safe:Y8 s ->Y8 z).
{ intro H;exact(YbGj(strlit "node_write_ref")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z v M H Call). }
destruct(YbHa _ _ _ _ _ _ _ _ _ _ Fn L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "child")child/\Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct(YbJ5 entry z child(YbJ6 s child)(child_length s child)dst v M(proj1 Keys)(proj2 Keys)
(YbJ7 _) (YbJ7 _)Room Call)as(-> &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,fin end.
split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(YQ _ entry z _ Call M)|split;[exact Safe|exact Keep]]]]].
Qed.
End Qa8p.

Module Qa8q.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU.
Definition YbJ9:=match YbHJ with DecCall _ _ _(child::_)_=>child|_=>panLang.Const(n2w 0)end.
Definition YbJA:=match YbHJ with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Theorem YbJB {F} (s t:state 64 F)child buf off i:
mapped s ->Ya s(strlit "buf")buf ->Ya s YMx(n2w off) ->Ya s(strlit "j")(n2w i) ->
eval s YbJ9=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->
evaluate(YbHJ,s)=(None,t) ->
let width:=w2n(Y5V s child)in
Ya t YMx(n2w(off+width)) /\Ya t(strlit "j")(n2w(i+1)) /\(Y8 s ->Y8 t) /\
forall frame,Yij(cells frame)(Yny(w2n buf+off)width) ->
(YWm child(YbJ6 s child)(child_length s child) ->YbJ4 s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O J Ch Room E width.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(YbJ8 s t(strlit "w4")YbJ9 YbHL YbJA
child(buf+n2w off)%w M Ch(YbHO s buf off B O)ltac:(rewrite Pos;lia)E)
as(mid&last&Body& -> &L&_&Safe&Keep).
destruct(Ya4 _ _ _ _ Body)as(adv&Update&Inc).
assert(Keys:Ya mid YMx(n2w off) /\Ya mid(strlit "w4")(n2w width) /\Ya mid(strlit "j")(n2w i)).
{ unfold Ya,width,YMx;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
destruct Keys as(Om&W&Jm);pose proof(offset_add mid adv _ off width Om W Update)as New.
destruct(YcX _ _ _ _ Update)as(v&_& ->).
lazymatch type of Inc with evaluate(?p,?st)=_=>set(cur:=st)in*;assert(Ju:Ya cur(strlit "j")(n2w i))
by(unfold cur,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Jm);
pose proof(YoX(strlit "j")p 1 eq_refl cur _ Ju)as Adv;
rewrite Inc in Adv;cbn[YuV]in Adv;rewrite word_add_n2w in Adv end.
destruct(YcX _ _ _ _ Inc)as(v2&_& ->).
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact New]|].
split;[apply YcJ;[discriminate|exact Adv]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qa8q.

Module QaS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qa8F.
Definition YaJ(low:N)(gs:fmap varname(v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\low<=w2n hp<=w2n Yz.
Lemma YsE low gs k v:YaD5 Global k=true ->YaJ low gs ->YaJ low(gs|+ (k,v)).
Proof.
intros Safe(hp&H&B);exists hp;split;[|exact B];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma YbJC {F} low:@Yso(YaJ low)F YL4.
Proof.
intros f OK vs pc ls sh L s t value M(hp&Hp&Below&Upper)E;apply bool_decide_spec in OK;subst f.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(n&_&Arg& ->).
destruct(YdT(set_locals ls s)t n value(proj1 M)Arg E)as(p&G&Room&Fit&_&_&Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in G;rewrite Hp in G;injection G as<-.
exists(Yab hp n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
Qed.
Lemma YbJD {F} low:@Yso(YaJ low)F Yb6Z.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)Yb6Y YL4(YbJC low)). Qed.
Definition YbJE {F} (s:state 64 F)floor st pad:=YaJ floor(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad).
Example reference_preserves_workspaces key:In key[strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 16)YbHJ=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Example reference_step_checked:arena_check Yb6Z YbHJ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbJF {F} (s t:state 64 F)floor st pad:mapped s ->YbJE s floor st pad ->
evaluate(YbHJ,s)=(None,t) ->YbJE t floor st pad.
Proof.
intros M(H&S&P)E;split.
- exact(YpB _(YsE floor)_(YbJD floor)YbHJ reference_step_checked s t None M H E Logic.I).
- assert(G:forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by
(intros key InK;exact(YbG _ _(Ybx _ 16)_(reference_preserves_workspaces key InK)s t None(proj1 M)E)).
split;rewrite G by(cbn;auto);assumption.
Qed.
End QaS.

Module Qa8r.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS.
Definition YbJG {F} frame floor st pad node buf(offset:N->N) :=
forall(s:state 64 F)i,i<16 ->mapped s ->Y8 s ->YbJE s floor st pad ->holds frame(memory s) ->
Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->
exists child,eval s YbJ9=Some(ValWord child) /\
offset(i+1)=offset i+w2n(Y5V s child) /\w2n buf+offset i+33<=dimword 64/\
Yij(cells frame)(Yny(w2n buf+offset i)(w2n(Y5V s child))) /\
(YWm child(YbJ6 s child)(child_length s child) ->YbJ4 s child(child_length s child)frame).

Theorem YbJH {F} (s t:state 64 F)frame floor st pad node buf offset i:
@YbJG F frame floor st pad node buf offset ->mapped s ->Y8 s ->YbJE s floor st pad ->holds frame(memory s) ->i<=16 ->
Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->
Ya s YMx(n2w(offset i)) ->evaluate(YbHI,s)=(None,t) ->
Ya t YMx(n2w(offset 16)) /\Y8 t/\YbJE t floor st pad/\holds frame(memory t).
Proof.
remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Layout M Arena Work Own Bound N B J O Run;change(evaluate(While write_guard YbHJ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold write_guard,named;cbn[eval];rewrite J;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false/\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(YbHJ,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YuI YbHJ eq_refl _ _ _ Step)as Exit;destruct r;contradiction||discriminate Run. }
destruct(Layout(dec_clock s)i Small M Arena Work Own N B J)as(child&Ch&Eq&Room&Apart&Perm).
destruct(YbJB(dec_clock s)u child buf(offset i)i M B O J Ch Room Step)as(Ou&Ju&Au&Keep).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybk(strlit "node")YbHJ eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybk(strlit "buf")YbHJ eq_refl _ _ _ Step Logic.I);exact B).
rewrite<-Eq in Ou;exact(IH(16-(i+1))ltac:(lia)u t(i+1)eq_refl Layout(YQ _ _ _ _ Step M)
(Au Arena) (YbJF(dec_clock s)u floor st pad M Work Step) (Keep frame Apart Perm Own)ltac:(lia)Nu Bu Ju Ou Run).
- apply N.ltb_ge in Active;assert(i=16)by lia;subst i;injection Run as<-;auto 5.
Qed.
End Qa8r.

Module Qws.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Definition slot_address(node:word 64)i:=(node+n2w(32+i*8))%w.
Lemma YbJI {F} (s:state 64 F)node i child:
Ya s(strlit "node")node ->Ya s(strlit "j")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s YbJ9=Some(ValWord child).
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
Definition YbJJ(child tag len:N->word 64)i:=w2n(Y3F(child i)(tag i)(len i)).
Fixpoint YbJK(width:N->N)(base:N)(k:nat):N:=match k with
|O=>base|S j=>YbJK width base j+width(N.of_nat j)end.
Definition YbJL width base i:=YbJK width base(N.to_nat i).
Lemma YbJM width base i:YbJL width base(i+1)=YbJL width base i+width i.
Proof. unfold YbJL;rewrite N.add_1_r,N2Nat.inj_succ;cbn[YbJK];rewrite N2Nat.id;reflexivity. Qed.

Definition YbJN frame node(child tag len:N->word 64):=forall m,holds frame m ->forall i,i<16 ->
m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i))).
Lemma YbJO {F} (s:state 64 F)frame node child tag len i:
YbJN frame node child tag len ->holds frame(memory s) ->i<16 ->
Y5V s(child i)=Y3F(child i)(tag i)(len i).
Proof.
intros R Own Small;destruct(R _ Own i Small)as(_&Read).
unfold Y5V,Y3F;destruct(bool_decide(child i=n2w 0))eqn:Empty;[reflexivity|].
assert(NZ:child i<>n2w 0)by(intro E;rewrite E in Empty;discriminate).
destruct(Read NZ)as(Tag&Len);unfold YbJ6;rewrite Tag;cbn[theWord].
unfold YbIO;destruct(bool_decide(tag i=n2w 0))eqn:Hash;[reflexivity|].
assert(T:tag i<>n2w 0)by(intro E;rewrite E in Hash;discriminate).
unfold child_length;rewrite(Len T);reflexivity.
Qed.
End Qws.

Module Qa8s.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.

Import Qa8J Qa8L Qa8K Qfo Qa8M Qex Qa1 Qpc QfE QaO QbJ Qa8j Qmd Qoj Qa8k Qa8l Qa8m Qa8n Q4Z Qa8o Qa8N QnG Qav Qa8p Qa8H Qa8I Qa8F QU Qa8q Qa0 Qk7 QaS Qa8r.
Import SourceSemantics.
Import Qws.
Definition Y7K frame(buf:word64):=forall a,cells frame a ->w2n a+8<=w2n buf \/w2n Yz<=w2n a.
Theorem YbJP {F} frame floor st pad node buf base child tag len:
let width:=YbJJ child tag len in let offset:=YbJL width base in
w2n buf<=floor ->floor<=w2n Yz ->Y7K frame buf ->
(forall i,i<16 ->w2n buf+offset i+width i<=floor) ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
YbJN frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yij(cells frame)(Yny(w2n st)200) ->Yij(cells frame)(Yny(w2n pad)136) ->
(forall i,i<16 ->YWm(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->
@YbJG F frame floor st pad node buf offset.
Proof.
intros width offset Buf Floor Away Room Table Reads As Ap Rs Rp St Pad Hash s i Small Map Arena
((hp&Hp&Above&High) &StG&PadG)Own Node B J.
pose proof(YbJO s frame node child tag len i Reads Own Small)as Eq.
destruct(Reads _ Own i Small)as(Pointer&Fields).
exists(child i);split;[apply(YbJI s node i _ Node J);[rewrite(proj2 Map);apply Table;exact Small|exact Pointer]|].
assert(W:w2n(Y5V s(child i))=width i)by(rewrite Eq;reflexivity).
assert(R:=Room i Small).
split;[rewrite W;apply YbJM|split;[change(w2n Yz)with 2952790016 in Floor;change(dimword 64)with 18446744073709551616;lia|split]].
- rewrite W;intros a Live Over;specialize(Away a Live);unfold Yny in Over;lia.
- intros(N&T&Long);destruct(Fields N)as(Tag&Len).
assert(Tg:YbJ6 s(child i)=tag i)by(unfold YbJ6;rewrite Tag;reflexivity).
rewrite Tg in T;assert(Ln:child_length s(child i)=len i)by(unfold child_length;rewrite(Len T);reflexivity).
rewrite Ln in Long;destruct(Hash i Small(conj N(conj T Long)))as(D&Size&Sep).
exists hp,st,pad;rewrite Ln;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:try solve[intros a Live Over;specialize(Away a Live);unfold Yny in Over;lia].
Qed.
End Qa8s.
