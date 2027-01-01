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
Module Qa8H.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QaZ QQ Qdd.
Import Parameters SourceSemantics.
Import Qad Qa4 ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qiw Qf0 Qar QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import QuL Qur.
Import QgM Qiw ProtectedGlobal.
Definition YbIO:=match YbFi with Dec _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Example after_reserve_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)YbIO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbIP {F} (s t:state 64 F)hp fp sp n:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "nlen")n ->evaluate(YbFv,s)=(None,t) ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros C P Ord Nn E;destruct(YqI _ _ _ _ _ E)as(vs&b&ls&rt&val&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
change(lookup_code(code s)(strlit "alloc")[ValWord(YbFt n)]=Some(b,(ls,rt)))in L.
rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)z hp fp sp _ C P Ord L Run)as(-> &Room&Ptrs&Ordered&_).
set(next:=Qad.Yac hp(YbFt n))in*;exists next;split;[exact(proj1 Ptrs)|].
destruct Ord as(_&_&_&_&_&Ah&_);destruct Ordered as(_&High&_&_&_&An&_).
apply aligned_iff in Ah,An;change(w2n hp mod 8=0)in Ah;change(w2n next mod 8=0)in An.
rewrite YbFu in Room;change(w2n Yy)with scratchStart;lia.
Qed.
Theorem YbIQ {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(YbFi,s)=(None,t) ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros M P Ord Run;destruct(Yd3 _ _ _ _ _ _ Run)as(n&u&Read&R1& ->).
destruct(YgT _ _ _ Read)as(nw& ->).
destruct(Ya5 _ _ _ _ R1)as(allocated&Alloc&R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbIP entry allocated hp fp sp nw(proj1 M)P Ord Nlen Alloc)as(next&G&Bounds).
exists next;split;[|exact Bounds].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord next)).
rewrite(YbU _ _(YbM _ 16)YbIO after_reserve_heap allocated u None(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))R2);exact G.
Qed.
End Qa8H.
Module Qa8I.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad Qa4 ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import QgM ProtectedGlobal.
Import Qa8D Qa8H Qud.
Example begin_stores_keep_hp:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")0)YbFP=true.
Proof. reflexivity. Qed.
Theorem YbIR {F} (s t:state 64 F)fr node hp fp sp kind ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbFS=Some(ValWord kind) ->(kind=n2w 1 \/kind=n2w 2) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros M P Ord Fr Node Tag Which Run;destruct(YbII s t fr node kind ret Fr Node Tag Which Run)as(entry&mid&last&Prep&Stores&Out&Mem&G&D&BE&C&Ne&K&Fm&Go).
assert(Me:mapped entry)by(split;[rewrite C;apply M|rewrite D;apply M]).
destruct(YbIQ entry mid hp fp sp Me ltac:(unfold YaH;rewrite G;exact P)Ord Prep)as(next&Next&Bounds).
exists next;split;[rewrite Go;rewrite(YbU _ _(YbM _ 0)YbFP begin_stores_keep_hp mid last _(eq_trans(evaluate_code_invariant _ _ _ _ Prep)(proj1 Me))Stores);exact Next|exact Bounds].
Qed.
End Qa8I.
Module Qa8J.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import Qaa QQ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Qa7y Q8l Qa7x.
Local Opaque YkZ.
Import Qa82 Q6y.
Import alignment.
Import Qa83 Qa87.
Theorem YbIS {F} (s t:state 64 F)node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "hl")(n2w(YkZ payload)) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ypk s compact clen cf ->Ypk s value vlen vf ->eval s(Yi3 48)=Some(ValWord value) ->eval s(Yi3 56)=Some(ValWord vlen) -> (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YnE clen cf+YnE vlen vf ->evaluate(YbFZ,s)=(Some(panSem.Return ret),t) ->let bytes:=YkZ payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Hl Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E bytes.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Alloc&Run& ->).
assert(Add:eval s YbFY=Some(ValWord(n2w bytes))).
{ unfold YbFY;cbn[eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(YkZ payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Map),Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D&_&BE&_).
pose proof(YI _ _ _ _ Alloc Map)as Mz.
apply(Yd8 _ _(n2w bytes)_)in Alloc;[|exact(proj1 Map)|reflexivity].
destruct Alloc as(base&Gp&Space&Limit& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Gp;rewrite Hp in Gp;injection Gp as<-.
specialize(Space Fit);assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbHf payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")hp/\ Ya entry(strlit "hl")(n2w(YkZ payload)) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&Ke&Buf&He&Pa&Co&Le).
assert(Fir:forall ptr n f,Ypk s ptr n f ->Ypk entry ptr n f).
{ intros;apply(Y3g s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(Yi3 i)=eval s(Yi3 i)).
{ intro;apply(YPN s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(B:w2n hp+bytes<=w2n Yy)by lia.
assert(Room:w2n hp+YkZ payload+YnE clen cf+128<dimword 64).
{ change(w2n Yy)with 2952790016 in B;change(dimword 64)with 18446744073709551616;unfold bytes in B;lia. }
destruct(YbI9 entry fin node hp payload compact clen cf value vlen vf ret Mz Ne Ke Buf He Pa Co Le(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48)Ptr) (eq_trans(Field 56)Size)Sep CS VS Room Run)as(-> &Cache&Count&Away).
assert(Eq:YkZ payload+YnE clen cf+YnE vlen vf=bytes)by(unfold bytes;lia).
rewrite Eq in Count;split;[reflexivity|split;[exact Cache|split;[exact Count|split;[exact B|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away.
- exact(f_equal(fun m=>m a)Mem).
- intro Same;subst a;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
- intro Same;subst a;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
- right;unfold bytes in B;lia.
Qed.
End Qa8J.
Module Qa8K.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Qa7y Q8l.
Local Opaque YkZ.
Import Qa82.
Import alignment.
Import Qa83 Qa87 Qa8J Qa7s Qbt Q8l QfV.
Theorem YbIT {F} (s t:state 64 F)node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ypk s compact clen cf ->Ypk s value vlen vf ->eval s(Yi3 48)=Some(ValWord value) ->eval s(Yi3 56)=Some(ValWord vlen) -> (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YnE clen cf+YnE vlen vf ->evaluate(Y8t,s)=(Some(panSem.Return ret),t) ->let bytes:=YkZ payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y59 F(Yh guestFn_rlp_list_header_len)).
{ apply(YVf(arithmetic_function 4) (Yt3 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbHZ(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\ Ya entry(strlit "hl")(n2w(YkZ payload)) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&Ke&He&Pa&Co&Le).
assert(Fir:forall ptr n f,Ypk s ptr n f ->Ypk entry ptr n f).
{ intros;apply(Y3g s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(Yi3 i)=eval s(Yi3 i)).
{ intro;apply(YPN s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(globals entry)with(globals z);rewrite Gl;exact Hp).
destruct(YbIS entry fin node hp payload compact clen cf value vlen vf ret Mz H Fit Ne Ke He Pa Co Le(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48)Ptr) (eq_trans(Field 56)Size)Sep Before CS VS PS Sum Run)as(Zero&Cache&Count&Bound&Away).
split;[exact Zero|split;[exact Cache|split;[exact Count|split;[exact Bound|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away by exact High;exact(f_equal(fun m=>m a)Mem).
Qed.
End Qa8K.
Module Qa8L.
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
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qdd.
Import Parameters SourceSemantics.
Import QjB Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QaA QtU QbX QbY Qbe Qr7 Qa7y Q8l.
Local Opaque YkZ.
Import Qa82.
Import alignment.
Import Qa83 Qa87 Qa7s Q8l Qa8K Qrp Qt6 Qrx.
Lemma YwA {F} (s:state 64 F)key base slot w v:Ya s key base ->memory s(base+n2w slot)%w=panSem.Word w ->eval s(panLang.Load One(increment key(n2w slot)))=Some v ->v=ValWord w.
Proof.
intros P M Read;destruct(YgT _ _ _ Read)as(got& ->).
rewrite(YbFd _ _ _ _ _ _ P M Read);reflexivity.
Qed.
Lemma YbIU {F} (s t:state 64 F)tag p:tag=2 \/tag=3 ->Ya s(strlit "k")(n2w 1) ->evaluate(YvS tag p,s)=(None,t) ->t=s.
Proof.
intros Tag K Run;rewrite evaluate_eqn in Run;cbn[YvS evaluate_body eval]in Run;rewrite K in Run.
destruct Tag as[->| ->];change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.
Theorem YbIV {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->Ypk s value vlen vf ->eval s(Yi3 48)=Some(ValWord value) ->eval s(Yi3 56)=Some(ValWord vlen) -> (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YnE clen cf+YnE vlen vf ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->let bytes:=YkZ payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbIU _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbIU _ _ _ _(or_intror eq_refl)K Branch)as ->.
assert(Fi:forall i,eval entry(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s entry node i Node Ne);reflexivity).
exact(YbIT entry last node hp payload compact clen cf value vlen vf ret Map Hp Fit Ne K Pa Co Cl CF VF(eq_trans(Fi 48)Ptr) (eq_trans(Fi 56)Size)Sep Before CS VS PS Sum Header).
Qed.
End Qa8L.
Module Qa8M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import QbC QgX.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6 QgS Qa4.
Import QuD Ql0.
Definition Yzx:=match YW7 with Seq p _=>p|_=>panLang.Skip end.
Example scratch_after_finish:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)Yzx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbIW m m' low q rest:packed_rlp_links m low(q::rest) ->(forall p,In p(q::rest) ->m' p=m p) ->m' q=panSem.Word(YAV rest) /\packed_rlp_links m' low rest.
Proof.
intros(Base&NZ&Link&Tail)Same;split;[rewrite Same by(left;reflexivity);exact Link|].
assert(Keep:forall chain bound,packed_rlp_links m bound chain ->(forall p,In p chain ->m' p=m p) ->packed_rlp_links m' bound chain).
{ induction chain as[|h tl IH];intros bound H Stable;[exact H|];destruct H as(Lo&Valid&Parent&Rem).
split;[exact Lo|split;[exact Valid|split;[rewrite Stable by(left;reflexivity);exact Parent|]]].
apply(IH _ Rem);intros;apply Stable;right;assumption. }
assert(Saved:packed_rlp_links m' (w2n q+48)rest)by(apply(Keep _ _ Tail);intros;apply Same;right;assumption).
eapply(YbGN m' m' rest(w2n q+48)low ltac:(lia)Saved);auto.
Qed.
Lemma YbIX {F} (s t:state 64 F)sp q rest:code s=Yi ->YkH s sp(q::rest) -> (forall mid,evaluate(Yzx,s)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory s p) ->evaluate(YW7,s)=(None,t) ->YkH t sp rest/\YbGJ sp sp(q::rest)rest.
Proof.
intros C(Sp&Low&Top&Links)Protect Run;destruct(Ya5 _ _ _ _ Run)as(mid&Finish&Pop).
change(evaluate(Yzx,s)=(None,mid))in Finish.
pose proof(YbU(strlit "scratch_ptr")_(YbM _ 16)Yzx scratch_after_finish s mid _ C Finish)as Scratch.
destruct(YbIW _ _ _ _ _ Links(Protect _ Finish))as(Parent&Saved).
assert(Tm:Ya mid YbB q)by(unfold Ya;rewrite(Ybg YbB Yzx eq_refl _ _ _ Finish Logic.I);exact Top).
destruct(Yc5 _ _ _ _ Pop)as(value&Read& ->).
assert(V:value=ValWord(YAV rest)).
{ change(eval mid(panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 0)]))=Some value)in Read.
apply(YUa mid q 0(YAV rest)value Tm);[rewrite(proj1 WORD_ADD_0);exact Parent|exact Read]. }
subst value;split;[split;[rewrite<-Sp;exact Scratch|split;[exact Low|split;[unfold YbB,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Saved]]]|right;exists q;split;[reflexivity|lia]].
Qed.
End Qa8M.
Module Qa8N.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QaA QtU QbX QbY Qbe Qr7 Qa7y Q8l.
Local Opaque YkZ.
Import Qa82.
Import alignment.
Import Qa83 Qa87 Q8l Qa8L Qa8M Qo6 Qtf.
Lemma YbIY m low frames:packed_rlp_links m low frames ->forall a,In a frames ->low<=w2n a.
Proof.
revert low;induction frames as[|p rest IH];intros low Links a Member;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Member as[<-|InTail];[exact Base|specialize(IH _ Tail a InTail);lia].
Qed.
Definition YbIZ {F} (s:state 64 F)fr node:=exists hp payload compact clen cf value vlen vf,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n Yy/\memory s node=panSem.Word(n2w 1) /\ memory s(fr+n2w 40)%w=panSem.Word payload/\memory s(fr+n2w 24)%w=panSem.Word compact/\memory s(fr+n2w 32)%w=panSem.Word clen/\ Ypk s compact clen cf/\Ypk s value vlen vf/\memory s(node+n2w 48)%w=panSem.Word value/\ memory s(node+n2w 56)%w=panSem.Word vlen/\ memaddrs s(node+n2w 48)%w/\memaddrs s(node+n2w 56)%w/\ (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) /\w2n node+24<=w2n hp/\ w2n clen+9<dimword 64/\w2n vlen+9<dimword 64/\w2n payload+9<dimword 64/\w2n payload=YnE clen cf+YnE vlen vf.
Theorem YbIa {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbIZ s fr node ->evaluate(Yzx,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbHD in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
destruct(YbIV entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run)as(_&_&_&_&Away).
intros p InP;apply Away;pose proof(YbIY _ _ _ Links p InP);change(w2n Yy)with scratchStart;lia.
Qed.
End Qa8N.
Module Qa8O.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 Qa7y Q8l Qa7x.
Local Opaque YkZ.
Import Qa82.
Import alignment.
Import Qa83 Qud Qa8G Qa8I Qa8N.
Lemma YbIb len first:YnE len first<=w2n len+9.
Proof. unfold YnE;destruct(YbHg len first);pose proof(YbHf len);lia. Qed.
Theorem YbIc {F} (s t:state 64 F)fr node hp fp sp value vlen vf ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbFS=Some(ValWord(n2w 1)) ->memory s node=panSem.Word(n2w 1) ->w2n node+64<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->memory s(node+n2w 48)%w=panSem.Word value ->memory s(node+n2w 56)%w=panSem.Word vlen ->memaddrs s(node+n2w 48)%w ->memaddrs s(node+n2w 56)%w ->Ypk s value vlen vf -> ((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) ->w2n vlen<=heapEnd ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbIZ t fr node.
Proof.
intros M P Ord Fr Node Tag Kind Before Low High Ptr Len Pd Ld First ValueBelow Vsize Run.
destruct(YbIR s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_introl eq_refl)Run)as(next&Next&Adv&Fit).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp)by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n Yy ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;change(w2n Yy)with scratchStart in Lo;lia. }
assert(Addr:forall i,i<=56 ->w2n(node+n2w i)%w=w2n node+i).
{ intros;apply Yq;pose proof(w2n_lt hp);lia. }
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Yi3 i)=Some(ValWord w)).
{ intros i w V D;unfold Yi3;cbn[eval];rewrite(Ybj s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite V;reflexivity|contradiction]. }
assert(Leaves:forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value) ->w2n a+8<=w2n hp).
{ intros a[[<-|[<-|[]]]|[Pos ->]];[rewrite Addr by lia;lia|rewrite Addr by lia;lia|apply ValueBelow;exact Pos]. }
assert(Src:YbIM s(n2w 1)node hp(YnE vlen vf)).
{ right;split;[reflexivity|exists value,vlen,vf;split;[apply Field;assumption|split;[apply Field;assumption|split;[exact First|split;[intros a Live;left;exact(Leaves _ Live)|reflexivity]]]]]. }
destruct(YbIN s t fr node hp(n2w 1)_ ret M(proj1 P)Base Fr Node Tag Src(Apart(byte_align hp)ltac:(lia))Run)as(clen&cf&Buf&Cl&Pay&Clsize&CF&Keep).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Below;apply Keep;[left;exact Below|apply Apart;lia]).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(VF:Ypk t value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Ypk in*;rewrite Pos in*;exact First].
apply(Y3g s t _ _ _ D BE);[apply Old,ValueBelow;reflexivity|exact First]. }
set(count:=YnE clen cf+YnE vlen vf).
assert(Small:count+9<dimword 64).
{ unfold count;pose proof(YbIb clen cf);pose proof(YbIb vlen vf);change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64)with 18446744073709551616;lia. }
assert(Count:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
exists next,(n2w count),hp,clen,cf,value,vlen,vf;split;[exact Next|split;[exact Fit|split;[rewrite Old by lia;exact Kind|]]].
split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact VF|]]]]].
split;[rewrite Old by(rewrite Addr by lia;lia);exact Ptr|split;[rewrite Old by(rewrite Addr by lia;lia);exact Len|]].
split;[rewrite D;exact Pd|split;[rewrite D;exact Ld|split]].
- intros a[Fields|[[Pos ->]|V]];[specialize(Leaves a(or_introl Fields));lia|lia|specialize(Leaves a(or_intror V));lia].
- rewrite Count;change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64)with 18446744073709551616 in*;unfold count in*;repeat split;lia.
Qed.
End Qa8O.
Module Qa8P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe Qjl Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Import Qu8.
Local Opaque Yi.
Import ProtectedGlobal Qo6 Qa4.
Import QuD Qa8M Qa7t Qar.
Example scan_preserves_pointer key:In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->call_global_check key(preserves_key key 4)YrN=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Theorem YbId {F} (s t:state 64 F)sp q rest:code s=Yi ->YkH s sp(q::rest) ->evaluate(YrN,s)=(None,t) ->YkH t sp(q::rest).
Proof.
intros C(Sp&Low&Top&Links)E.
pose proof(YbGF _ _ _ Links)as Bound.
destruct Links as(Base&NZ&Link&Tail).
pose proof(YbGF _ _ _ Tail)as Room.
assert(End:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
assert(Index:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
split;[rewrite<-Sp;apply(YbU _ _(YbM _ 4)_(scan_preserves_pointer _ ltac:(cbn;auto))_ _ _ C E)|].
split;[exact Low|split;[unfold Ya;rewrite(Ybg YbB YrN eq_refl _ _ _ E Logic.I);exact Top|]].
split;[exact Base|split;[exact NZ|split]].
- rewrite(YbHC s t q q C Top);[exact Link|intro Eq;apply(f_equal w2n)in Eq;lia|exact E].
- apply(YbGN(memory s)(memory t)rest(w2n q+48) (w2n q+48) (N.le_refl _)Tail).
intros a Above;apply(YbHC s t q a C Top);[intro Eq;subst a;lia|exact E].
Qed.
Theorem YbIe {F} (s u t:state 64 F)hp fp sp q rest:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->evaluate(YrN,s)=(None,u) -> (forall mid,evaluate(Yzx,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p) ->evaluate(If Yb77 YL8 YW7,u)=(None,t) ->exists next after,YkH t next after/\YbGJ sp next(q::rest)after.
Proof.
intros C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbId s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
destruct(Yb57 _ _ _ _ _ Choice)as[Push|Pop].
- destruct(YbGB s u YrN _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbU _ _(YbM _ 4)YrN(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbGO u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)as(new&Above&Drop&_&New&_).
exists new,(new::q::rest);split;[exact New|left;exists new;auto].
- exists sp,rest;exact(YbIX u t sp q rest Cu Packed Protect Pop).
Qed.
End Qa8P.
Module Qa8Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaC Qms Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe QaZ Qms Qdd Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6.
Import Qa8P Qa8M Qar.
Definition YZE:=If Yb77 YL8 YW7.
Definition YbIf {F} root(start:state 64 F):=forall u sp q rest,reached root start YZE u ->YkH u sp(q::rest) ->forall mid,evaluate(Yzx,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p.
Lemma YbIg {F} (s t:state 64 F)key sp frames:key<>YbB ->YkH t sp frames ->YkH(YcX s t key)sp frames.
Proof. intros N(G&L&T&M);split;[exact G|split;[exact L|split;[apply YcJ;assumption|exact M]]]. Qed.
Theorem YbIh {F} root(start s t:state 64 F)sp q rest:reached root start YhW s ->code s=Yi ->YZ s ->YkH s sp(q::rest) ->YbIf root start ->evaluate(YhW,s)=(None,t) ->exists next after,YkH t next after/\YbGJ sp next(q::rest)after.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Protect Run.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(Yd3 _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(YgT _ _ _ Read)as(node& ->).
destruct(Yd3 _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(YgT _ _ _ Tag)as(k& ->).
destruct(Yd3 _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(Yd3 _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya5 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbB q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YkH entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start YZE mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbId entry mid sp q rest C Initial Scan)as Mid.
destruct(YbIe entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next&after&Final&Move).
exists next,after;split;[repeat(apply YbIg;[discriminate|]);exact Final|exact Move].
Qed.
End Qa8Q.
Module Qvp.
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
Import QaM QJ.
Local Opaque evaluate Yi.
Import Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import Qa82.
Import alignment.
Import Qa83.
Definition YbIi {F} (s:state 64 F) (hp node:word64):=exists value vlen vf,memory s node=panSem.Word(n2w 1) /\w2n node+64<=w2n hp/\ memory s(node+n2w 48)%w=panSem.Word value/\memory s(node+n2w 56)%w=panSem.Word vlen/\ memaddrs s(node+n2w 48)%w/\memaddrs s(node+n2w 56)%w/\Ypk s value vlen vf/\ ((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) /\w2n vlen<=heapEnd.
Lemma YbIj {F} (s t:state 64 F)hp node:memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbIi s hp node ->YbIi t hp node.
Proof.
intros D BE Same(v&n&f&Kind&Before&V&L&VD&LD&First&Sep&Bound).
assert(Field:forall i,i<=56 ->memory t(node+n2w i)%w=memory s(node+n2w i)%w).
{ intros;apply Same;rewrite Yq;[lia|pose proof(w2n_lt hp);lia]. }
exists v,n,f;rewrite Same by lia;rewrite(Field 48 ltac:(lia)),(Field 56 ltac:(lia)),D.
split;[exact Kind|split;[exact Before|split;[exact V|split;[exact L|split;[exact VD|split;[exact LD|split;[|auto]]]]]]].
destruct((n2w 0<+n)%w)eqn:Pos;[|unfold Ypk in*;rewrite Pos in*;exact First].
apply(Y3g s t _ _ _ D BE);[apply Same,Sep;reflexivity|exact First].
Qed.
End Qvp.
Module Qa8R.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QOc QaZ QaY Qam QaK QaO QgI Qf0 QbC Qa1 QdS QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Definition YbIk rhs:prog 64:=Seq(panLang.Store(Op Add[local_arg "stp";local_arg "i"])(Op Xor rhs)) (Assign Local(strlit "i")(increment(strlit "i")(n2w 8))).
Definition YbIl(p:prog 64):=match p with Seq(panLang.Store _(Op Xor rhs))_=>rhs|_=>[]end.
Example absorb_writes_checked:Ya5w=YbIk(YbIl Ya5w) /\Ya5x=YbIk(YbIl Ya5x).
Proof. split;reflexivity. Qed.
Lemma YbIm {F} rhs(s t:state 64 F)base i:Ya s(strlit "stp")base ->Ya s(strlit "i")i ->evaluate(YbIk rhs,s)=(None,t) ->Ya t(strlit "stp")base/\ Ya t(strlit "i")(i+n2w 8)%w/\forall a,a<>(base+i)%w ->memory t a=memory s a.
Proof.
intros B I E;destruct(Ya5 _ _ _ _ E)as(u&W&Next).
destruct(Yvb _ _ _ _ W)as(v&V);destruct(Yyk _ _ _ _ V)as(w& ->).
destruct(YbT _ _ _ _ _ _(Ya60 s "stp" base i B I)V W)as(_&_&Clean).
pose proof(proj1(Ybr _ _ _ _ W))as Lu.
assert(Iu:Ya u(strlit "i")i)by(unfold Ya;rewrite Lu;exact I).
destruct(Yc5 _ _ _ _ Next)as(x&A& ->);rewrite(Ybj _ _ _ _ Iu)in A;injection A as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lu;auto.
Qed.
Lemma YbIn {F} rhs fuel:forall i(s t:state 64 F)base, (i+fuel=17)%nat ->Ya s(strlit "stp")base ->Ya s(strlit "i")(n2w(8*N.of_nat i)) ->evaluate(While absorb_guard(YbIk rhs),s)=(None,t) ->Ya t(strlit "stp")base/\Ywz(keccak_lanes base)(memory s)(memory t).
Proof.
induction fuel as[|fuel IH];intros i s t base Count B I E.
- assert(i=17%nat)by lia;subst i;rewrite evaluate_eqn in E;cbn[evaluate_body absorb_guard eval local_arg]in E;rewrite I in E.
change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact B|intros a _;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s absorb_guard)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as<-;split;[exact B|intros a _;reflexivity]].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbIk rhs,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YaBZ(YbIk rhs)eq_refl(dec_clock s)u _ Body)as Flow;destruct r;contradiction||discriminate E. }
destruct(YbIm rhs(dec_clock s)u base _ B I Body)as(Bu&Iu&Clean).
rewrite word_add_n2w in Iu;replace(8*N.of_nat i+8)with(8*N.of_nat(S i))in Iu by(rewrite Nat2N.inj_succ;lia).
destruct(IH(S i)u t base ltac:(lia)Bu Iu E)as(Bt&Later).
split;[exact Bt|intros a Out;rewrite(Later a Out);apply Clean;intro Eq;apply Out].
exists(8*N.of_nat i);split;[unfold keccak_lane_offsets;apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia]|exact Eq].
Qed.
Import QjB QaA.
Theorem YbIo {F} (s t:state 64 F)base ret:code s=Yi ->Ya s(strlit "stp")base ->evaluate(absorb,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame D Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(branch:=If Ya5v(While absorb_guard Ya5w)(While absorb_guard Ya5x)).
change(evaluate(Seq branch Ya5y,entry)=(Some(panSem.Return ret),last))in Body.
destruct(YdO branch Ya5y entry last ret(fun a b rv R=>Ys8 branch eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(P:Ya entry(strlit "stp")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "stp")base/\Ywz(keccak_lanes base)(memory entry)(memory u)).
{ unfold branch in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;destruct(eval entry Ya5v)as[[[w]| |]|];try discriminate Loop.
destruct(negb _)in Loop;[rewrite(proj1 absorb_writes_checked)in Loop|rewrite(proj2 absorb_writes_checked)in Loop];exact(YbIn _ 17 0 entry u base eq_refl P I Loop). }
destruct A as(Pu&W).
destruct(YrT _ _ _ _ _ _ Tail)as(args&pc&ls&sh&val&mid&Args&L&Perm&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu in Args;injection Args as<-.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C).
assert(Fn:FLOOKUP Yi(strlit "keccak_f1600")=Some([(strlit "stp",One)],(Yh guestFn_keccak_f1600,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
eapply(permutation_frame(set_locals(FEMPTY|++ [(strlit "stp",ValWord base)])(dec_clock u))mid base val);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Perm|exact D|].
exact(Y7K frame _ _ _ W D Own).
Qed.
End Qa8R.
Module Qa8S.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QOc QaZ QaY QgI Qf0 QbC QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QKW QaA QjB.
Lemma YbIp {F} (s t:state 64 F)e1 e2 base:code s=Yi ->eval s e1=Some(ValWord base) ->evaluate(discard "keccak_absorb_block"[e1;e2],s)=(None,t) ->forall frame,YiR(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame Sep Own;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP]in A;rewrite B in A;destruct(eval s e2)as[blk|];[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(absorb,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>refine(YbIo st mid base rv C _ Run frame Sep Own)end.
Unshelve. unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YbIq {F} (s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+136<dimword 64 ->eval s(fst(fst Ya15))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybj _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+136)),(N.leb_spec(i+136)n);try lia;reflexivity.
Qed.
Theorem YbIr {F} (s t:state 64 F)base n i:code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n+136<dimword 64 ->evaluate(Y3m,s)=(None,t) ->exists blocks,let end_:=i+136*blocks in Ya t(strlit "i")(n2w end_) /\end_<=n/\n-end_<136/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ forall frame,YiR(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(n-i)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Nw I B Le Fit E;unfold Y3m in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YbIq s n i Nw I Le Fit)in E;destruct(N.leb_spec(i+136)n)as[More|Done].
2:{ injection E as<-;exists 0;cbn zeta;replace(i+136*0)with i by lia;split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ys8 hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YHL]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(v&Call&Next).
pose proof(Yil _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(Yc5 _ _ _ _ Next)as(w&V& ->);rewrite(Ybj _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(IH(n-(i+136))ltac:(lia)next t(i+136)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)Inext ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists(1+k);cbn zeta;replace(i+136*(1+k))with(i+136+136*k)by lia.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIp(dec_clock s)v(local_arg "stp")YHL base C B Call frame D Own).
Qed.
End Qa8S.
Module Qfe.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ Qaa QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QaZ QaY Qam QaK QaO QgI Qf0 QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QaA Qa8S Qr7 Qbe Qs5 Qdd.
Definition Yok(base size:N):footprint:=fun a=>w2n a<base+size/\ base<w2n a+8.
Lemma YbIs {F} (s t:state 64 F)base size:Yeh s t base size ->forall frame,YiR(cells frame)(Yok base size) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros W frame;apply Y7K;intros a Outside;apply W;unfold Yok in Outside;lia.
Qed.
Lemma copy_call_range {F} (s t:state 64 F)dst src len base n:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->n+32<dimword 64 ->w2n base+n<=dimword 64 ->evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->Yeh s t(w2n base)n.
Proof.
intros C D N Fit Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,N in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>refine(YYC st mid base n rv _ _ Fit Room R)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Fixpoint digest_store_check(p:prog 64):bool:=match p with|panLang.Store a(panLang.Load One _)=>match YAp(strlit "out")a with Some k=>k<=?24|_=>false end|Seq a b=>digest_store_check a&&digest_store_check b|_=>false end.
Lemma YbIt {F} p:digest_store_check p=true ->forall(s t:state 64 F)out,Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(p,s)=(None,t) ->locals t=locals s/\Yeh s t(w2n out)32.
Proof.
induction p;cbn[digest_store_check];intro Ch;try discriminate Ch;intros s t out D Fit E.
- destruct e0;try discriminate Ch;destruct s0;try discriminate Ch.
destruct(YAp _ _)as[off|]eqn:A;[|discriminate Ch];apply N.leb_le in Ch.
destruct(Yvb _ _ _ _ E)as(v&V);destruct(YgT _ _ _ V)as(w& ->).
destruct(YbT _ _ _ _ _ _(YaeY _ _ _ _ _ A D)V E)as(_&_&Keep).
split;[exact(proj1(Ybr _ _ _ _ E))|intros a Outside;apply Keep;intro Eq;subst a;rewrite Yq in Outside by lia;lia].
- apply andb_true_iff in Ch as(Left&Right);destruct(Ya5 _ _ _ _ E)as(u&Part&Tail).
destruct(IHp1 Left _ _ _ D Fit Part)as(Lu&A).
destruct(IHp2 Right _ _ out ltac:(unfold Ya;rewrite Lu;exact D)Fit Tail)as(Lt&B).
split;[congruence|intros a Outside;rewrite(B a Outside);exact(A a Outside)].
Qed.
Definition YbIu:=match hash_tail with Seq _(Seq _(Seq _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YbIv:=match YbIu with If _ a _=>a|_=>panLang.Skip end.
Example digest_store_sites:digest_store_check YbIv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbIw {F} (s t:state 64 F)out:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(YbIu,s)=(None,t) ->forall frame,YiR(cells frame)(Yok(w2n out)32) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C D Room E;apply YbIs.
change(evaluate(If(match YbIu with If g _ _=>g|_=>panLang.Const(n2w 0)end)YbIv(discard "memcpy"[local_arg "out";local_arg "stp";panLang.Const(n2w 32)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(proj2(YbIt _ digest_store_sites s t out D Room E))|].
apply(copy_call_range _ _(local_arg "out")(local_arg "stp")(panLang.Const(n2w 32))out 32 C D eq_refl ltac:(vm_compute;reflexivity)Room E).
Qed.
End Qfe.
Module Qpy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qax QN QU.
Open Scope N_scope.
Import panLang.
Import Qa1 QT QJ.
Local Opaque evaluate.
Import QjB QaA.
Import Ast.
Import QeM.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import asm.
Import Qdd QdH QaZ QkL QaB QZH Qrp.
Fixpoint ends_in_return(p:prog 64):bool:=match p with panLang.Return _=>true|Seq _ b=>ends_in_return b|_=>false end.
Lemma YbIx {F} p:ends_in_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intros Q st t E;try discriminate Q.
- destruct(Ya5 _ _ _ _ E)as(u&_&Tail);exact(IHp2 Q u t Tail).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma Y95 {F} (s t:state 64 F)g early later val:ends_in_return early=true ->evaluate(Seq(If g early panLang.Skip)later,s)=(Some(panSem.Return val),t) ->exists w,eval s g=Some(ValWord w) /\ (if bool_decide(w=n2w 0)then evaluate(later,s)else evaluate(early,s))=(Some(panSem.Return val),t).
Proof.
intros Ends Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
exists w;split;[reflexivity|];destruct(bool_decide(w=n2w 0));cbn[negb]in Run.
- rewrite(evaluate_eqn panLang.Skip)in Run;exact Run.
- destruct(evaluate(early,s))as[[r|]u]eqn:A;[exact Run|exfalso;exact(YbIx _ Ends s u A)].
Qed.
Definition YbIy(tag len:word 64):word 64:=if bool_decide(tag=n2w 0)then n2w 33 else if(len<+n2w 32)%w then len else n2w 33.
Definition Y0F(child tag len:word 64):word 64:=if bool_decide(child=n2w 0)then n2w 1 else YbIy tag len.
Lemma YbIz {F} (s:state 64 F)key a w:Ya s key a ->eval s(Cmp Equal(Var Local key)(panLang.Const(n2w 0)))=Some(ValWord w) ->bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros A;cbn[eval];rewrite A;cbn[ValWord word_cmp];destruct(bool_decide(a=n2w 0));intros[= <-];reflexivity.
Qed.
Lemma YbJ0 {F} (s:state 64 F)key base off a w:Ya s key base ->memory s(base+n2w off)%w=panSem.Word a ->eval s(Cmp Equal(panLang.Load One(increment key(n2w off)))(panLang.Const(n2w 0)))=Some(ValWord w) ->bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros Base Cell G;change(match eval s(panLang.Load One(increment key(n2w off)))with|Some(Val(Word x))=>Some(ValWord(if word_cmp Equal x(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord w))in G.
destruct(eval s(panLang.Load One(increment key(n2w off))))as[[[v]| |]|]eqn:Read;try discriminate G.
rewrite(YbFd s key base off a v Base Cell Read)in G;cbn[word_cmp]in G;destruct(bool_decide(a=n2w 0));injection G as<-;reflexivity.
Qed.
Ltac reference_prefix C Child Tag Run Rest:=let w1:=fresh "w1" in let G1:=fresh "G1" in let R1:=fresh "R1" in let w2:=fresh "w2" in let G2:=fresh "G2" in let R2:=fresh "R2" in let Tag0:=fresh "Tag0" in let mid:=fresh "mid" in let Guard:=fresh "Guard" in lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>destruct(Y95 st _ g p q _ eq_refl Run)as(w1&G1&R1)end;rewrite(YbIz _ _ _ _ Child G1)in R1;unfold Y0F;lazymatch type of Child with Ya _ _ ?c=>destruct(bool_decide(c=n2w 0))eqn:IsZero end; [lazymatch type of R1 with context[evaluate(?p,_)]=>let E:=fresh in pose proof R1 as E;cbn[negb]in E;lazymatch type of E with evaluate(?a,_)=_=>exact(Ya1a(n2w 1)a eq_refl _ _ _ E)end end|];cbn[negb]in R1;lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>destruct(Y95 st _ g p q _ eq_refl R1)as(w2&G2&R2)end;lazymatch type of Tag with memory ?st ?c=panSem.Word ?tag=>assert(Tag0:memory st(c+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag);rewrite(YbJ0 st _ c 0 tag w2 Child Tag0 G2)in R2;unfold YbIy;destruct(bool_decide(tag=n2w 0))eqn:IsHash end;cbn[negb]in R2; [lazymatch type of R2 with evaluate(?p,_)=_=>exact(Ya1a(n2w 33)p eq_refl _ _ _ R2)end|];lazymatch type of R2 with evaluate(Seq ?p ?q,?st)=_=>destruct(YdO p q _ _ _(fun a b v R=>Ys8 p eq_refl a b(Some(panSem.Return v))R)R2)as(mid&Guard&Rest)end;apply YIy in Guard;[subst mid|exact C].
Theorem YbJ1 {F} (s t:state 64 F)child tag len ret:code s=Yi ->Ya s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->evaluate(Yh guestFn_node_ref_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y0F child tag len).
Proof.
intros Code Child Tag Len Run;cbv[Yh guestFn_node_ref_len body]in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&last&Read&Check&_).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YbFd s _ child 16 len w Child Len Read)as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;destruct(Y95 entry _ g p q _ eq_refl Check)as(result&G&Out)end.
assert(W:Ya entry(strlit "rl")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite W in G;cbn[ValWord word_cmp]in G;destruct((len<+n2w 32)%w);injection G as<-.
- change(evaluate(panLang.Return(Var Local(strlit "rl")),entry)=(Some(panSem.Return ret),last))in Out.
apply Yvs in Out;change(FLOOKUP(locals entry)(strlit "rl")=Some ret)in Out;rewrite W in Out;now injection Out.
- change(evaluate(panLang.Return(panLang.Const(n2w 33)),entry)=(Some(panSem.Return ret),last))in Out;apply Yvs in Out;now injection Out.
Qed.
Theorem YbJ2 {F} (s t:state 64 F)child tag len ret:code s=Yi ->Ya s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y0F child tag len).
Proof.
intros Code Child Tag Len Run;cbv[Yh guestFn_node_write_ref body]in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(ptr&after&_&Next&_).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&last&Read&Check&_).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in*end.
assert(Ptr:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YbFd saved _ child 16 len w Ptr Len Read)as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;destruct(Y95 entry _ g p q _ eq_refl Check)as(result&G&Out)end.
assert(W:Ya entry(strlit "rl")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite W in G;cbn[ValWord word_cmp]in G;destruct((len<+n2w 32)%w);injection G as<-.
- cbn[bool_decide]in Out||idtac.
lazymatch type of Out with context[evaluate(Seq ?p(panLang.Return(Var Local _)),_)] =>change(evaluate(Seq p(panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last))in Out;destruct(YaG p _ _ _ _ eq_refl Out)as(u&Copy&Ret);pose proof(Ybg(strlit "rl")p eq_refl _ _ _ Copy I)as Kept end.
apply Yvs in Ret;change(FLOOKUP(locals u)(strlit "rl")=Some ret)in Ret;rewrite Kept,W in Ret;now injection Ret.
- lazymatch type of Out with context[evaluate(DecCall ?k ?sh ?f ?es ?p,_)] =>change(evaluate(DecCall k sh f es p,entry)=(Some(panSem.Return ret),last))in Out end.
destruct(Ybd _ _ _ _ _ _ _ _ Out)as(args&pc&ls&sh&h&u1&u2&_&_&_&Tail&_).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(Ya1a(n2w 33)p eq_refl _ _ _ Tail)end.
Qed.
End Qpy.
Module QgF.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ Qaa QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QaZ QaY Qam QgI Qf0 QaB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QaA Qa8S Qr7 Qbe.
Import Qfe ProtectedGlobal QvV Qam Qaa.
Import alignment.
Definition YzR frame(st pad out:word64) :=YiR(cells frame)(Yok(w2n st)200) /\ YiR(cells frame)(Yok(w2n pad)136) /\ YiR(cells frame)(Yok(w2n out)32).
Lemma YbJ3 frame st:w2n st+200<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(keccak_lanes st).
Proof.
intros Room D a H(off&In& ->);apply(D _ H);unfold keccak_lane_offsets in In;apply in_map_iff in In as(i& <- &Inside).
apply in_seq in Inside;unfold Yok;rewrite Yq by lia;lia.
Qed.
Definition YbJ4 e v:=panLang.StoreByte e v:prog 64.
Lemma YbJ5 {F} (s t:state 64 F)e v addr(pad:word64):eval s e=Some(ValWord addr) ->w2n pad<=w2n addr<w2n pad+136 ->evaluate(YbJ4 e v,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall frame,YiR(cells frame)(Yok(w2n pad)136) ->holds frame(memory s) ->holds frame(memory t).
Proof. intros A Bound E;destruct(YG3 _ _ _ _ _ _ _ A Bound E)as(L&G&W);split;[exact L|split;[exact G|apply YbIs,W]]. Qed.
Definition YbJ6:exp 64:=Op Add[Ya16;local_arg "rem"].
Definition YbJ7:exp 64:=Op Add[Ya16;panLang.Const(n2w 135)].
Definition YbJ8:exp 64:=Op Or[LoadByte YbJ7;panLang.Const(n2w 128)].
Definition YbJ9:=discard "keccak_absorb_block"[local_arg "stp";Ya16].
Definition YbJA:=Seq YbIu(panLang.Return(panLang.Const(n2w 0))).
Theorem YbJB {F} (s t:state 64 F)st pad out rem ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "rem")(n2w rem) ->rem<136 ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_tail,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Rs Rp Ro E frame(Fs&Fp&Fo)Own.
set(tag1:=YbJ4 YbJ6(panLang.Const(n2w 1)));set(tag2:=YbJ4 YbJ7 YbJ8).
change(evaluate(Seq tag1(Seq tag2(Seq YbJ9 YbJA)),s)=(Some(panSem.Return ret),t))in E.
destruct(YdO tag1 _ s t ret(fun a b v R=>Y40 tag1 eq_refl a b _ R)E)as(u&T1&Rest).
assert(A:eval s YbJ6=Some(ValWord(pad+n2w rem)%w)).
{ unfold YbJ6,Ya16,local_arg;cbn[eval extra.OPT_MMAP];rewrite Pad,Rem;change(Some(ValWord(pad+(n2w rem+n2w 0))%w)=Some(ValWord(pad+n2w rem)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbJ5 _ _ _ _ _ pad A ltac:(rewrite Yq by lia;lia)T1)as(Lu&Gu&Keep1).
destruct(YdO tag2 _ u t ret(fun a b v R=>Y40 tag2 eq_refl a b _ R)Rest)as(z&T2&Tail).
assert(Pu:FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite Gu;exact Pad).
pose proof(YdQ u _ _ 135 Pu)as Addr.
destruct(YbJ5 _ _ _ _ _ pad Addr ltac:(rewrite Yq by lia;lia)T2)as(Lz&Gz&Keep2).
destruct(YaG YbJ9 YbJA z t ret eq_refl Tail)as(v&Abs&End).
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ T2),(evaluate_code_invariant _ _ _ _ T1);exact C).
assert(Sz:eval z(local_arg "stp")=Some(ValWord st))by(cbn[eval local_arg];rewrite Lz,Lu;exact St).
pose proof(YbIp z v(local_arg "stp")Ya16 st Cz Sz Abs frame(YbJ3 frame st Rs Fs) (Keep2 frame Fp(Keep1 frame Fp Own)))as Final.
destruct(YaG YbIu _ v t ret eq_refl End)as(last&W&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
refine(YbIw v last out(eq_trans(evaluate_code_invariant _ _ _ _ Abs)Cz)_ Ro W frame Fo Final).
unfold Ya;rewrite(Yil _ _ _ _ Abs),Lz,Lu;exact Out.
Qed.
End QgF.
Module Qa8T.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QaZ QaY QgI Qf0 QaB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QaA Qa8S Qr7 Qbe.
Import Qfe QUi ProtectedGlobal Qa4.
Import alignment.
Import QgF Qax.
Lemma YbJC {F} (s t:state 64 F)dst size(base:word64) :code s=Yi ->eval s dst=Some(ValWord base) ->size+32<dimword 64 ->YC1(YC1 0 size 32)size 8=size ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(discard "memzero"[dst;panLang.Const(n2w size)],s)=(None,t) ->globals t=globals s/\ Yeh s t(w2n base)size.
Proof.
intros C D Fit End Al Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite D in Args;injection Args as<-.
destruct(Y9D s mid size base pc ls sh rv Fit End C L Al Room R)as(G&W).
split;[exact G|intros a Sep;apply W;unfold Yym;lia].
Qed.
Theorem YbJD {F} (s t:state 64 F)st pad out rem ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "rem")(n2w rem) ->rem<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Seq Ya18(Seq Ya17 hash_tail),s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Al Rs Rp Ro E frame P Own.
destruct(YaG Ya18 _ s t ret eq_refl E)as(u&Clear&Rest).
destruct(YaG Ya17 _ u t ret eq_refl Rest)as(v&Copy&Tail).
destruct(YbJC s u Ya16 136 pad C Pad eq_refl eq_refl Al Rp Clear)as(Gu&Wu).
pose proof(Yil _ _ _ _ Clear)as Lu.
pose proof(Yil _ _ _ _ Copy)as Lv.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Clear);exact C).
assert(Pu:eval u Ya16=Some(ValWord pad))by(cbn[Ya16 eval];rewrite Gu;exact Pad).
assert(Ru:eval u(local_arg "rem")=Some(ValWord(n2w rem)))by(cbn[local_arg eval];rewrite Lu;exact Rem).
pose proof(Qfe.copy_call_range u v _ _ _ pad rem Cu Pu Ru ltac:(change(rem+32<18446744073709551616);lia)ltac:(lia)Copy)as Wv.
pose proof(YbU(strlit "keccak_pad")_(@YbM F _ 4)Ya17 eq_refl u v None Cu Copy)as Gv.
apply(YbJB v t st pad out rem ret);try assumption.
- rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu.
- rewrite Gv,Gu;exact Pad.
- unfold Ya;rewrite Lv,Lu;exact St.
- unfold Ya;rewrite Lv,Lu;exact Out.
- unfold Ya;rewrite Lv,Lu;exact Rem.
- apply(YbIs u v _ _ Wv);[intros a H[A B];apply(proj1(proj2 P)a H);unfold Yok;lia|].
exact(YbIs s u _ _ Wu frame(proj1(proj2 P))Own).
Qed.
End Qa8T.
Module QwJ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qxe QaQ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDF(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiR(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y7K frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDM _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QaZ QaY QgI Qf0 Qa1 QaB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QaA QjB Qa8S Qr7 Qbe.
Import Qfe ProtectedGlobal Qa4.
Import alignment.
Import QgF Qa8T QN.
Lemma YbJE {F} (s t:state 64 F)st pad out n i ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->n-i<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1B,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw I Le Fit Small Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval extra.OPT_MMAP local_arg]in V;rewrite Nw,I in V.
change(Some(ValWord(n2w n-n2w i)%w)=Some value)in V;injection V as<-.
assert(D:(n2w n-n2w i:word64)%w=n2w(n-i)).
{ rewrite<- (n2w_w2n(n2w n-n2w i:word64)%w)at 1.
rewrite word_sub_w2n;[|apply WORD_LS];rewrite !w2n_n2w,!N.mod_small by lia;auto. }
rewrite D in Body;refine(YbJD(set_var(strlit "rem")(ValWord(n2w(n-i)))s)last st pad out(n-i)ret C Pad _ _ _ Small Al Rs Rp Ro Body frame P Own).
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[exact St|exact Out|reflexivity].
Qed.
Lemma YbJF {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n+136<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1E,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(YdO Y3m Ya1B entry last ret(fun a b v R=>Ys8 Y3m eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbIr entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks&Idx&Le&Small&Other&W).
pose proof(YbU(strlit "keccak_pad")_(@YbM F _ 6)Y3m eq_refl entry u None C Loop)as Gu.
refine(YbJE u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbJ3 frame st Rs(proj1 P))Own).
Qed.
Theorem YbJG {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0m Ya1E))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaG Ya0m _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbJC entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(Yil _ _ _ _ Clear)as Lu.
refine(YbJF u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbIs entry u _ _ W frame(proj1 P)Own).
Qed.
End QwJ.
Module QGu.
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
Import QaQ QN QaM QJ QT Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbJH key size(tail:prog 64) :=DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall key One(strlit "alloc")[Const(n2w size)]tail).
Import Qbe.
Definition YbJI:=Yh guestFn_recover_sender_with_chain_id.
Definition YbJJ:=Yh guestFn_recover_transaction_public_key.
Definition YbJK:=match YbJI with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YbJL:=Seq(StoreByte(loc "pk")(Const(n2w 4)))YbJK.
Definition YbJM:=match YbJJ with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QGu.
Module QcB.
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
Import QaB QT QU QN Qad Qax QaM Ql3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ymm key size:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w size)].
Lemma Ytu {F} (s t:state 64 F)key size hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->size<dimword 64 ->evaluate(Ymm key size,s)=(None,t) ->let next:=Yac hp(n2w size)in w2n hp+size<=w2n next/\w2n next<=w2n Yy/\aligned 3 next/\ globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp).
Proof.
intros C Hp Hi Fit E;unfold Ymm in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
split;[exact Room|split;[exact Lim|split;[apply aligned_align|]]].
change((globals z|+ (key,ValWord hp))=((globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w size)))) |+ (key,ValWord hp)));rewrite G;reflexivity.
Qed.
Definition YbJN:=match Yh guestFn_keccak_init with Seq _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition Yb5 {F} (s:state 64 F) (st pad frontier:word 64):=FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ aligned 3 st/\aligned 3 pad/\w2n st+200<=w2n pad/\w2n pad+136<=w2n frontier.
Theorem YbJO {F} (s t:state 64 F)hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_keccak_init,s)=(Some(panSem.Return ret),t) ->let st:=Yac hp(n2w 192)in let pad:=Yac st(n2w 200)in let frontier:=Yac pad(n2w 136)in Yb5 t st pad frontier/\ FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\w2n hp+192<=w2n st.
Proof.
intros C Hp Hi E st pad frontier.
change(evaluate(Seq(Ymm(strlit "keccak_rc")192)(Seq(Ymm(strlit "keccak_st")200) (Seq(Ymm(strlit "keccak_pad")136)YbJN)),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG(Ymm(strlit "keccak_rc")192)_ s t ret eq_refl E)as(a&Rc&E1).
destruct(YaG(Ymm(strlit "keccak_st")200)_ a t ret eq_refl E1)as(b&State&E2).
destruct(YaG(Ymm(strlit "keccak_pad")136)_ b t ret eq_refl E2)as(c&Pad&End).
destruct(Ytu s a _ 192 hp C Hp Hi eq_refl Rc)as(R1&Hi1&Al1&G1).
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Rc)C).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord st))by(rewrite G1,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytu a b _ 200 st Ca Ha Hi1 eq_refl State)as(R2&Hi2&Al2&G2).
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ State)Ca).
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord pad))by(rewrite G2,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytu b c _ 136 pad Cb Hb Hi2 eq_refl Pad)as(R3&Hi3&Al3&G3).
assert(Cc:code c=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pad)Cb).
assert(G:globals t=globals c).
{ eapply(globals_check_sound(fun _=>false)_ YbJN eq_refl c t _ Cc End).
Unshelve. intros f H;discriminate H. }
unfold Yb5;rewrite G,G3,G2,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End QcB.
Module Qtg.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaQ QT QN QU.
Open Scope N_scope.
Import QaY QgI Qf0 QaB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA Qr7 Qbe.
Import Qfe ProtectedGlobal.
Import alignment.
Import QgF Qax QN QwJ QKt Qex Qgh Qak QaQ Qad.
Lemma YbJP {F} (s t:state 64 F)src len dst st pad out n:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(YbJG entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YbJQ:=discard "keccak256"[Op Add[local_arg "pubkey65";panLang.Const(n2w 1)];panLang.Const(n2w 64);local_arg "h"].
Definition YbJR:=discard "memcpy"[local_arg "out20";Op Add[local_arg "h";panLang.Const(n2w 12)];panLang.Const(n2w 20)].
Definition YbJS:=discard "heap_release"[local_arg "mark"].
Definition YbJT:=Seq YbJQ(Seq YbJR(Seq YbJS(panLang.Return(panLang.Const(n2w 0))))).
Theorem YbJU {F} (s t:state 64 F)hp out st pad ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out20")out ->w2n hp<=w2n Yy ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+20<=dimword 64 ->evaluate(Yh guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad hp ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp St Pad Out Hi As Ap Rs Rp Ro E frame P D Own.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK L0)as ->.
destruct(YmR(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&Allocate&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yey in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w 32))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem1&Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
lazymatch type of E1 with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Ch:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
assert(H:Ya entry(strlit "h")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Room32:w2n hp+32<=dimword 64)by(specialize(Room Hi);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room;pose proof(w2n_lt(Yac hp(n2w 32)));lia).
change(evaluate(YbJT,entry)=(Some(panSem.Return ret),t1))in E1.
destruct(YaG YbJQ _ entry t1 ret eq_refl E1)as(u&Hash&E2).
assert(Sg:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact St).
assert(Pg:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact Pad).
assert(Own1:holds frame(memory entry))by(change(memory entry)with(memory z1);rewrite Mem1;exact Own).
pose proof(YbJP entry u(Op Add[local_arg "pubkey65";panLang.Const(n2w 1)]) (panLang.Const(n2w 64)) (local_arg "h")st pad hp 64 Ch Sg Pg H eq_refl eq_refl As Ap Rs Rp Room32 Hash frame P Own1)as Hu.
destruct(YaG YbJR _ u t1 ret eq_refl E2)as(v&Copy&E3).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Ch).
assert(Ou:Ya u(strlit "out20")out)by(unfold Ya;rewrite(Yil _ _ _ _ Hash);unfold entry,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
pose proof(Qfe.copy_call_range u v(local_arg "out20") (Op Add[local_arg "h";panLang.Const(n2w 12)]) (panLang.Const(n2w 20))out 20 Cu Ou eq_refl eq_refl Ro Copy)as W.
pose proof(YbIs u v _ _ W frame D Hu)as Hv.
destruct(YaG YbJS _ v t1 ret eq_refl E3)as(z&Release&End).
destruct(YbP _ _ _ _ _ Release Logic.I)as(vs&pc&ls&sh&rv&last&Args&L&Run&_& ->).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu).
assert(Saved:Ya v(strlit "mark")hp)by(unfold Ya;rewrite(Yil _ _ _ _ Copy),(Yil _ _ _ _ Hash);unfold entry,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Saved in Args;injection Args as<-.
unfold lookup_code in L;rewrite Cv,Yafq in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(rel:=a)in*end.
assert(Arg:Ya rel(strlit "m")hp)by(unfold rel,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEw rel last hp rv Arg Run)as(_&Mem).
destruct(YmR(set_locals(locals v)last)t1(panLang.Const(n2w 0)) (n2w 0)ret eq_refl End)as(-> & ->).
change(holds frame(memory last));rewrite Mem;exact Hv.
Qed.
Import QcB.
Corollary YbJV {F} (s t:state 64 F)hp out st pad frontier ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Yb5 s st pad frontier ->Ya s(strlit "out20")out ->w2n hp<=w2n Yy ->w2n out+20<=dimword 64 ->evaluate(Yh guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->forall frame,(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp(St&Pad&As&Ap&Left&Right)Out Hi Fit E frame Above Below D Own.
pose proof(w2n_lt frontier)as Bound.
refine(YbJU s t hp out st pad ret C Hp St Pad Out Hi As Ap ltac:(lia)ltac:(lia)Fit E frame _ D Own).
unfold YzR,YiR,Yok;repeat split;intros a Cell[L R];specialize(Above a Cell);specialize(Below a Cell);lia.
Qed.
End Qtg.
Module Qa8U.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI Qf0 QtU QbX QbY Qbe Qgh Qr7 QaN Q8l.
Local Opaque YkZ.
Import alignment.
Import Qa83 Qgh Qpy QaY Qtg QgF QaQ.
Definition YbJW:=match Yh guestFn_node_hash_cached with|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem YbJX {F} (s t:state 64 F)node dst st pad n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(Yi3 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n dst+32<=dimword 64 ->evaluate(YbJW,s)=(Some(panSem.Return ret),t) ->ret=ValWord dst/\memory t(node+n2w 24)%w=panSem.Word dst/\ forall frame,YzR frame st pad dst ->~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Node Dst Len Fit As Ap Rs Rp Ro E.
lazymatch type of E with evaluate(?body,_)=_=>unfold YbJW in E end.
lazymatch type of E with evaluate(_,?src)=_=>change(evaluate(Seq(discard "keccak256"[Yi3 8;Yi3 16;Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),src)=(Some(panSem.Return ret),t))in E end.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl E)as(u&Hash&Tail);pose proof(Ybg(strlit "node")p eq_refl s u _ Hash Logic.I)as LN;pose proof(Ybg(strlit "h")p eq_refl s u _ Hash Logic.I)as LD end.
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Store&Done).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite LN;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite LD;exact Dst).
destruct(YbT u v _(Var Local(strlit "h"))_ dst(Ybj u _ _ _ Nu)Du Store)as(_&W&Away).
pose proof(proj1(Ybr _ _ _ _ Store))as Lv.
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(YmR v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
intros frame Perm Sep Own;apply(holds_local frame(memory u));[intros a Ha;apply Away;intro Eq;subst a;contradiction|].
exact(YbJP s u(Yi3 8)(Yi3 16)(Var Local(strlit "h"))st pad dst n C St Pad Dst Len Fit As Ap Rs Rp Ro Hash frame Perm Own).
Qed.
End Qa8U.
Module Qa8V.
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
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qdd.
Import Parameters SourceSemantics.
Import QjB Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QaA QtU QbX QbY Qbe Qgh Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qa83 Qgh QgF QaQ Qbt Qa8U Qpy QZH.
Theorem YbJY {F} (s t:state 64 F)node hp st pad n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Ya s(strlit "node")node ->eval s(Yi3 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->evaluate(Yh guestFn_node_hash_cached,s)=(Some(panSem.Return ret),t) ->exists hash,ret=ValWord hash/\forall frame,(w2n hp+32<=w2n Yy ->YzR frame st pad hp) -> ~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Node Len Size Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
destruct(YgT _ _ _ Read)as(cached& ->).
lazymatch type of Body with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y95 entry last g early later ret eq_refl Body)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")cached)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Z;injection G as<-.
- lazymatch type of More with context[evaluate(Seq ?guard(DecCall ?key ?sh ?fn ?args ?tail),_)] =>change(evaluate(Seq guard(DecCall key sh fn args tail),entry)=(Some(panSem.Return ret),last))in More;destruct(YdO guard _ _ _ _(fun a b v R=>Ys8 guard eq_refl a b(Some(panSem.Return v))R)More)as(mid&Test&AllocBody)end.
apply YIy in Test;[subst mid|exact(proj1 Map)].
destruct(Ybd _ _ _ _ _ _ _ _ AllocBody)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite(proj1 Map)in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
apply(Yd8 _ _(n2w 32)_)in Alloc;[|exact(proj1 Map)|exact A].
destruct Alloc as(p&Gp&Room&Lim& -> &Mem&Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Gp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(out:=st)in Tail end.
assert(Keys:Ya out(strlit "node")node/\Ya out(strlit "h")hp).
{ unfold out,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Ost:FLOOKUP(globals out)(strlit "keccak_st")=Some(ValWord st))by(change(globals out)with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact St).
assert(Opad:FLOOKUP(globals out)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals out)with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact Pad).
assert(LenOut:eval out(Yi3 16)=Some(ValWord(n2w n))).
{ rewrite(YPN s out node 16 Node(proj1 Keys)Dz);[exact Len|exact(f_equal(fun m=>m(node+n2w 16)%w)Mem)]. }
destruct(YbJX out fin node hp st pad n ret(eq_trans Cz(proj1 Map))Ost Opad(proj1 Keys)(proj2 Keys)LenOut Size As Ap Rs Rp ltac:(pose proof(w2n_lt Yy);lia)Tail)as(-> &W&Keep).
exists hp;split;[reflexivity|];intros frame Perm Sep Own;apply(Keep frame(Perm ltac:(lia))Sep).
change(holds frame(memory z));rewrite Mem;exact Own.
- change(evaluate(panLang.Return(Var Local(strlit "cached")),entry)=(Some(panSem.Return ret),last))in More.
destruct(YmR entry last(Var Local(strlit "cached"))cached ret K More)as[-> ->].
exists cached;split;[reflexivity|intros;assumption].
Qed.
End Qa8V.
Module Qa8W.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qep Qgh Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qgh Qpy Qfe QaY.
Definition YbJZ(src:exp 64):prog 64:=Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 160))) (Seq(discard "memcpy"[increment(strlit "dst")(n2w 1);src;panLang.Const(n2w 32)])(panLang.Return(panLang.Const(n2w 33)))).
Theorem YbJa {F} (s t:state 64 F)dst src ret:code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->evaluate(YbJZ src,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 33) /\Yeh s t(w2n dst)33.
Proof.
intros C Dst Room Run;unfold YbJZ in Run;destruct(Yb9Y _ _ _ _ _ _ Run)as(u&Lead&Tail).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Tail)as(v&Copy&Ret)end.
destruct(YG3(Var Local(strlit "dst"))_ s u dst(w2n dst)1 Dst ltac:(lia)Lead)as(Loc&_&Frame).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Loc;exact Dst).
assert(Offset:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
pose proof(Qfe.copy_call_range u v(increment(strlit "dst")(n2w 1))src(panLang.Const(n2w 32)) (dst+n2w 1)%w 32(eq_trans(evaluate_code_invariant _ _ _ _ Lead)C) (Ybj _ _ _ _ Du)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Offset;lia)Copy)as Bytes.
destruct(YmR v t(panLang.Const(n2w 33)) (n2w 33)ret eq_refl Ret)as[-> ->];split;[reflexivity|].
intros a Away;change(memory v a=memory s a);rewrite Bytes by(rewrite Offset;lia);apply Frame;lia.
Qed.
Theorem YbJb {F} (s t:state 64 F)dst ret:Ya s(strlit "child")(n2w 0) ->Ya s(strlit "dst")dst ->evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1) /\Yeh s t(w2n dst)1.
Proof.
intros Child Dst Run;cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y95 s t g p q ret eq_refl Run)as(w&G&Out)end.
rewrite(YbIz _ _ _ _ Child G)in Out;cbn[bool_decide negb]in Out.
change(evaluate(Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 128)))(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in Out.
destruct(Yb9Y _ _ _ _ _ _ Out)as(u&Store&Done).
destruct(YG3(Var Local(strlit "dst"))_ s u dst(w2n dst)1 Dst ltac:(lia)Store)as(_&_&Frame).
destruct(YmR u t(panLang.Const(n2w 1)) (n2w 1)ret eq_refl Done)as[-> ->];split;[reflexivity|exact Frame].
Qed.
End Qa8W.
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB Qdd.
Import Parameters SourceSemantics.
Import QjB ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QaA QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qpy Qfe QZH Qa8W Qrp.
Theorem YbJc {F} (s t:state 64 F)child tag len dst ret:code s=Yi ->Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y0F child tag len) /\Yeh s t(w2n dst)(w2n(Y0F child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(YbJ2 s t child tag len ret C Child Tag Len Run)|].
unfold Y0F;destruct(bool_decide(child=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(YbJb s t dst ret Child Dst Run)).
- cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y95 s t g p q _ eq_refl Run)as(w1&G1&R1)end.
rewrite(YbIz _ _ _ _ Child G1),Z in R1;cbn[negb]in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y95 s t g p q _ eq_refl R1)as(w2&G2&R2)end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(YbJ0 s _ child 0 tag w2 Child Tag0 G2)in R2.
unfold YbIy;destruct(bool_decide(tag=n2w 0))eqn:Hash;cbn[negb]in R2.
+exact(proj2(YbJa s t dst(panLang.Load One(increment(strlit "child")(n2w 24)))ret C Dst Room R2)).
+destruct Small as[Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(YdO p q _ _ _(fun a b v R=>Ys8 p eq_refl a b(Some(panSem.Return v))R)R2)as(mid&Guard&Rest)end.
apply YIy in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rp&u&_&Next& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&last&Read&Choice& ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in*end.
assert(Ch:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(YgT _ _ _ Read)as(got& ->);pose proof(YbFd saved _ child 16 len got Ch Len Read)as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;destruct(Y95 entry _ g p q _ eq_refl Choice)as(w&G&Out)end.
assert(Keys:Ya entry(strlit "rl")len/\Ya entry(strlit "dst")dst).
{ unfold entry,saved,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn[eval]in G;rewrite(proj1 Keys)in G;cbn[ValWord asm.word_cmp]in G;rewrite Inline in G;injection G as<-.
lazymatch type of Out with context[evaluate(Seq ?p(panLang.Return(Var Local _)),_)] =>change(evaluate(Seq p(panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last))in Out;destruct(YaG p _ _ _ _ eq_refl Out)as(z&Copy&Ret)end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len))))by(rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32)in Inline.
pose proof(Qfe.copy_call_range entry z(Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl"))dst(w2n len)C(proj2 Keys)L ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Range.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval z _)as[rv|];[|discriminate];destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate].
exact Range.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qa83 Qfe QgF QaQ Qbt Qpy QZH Qa8V Qa8W.
Definition YbJd:=DecCall(strlit "h")One(strlit "node_hash_cached")[Var Local(strlit "child")] (YbJZ(Var Local(strlit "h"))).
Theorem YbJe {F} (s t:state 64 F)child dst hp st pad n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->memory s(child+n2w 16)%w=panSem.Word(n2w n) ->memaddrs s(child+n2w 16)%w ->n+136<dimword 64 ->evaluate(YbJd,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 33) /\forall frame,(w2n hp+32<=w2n Yy ->YzR frame st pad hp) ->~cells frame(child+n2w 24)%w ->YiR(cells frame)(Yok(w2n dst)33) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Ch Dst Room Cell Dom Size Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&fin&A&L&Hash&Write& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(Yh guestFn_node_hash_cached,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(Yed _ _ _ _ _ _ _ _ Fn L)as(a& [= <-] &Arg& ->).
lazymatch type of Hash with evaluate(_,?st)=_=>set(entry:=st)in Hash end.
assert(Len:eval entry(Yi3 16)=Some(ValWord(n2w n))).
{ unfold Yi3;cbn[eval];rewrite(Ybj entry _ _(n2w 16)Arg).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
pose proof(evaluate_code_invariant _ _ _ _ Hash)as Cz.
destruct(YbJY entry z child hp st pad n v Map Hp Fit St Pad As Ap Rs Rp Arg Len Size Hash)as(h& -> &Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(out:=st)in Write end.
assert(D:Ya out(strlit "dst")dst)by(unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dst).
destruct(YbJa out fin dst(Var Local(strlit "h"))ret(eq_trans Cz(proj1 Map))D Room Write)as(-> &Area).
split;[reflexivity|];intros frame Perm Sep Apart Own;exact(YbIs out fin _ _ Area frame Apart(Keep frame Perm Sep Own)).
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qdd.
Import Parameters SourceSemantics.
Import QjB Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QaA QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qfe QgF QaQ Qpy Qrp Qa8X Qa8Y QZH.
Definition YUy(child tag len:word 64):=child<>n2w 0/\tag<>n2w 0/\(len<+n2w 32)%w=false.
Definition YbJf {F} (s:state 64 F) (child len:word 64)frame:=exists hp st pad,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ memaddrs s(child+n2w 16)%w/\w2n len+136<dimword 64/\(w2n hp+32<=w2n Yy ->YzR frame st pad hp) /\~cells frame(child+n2w 24)%w.
Theorem YbJg {F} (s t:state 64 F)child tag len dst ret:mapped s ->Ya s(strlit "child")child ->Ya s(strlit "dst")dst ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->w2n dst+33<=dimword 64 ->evaluate(Yh guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(Y0F child tag len) /\forall frame,YiR(cells frame)(Yok(w2n dst)(w2n(Y0F child tag len))) -> (YUy child tag len ->YbJf s child len frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Child Dst Tag Len Room Run;pose proof(proj1 Map)as C.
split;[exact(YbJ2 s t child tag len ret C Child Tag Len Run)|].
intros frame Apart Writable Own;destruct(classical_dec(child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true))as[Simple|Hard].
{ apply(YbIs s t _ _(proj2(YbJc s t child tag len dst ret C Child Dst Tag Len Simple Room Run))frame Apart Own). }
assert(Z:bool_decide(child=n2w 0)=false)by(destruct(bool_decide(child=n2w 0))eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(T:bool_decide(tag=n2w 0)=false)by(destruct(bool_decide(tag=n2w 0))eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(Long:(len<+n2w 32)%w=false)by(destruct((len<+n2w 32)%w)eqn:B;[tauto|reflexivity]).
destruct(Writable ltac:(unfold YUy;tauto))as(hp&st&pad&Hp&Fit&St&Pad&As&Ap&Rs&Rp&Dom&Size&Perm&Sep).
unfold Y0F,YbIy in Apart;rewrite Z,T,Long in Apart.
cbv[Yh guestFn_node_write_ref body]in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y95 s t g p q _ eq_refl Run)as(w1&G1&R1)end.
rewrite(YbIz _ _ _ _ Child G1),Z in R1;cbn[negb]in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(Y95 s t g p q _ eq_refl R1)as(w2&G2&R2)end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag)by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(YbJ0 s _ child 0 tag w2 Child Tag0 G2),T in R2;cbn[negb]in R2.
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(YdO p q _ _ _(fun a b v R=>Ys8 p eq_refl a b(Some(panSem.Return v))R)R2)as(mid&Guard&Rest)end.
apply YIy in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rp&u&_&Next& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&last&Read&Choice& ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st)in*end.
assert(Ch:Ya saved(strlit "child")child)by(unfold saved,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(YgT _ _ _ Read)as(got& ->);pose proof(YbFd saved _ child 16 len got Ch Len Read)as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st)in*;destruct(Y95 entry _ g p q _ eq_refl Choice)as(w&G&Out)end.
assert(Keys:Ya entry(strlit "rl")len/\Ya entry(strlit "dst")dst/\Ya entry(strlit "child")child).
{ unfold entry,saved,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(W&DstE&ChildE).
cbn[eval]in G;rewrite W in G;cbn[ValWord asm.word_cmp]in G;rewrite Long in G;injection G as<-.
change(evaluate(YbJd,entry)=(Some(panSem.Return ret),last))in Out.
assert(Cell:memory entry(child+n2w 16)%w=panSem.Word(n2w(w2n len)))by(rewrite n2w_w2n;exact Len).
exact(proj2(YbJe entry last child dst hp st pad(w2n len)ret Map Hp Fit St Pad As Ap Rs Rp ChildE DstE Room Cell Dom Size Out)frame Perm Sep Apart Own).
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qa88 Qp0 Qar.
Definition YbJh {F} (s:state 64 F)child:=theWord(memory s child).
Definition child_length {F} (s:state 64 F)child:=theWord(memory s(child+n2w 16)%w).
Definition Y2a {F} (s:state 64 F)child:=Y0F child(YbJh s child)(child_length s child).
Lemma YbJi(v:word_lab 64):v=panSem.Word(theWord v).
Proof. destruct v;reflexivity. Qed.
Theorem YbJj {F} (s t:state 64 F)key child_expr dst_expr tail child dst:mapped s ->eval s child_expr=Some(ValWord child) ->eval s dst_expr=Some(ValWord dst) ->w2n dst+33<=dimword 64 ->evaluate(DecCall key One(strlit "node_write_ref")[child_expr;dst_expr]tail,s)=(None,t) ->exists mid last,evaluate(tail,mid)=(None,last) /\t=YcX s last key/\ locals mid=locals s|+ (key,ValWord(Y2a s child)) /\mapped mid/\ (YZ s ->YZ mid) /\ forall frame,YiR(cells frame)(Yok(w2n dst)(w2n(Y2a s child))) -> (YUy child(YbJh s child)(child_length s child) ->YbJf s child(child_length s child)frame) ->holds frame(memory s) ->holds frame(memory mid).
Proof.
intros M Ch Out Room E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite Ch,Out in A;injection A as<-;rewrite(proj1 M)in L.
assert(Fn:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)))by(vm_compute;reflexivity).
assert(Safe:YZ s ->YZ z).
{ intro H;exact(YbHJ(strlit "node_write_ref")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z v M H Call). }
destruct(YbIA _ _ _ _ _ _ _ _ _ _ Fn L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "child")child/\Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct(YbJg entry z child(YbJh s child)(child_length s child)dst v M(proj1 Keys)(proj2 Keys) (YbJi _) (YbJi _)Room Call)as(-> &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,fin end.
split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(YI _ entry z _ Call M)|split;[exact Safe|exact Keep]]]]].
Qed.
End Qa8a.
Module Qa8b.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import Q6H Q7u.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Q6H QU.
Definition YbJk:=match YbHt with DecCall _ _ _(child::_)_=>child|_=>panLang.Const(n2w 0)end.
Definition YbJl:=match YbHt with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Theorem YbJm {F} (s t:state 64 F)child buf off i:mapped s ->Ya s(strlit "buf")buf ->Ya s YMo(n2w off) ->Ya s(strlit "j")(n2w i) ->eval s YbJk=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->evaluate(YbHt,s)=(None,t) ->let width:=w2n(Y2a s child)in Ya t YMo(n2w(off+width)) /\Ya t(strlit "j")(n2w(i+1)) /\(YZ s ->YZ t) /\ forall frame,YiR(cells frame)(Yok(w2n buf+off)width) -> (YUy child(YbJh s child)(child_length s child) ->YbJf s child(child_length s child)frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O J Ch Room E width.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(YbJj s t(strlit "w4")YbJk YbHv YbJl child(buf+n2w off)%w M Ch(YbHy s buf off B O)ltac:(rewrite Pos;lia)E)as(mid&last&Body& -> &L&_&Safe&Keep).
destruct(Ya5 _ _ _ _ Body)as(adv&Update&Inc).
assert(Keys:Ya mid YMo(n2w off) /\Ya mid(strlit "w4")(n2w width) /\Ya mid(strlit "j")(n2w i)).
{ unfold Ya,width,YMo;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
destruct Keys as(Om&W&Jm);pose proof(offset_add mid adv _ off width Om W Update)as New.
destruct(Yc5 _ _ _ _ Update)as(v&_& ->).
lazymatch type of Inc with evaluate(?p,?st)=_=>set(cur:=st)in*;assert(Ju:Ya cur(strlit "j")(n2w i))by(unfold cur,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Jm);pose proof(YqD(strlit "j")p 1 eq_refl cur _ Ju)as Adv;rewrite Inc in Adv;cbn[Ywl]in Adv;rewrite word_add_n2w in Adv end.
destruct(Yc5 _ _ _ _ Inc)as(v2&_& ->).
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact New]|].
split;[apply YcJ;[discriminate|exact Adv]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qa8b.
Module QaS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Import panLang.
Import Qbt Qc6 Qbq QQ QT Qfs QJ.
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
Import ProtectedGlobal Qa4.
Import Q6H.
Definition YaJ(low:N)(gs:fmap varname(v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\low<=w2n hp<=w2n Yy.
Lemma Yts low gs k v:YaD1 Global k=true ->YaJ low gs ->YaJ low(gs|+ (k,v)).
Proof.
intros Safe(hp&H&B);exists hp;split;[|exact B];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma YbJn {F} low:@YtF(YaJ low)F YPq.
Proof.
intros f OK vs pc ls sh L s t value M(hp&Hp&Below&Upper)E;apply bool_decide_spec in OK;subst f.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(n&_&Arg& ->).
destruct(Yd8(set_locals ls s)t n value(proj1 M)Arg E)as(p&G&Room&Fit&_&_&Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in G;rewrite Hp in G;injection G as<-.
exists(Yac hp n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
Qed.
Lemma YbJo {F} low:@YtF(YaJ low)F Yb76.
Proof. exact(Yp4 YrI(@YtF(YaJ low)F) (@YE3(YaJ low)(Yts low)F)Yb75 YPq(YbJn low)). Qed.
Definition YbJp {F} (s:state 64 F)floor st pad:=YaJ floor(globals s) /\ FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad).
Example reference_preserves_workspaces key:In key[strlit "keccak_st";strlit "keccak_pad"] ->call_global_check key(preserves_key key 16)YbHt=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Example reference_step_checked:arena_check Yb76 YbHt=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbJq {F} (s t:state 64 F)floor st pad:mapped s ->YbJp s floor st pad ->evaluate(YbHt,s)=(None,t) ->YbJp t floor st pad.
Proof.
intros M(H&S&P)E;split.
- exact(Yqo _(Yts floor)_(YbJo floor)YbHt reference_step_checked s t None M H E Logic.I).
- assert(G:forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros key InK;exact(YbU _ _(YbM _ 16)_(reference_preserves_workspaces key InK)s t None(proj1 M)E)).
split;rewrite G by(cbn;auto);assumption.
Qed.
End QaS.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import QjB ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Q8l.
Local Opaque YkZ.
Import Q6H.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q6H QU Qa8b QmU QaS.
Definition YbJr {F} frame floor st pad node buf(offset:N->N) :=forall(s:state 64 F)i,i<16 ->mapped s ->YZ s ->YbJp s floor st pad ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->exists child,eval s YbJk=Some(ValWord child) /\ offset(i+1)=offset i+w2n(Y2a s child) /\w2n buf+offset i+33<=dimword 64/\ YiR(cells frame)(Yok(w2n buf+offset i)(w2n(Y2a s child))) /\ (YUy child(YbJh s child)(child_length s child) ->YbJf s child(child_length s child)frame).
Theorem YbJs {F} (s t:state 64 F)frame floor st pad node buf offset i: @YbJr F frame floor st pad node buf offset ->mapped s ->YZ s ->YbJp s floor st pad ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->Ya s YMo(n2w(offset i)) ->evaluate(YbHs,s)=(None,t) ->Ya t YMo(n2w(offset 16)) /\YZ t/\YbJp t floor st pad/\holds frame(memory t).
Proof.
remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Layout M Arena Work Own Bound N B J O Run;change(evaluate(While write_guard YbHt,s)=(None,t))in Run.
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
destruct(clock s=?0);[discriminate|];destruct(evaluate(YbHt,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Ys8 YbHt eq_refl _ _ _ Step)as Exit;destruct r;contradiction||discriminate Run. }
destruct(Layout(dec_clock s)i Small M Arena Work Own N B J)as(child&Ch&Eq&Room&Apart&Perm).
destruct(YbJm(dec_clock s)u child buf(offset i)i M B O J Ch Room Step)as(Ou&Ju&Au&Keep).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")YbHt eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybg(strlit "buf")YbHt eq_refl _ _ _ Step Logic.I);exact B).
rewrite<-Eq in Ou;exact(IH(16-(i+1))ltac:(lia)u t(i+1)eq_refl Layout(YI _ _ _ _ Step M) (Au Arena) (YbJq(dec_clock s)u floor st pad M Work Step) (Keep frame Apart Perm Own)ltac:(lia)Nu Bu Ju Ou Run).
- apply N.ltb_ge in Active;assert(i=16)by lia;subst i;injection Run as<-;auto 5.
Qed.
End Qa8c.
Module QyY.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import QaQ Qpy QZH Qa8a QU Qa8b.
Import SourceSemantics.
Definition slot_address(node:word 64)i:=(node+n2w(32+i*8))%w.
Lemma YbJt {F} (s:state 64 F)node i child:Ya s(strlit "node")node ->Ya s(strlit "j")(n2w i) ->memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->eval s YbJk=Some(ValWord child).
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
Definition YbJu(child tag len:N->word 64)i:=w2n(Y0F(child i)(tag i)(len i)).
Fixpoint YbJv(width:N->N)(base:N)(k:nat):N:=match k with|O=>base|S j=>YbJv width base j+width(N.of_nat j)end.
Definition YbJw width base i:=YbJv width base(N.to_nat i).
Lemma YbJx width base i:YbJw width base(i+1)=YbJw width base i+width i.
Proof. unfold YbJw;rewrite N.add_1_r,N2Nat.inj_succ;cbn[YbJv];rewrite N2Nat.id;reflexivity. Qed.
Definition YbJy frame node(child tag len:N->word 64):=forall m,holds frame m ->forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\ (child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i))).
Lemma YbJz {F} (s:state 64 F)frame node child tag len i:YbJy frame node child tag len ->holds frame(memory s) ->i<16 ->Y2a s(child i)=Y0F(child i)(tag i)(len i).
Proof.
intros R Own Small;destruct(R _ Own i Small)as(_&Read).
unfold Y2a,Y0F;destruct(bool_decide(child i=n2w 0))eqn:Empty;[reflexivity|].
assert(NZ:child i<>n2w 0)by(intro E;rewrite E in Empty;discriminate).
destruct(Read NZ)as(Tag&Len);unfold YbJh;rewrite Tag;cbn[theWord].
unfold YbIy;destruct(bool_decide(tag i=n2w 0))eqn:Hash;[reflexivity|].
assert(T:tag i<>n2w 0)by(intro E;rewrite E in Hash;discriminate).
unfold child_length;rewrite(Len T);reflexivity.
Qed.
End QyY.
