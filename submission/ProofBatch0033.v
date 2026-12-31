From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0029 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0031 ProofBatch0032 ProofBatch0023 ProofBatch0030 ProofBatch0020 ProofBatch0026.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl QaO Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qbw Qoa Q1e Qa8Z QU.
Import SourceSemantics.
Import Qxs QgB QpF.
Definition YbJv:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma YbJw {F} (s:state 64 F)node i child:Ya s(strlit "node")node ->Ya s(strlit "i")(n2w i) ->memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->eval s YbJv=Some(ValWord child).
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
Lemma YbJx {F} (s t:state 64 F)i n child:code s=Yi ->Ya s(strlit "i")(n2w i) ->Ya s YvS(n2w n) ->eval s YbJv=Some(ValWord child) ->evaluate(YbFI,s)=(None,t) ->Ya t(strlit "i")(n2w(i+1)) /\Ya t YvS(n2w(n+w2n(Y0q s child))).
Proof.
intros C Id Len Child E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&A&L&Call&Run& ->).
change(extra.OPT_MMAP(eval s)[YbJv]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite Child in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_ref_len")=Some([(strlit "child",One)],(Yh guestFn_node_ref_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Yeb _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Key& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st)in Call end.
pose proof(YbIw start z child(YbJc s child)(child_length s child)val C Key(YbJd _)(YbJd _)Call)as Ret.
change(val=ValWord(Y0q s child))in Ret;rewrite Ret in Run.
set(k:=w2n(Y0q s child));assert(W:n2w k=Y0q s child)by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqq _ _ _ _ Run)as(mid&Update&Inc).
assert(P:Ya entry YvS(n2w n) /\Ya entry(strlit "rl2")(n2w k) /\Ya entry(strlit "i")(n2w i)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite W;auto. }
destruct P as(Nn&Mm&Ii);pose proof(YbFJ entry mid _ n k Nn Mm Update)as Sum.
assert(Im:Ya mid(strlit "i")(n2w i)).
{ unfold Ya;lazymatch type of Update with evaluate(?p,_)=_=>rewrite(Ybf(strlit "i")p eq_refl _ _ _ Update I)end;exact Ii. }
split.
- apply Ycy;[discriminate|].
lazymatch type of Inc with evaluate(?p,_)=_=>pose proof(Yp0(strlit "i")p 1 eq_refl mid _ Im)as Adv end;rewrite Inc in Adv;cbn[Yvx]in Adv;rewrite word_add_n2w in Adv;exact Adv.
- apply Ycy;[discriminate|].
unfold Ya;lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(Ybf YvS p eq_refl _ _ _ Inc I)end;exact Sum.
Qed.
End Qa8d.
Module Qa8e.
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
Import Qi6 ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qnn Qrl QaO Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qoa Q1e QU Qmc.
Import SourceSemantics.
Import Qxs Qmc Qpw Qa8d QpF Qs3.
Theorem YbJy {F} (s t:state 64 F)frame node child tag len base i:let width:=YbJp child tag len in let offset:=Y9A width base in YbJs frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->Ya s(strlit "i")(n2w i) ->Ya s YvS(n2w(offset i)) ->evaluate(YbFH,s)=(None,t) ->Ya t YvS(n2w(offset 16)).
Proof.
intros width offset Reads Domain;remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel M Own Bound Node Id P Run;change(evaluate(While scan_guard YbFI,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s scan_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold scan_guard,named;cbn[eval];rewrite Id;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false/\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(YbFI,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Ytm YbFI eq_refl _ _ _ Step)as Exit;destruct r;contradiction||discriminate Run. }
pose proof(YbJt(dec_clock s)frame node child tag len i Reads Own Small)as Eq.
destruct(Reads _ Own i Small)as(Ptr&_).
assert(Ch:eval(dec_clock s)YbJv=Some(ValWord(child i))).
{ apply(YbJw(dec_clock s)node i _ Node Id);[change(memaddrs s(slot_address node i));rewrite(proj2 M);apply Domain;exact Small|exact Ptr]. }
destruct(YbJx(dec_clock s)u i(offset i) (child i)(proj1 M)Id P Ch Step)as[Iu Pu].
rewrite Eq in Pu;change(Ya u YvS(n2w(offset i+width i)))in Pu.
assert(O:offset(i+1)=offset i+width i)by apply YbJr;rewrite<-O in Pu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbFI eq_refl _ _ _ Step Logic.I);exact Node).
assert(Read:@Y4k F YbFI).
{ apply(YbEP(reader_env scan_readers)(YbEQ scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. }
pose proof(f_equal fst(Read(dec_clock s)u None(proj1 M)Step))as Mem.
change(memory u=memory s)in Mem.
exact(IH(16-(i+1))ltac:(lia)u t(i+1)eq_refl(YI _ _ _ _ Step M)ltac:(rewrite Mem;exact Own)ltac:(lia)Nu Iu Pu Run).
- apply N.ltb_ge in Active;assert(i=16)by lia;subst i;injection Run as<-;exact P.
Qed.
End Qa8e.
Module Q8Y.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbZ QT QN.
Open Scope N_scope.
Import Qar.
Import Ast.
Import Qva.
Local Opaque Yi.
Lemma YbJz {F} (a b:state 64 F):globals a=globals b ->YZ a ->YZ b.
Proof.
intros G(hp&fp&sp&P&O);exists hp,fp,sp;split;[unfold YaI in*;rewrite<-G;exact P|exact O].
Qed.
End Q8Y.
Module Qa8f.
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
Import QaB QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T.
Local Opaque YkC.
Import Q6K Qa81 Q7D.
Import alignment.
Import QaP Qoa Q1e Qar Q7D Qa82 Q6K QU QaS Qa8b.
Import SourceSemantics.
Import Qa8c QgB Q8Y.
Definition YbK0:=Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq YbHn(YbHs(strlit "w5")(YiO 160)(YiO 168))).
Definition YbK1(node value vlen a:word64):=In a[(node+n2w 160)%w;(node+n2w 168)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value).
Theorem YbK2 {F} (s t:state 64 F)frame floor st pad node buf offset value vlen vf: @YbJm F frame floor st pad node buf offset ->mapped s ->YZ s ->YbJk s floor st pad ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s YK5(n2w(offset 0)) ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2a frame buf ->w2n buf+offset 16+Ym1 vlen vf<=w2n Yy ->w2n vlen+9<dimword 64 ->evaluate(YbK0,s)=(None,t) ->Ya t YK5(n2w(offset 16+Ym1 vlen vf)) /\YZ t/\YbJk t floor st pad/\holds frame(memory t).
Proof.
intros Layout M A W Own Node B O V L First Sources Outside Room Size Run.
destruct(YdW _ _ _ _ _ _ Run)as(x&fin& [= <-] &Body& ->).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s)in*.
destruct(Yqq _ _ _ _ Body)as(u&Loop&Last).
assert(K:Ya start(strlit "node")node/\Ya start(strlit "buf")buf/\Ya start(strlit "j")(n2w 0) /\Ya start YK5(n2w(offset 0))).
{ unfold start,Ya,YK5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Bu&J&Off).
destruct(YbJn start u frame floor st pad node buf offset 0 Layout M A W Own ltac:(lia)Nd Bu J Off Loop)as(End&Au&Wu&Ou).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHn eq_refl start u None Loop Logic.I);exact Nd).
assert(Bu':Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHn eq_refl start u None Loop Logic.I);exact Bu).
pose proof(evaluate_invariants _ _ _ _ Loop)as(D&_&Endian&_).
assert(Fld:forall i,In i[160;168] ->eval u(YiO i)=eval s(YiO i)).
{ intros i Inp;apply(YOy s u node _ Node Nu D);apply(Sources _ Ou);left;destruct Inp as[<-|[<-|[]]];cbn;auto. }
assert(Fir:YoF u value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold YoF in*;rewrite Pos in*;exact First].
apply(Y1x s u _ _ _ D Endian);[apply(Sources _ Ou);right;auto|exact First]. }
assert(R:w2n buf+offset 16+128<dimword 64)by(change(w2n Yy)with 2952790016 in Room;change(dimword 64)with 18446744073709551616;lia).
destruct(YbHu u fin(strlit "w5")(YiO 160)(YiO 168)buf _ _ _ _ ltac:(discriminate) (YI _ _ _ _ Loop M)Bu' End(eq_trans(Fld 160 ltac:(cbn;auto))V) (eq_trans(Fld 168 ltac:(cbn;auto))L)Fir R Size Last)as(Final&G&Range).
split;[apply Ycy;[discriminate|exact Final]|].
split;[apply(YbJz u fin(eq_sym G)Au)|split].
- change(YbJk fin floor st pad);unfold YbJk;rewrite G;exact Wu.
- apply(holds_local frame(memory u) (memory fin));[intros a Live;apply Range;specialize(Outside a Live);lia|exact Ou].
Qed.
End Qa8f.
Module Qa8g.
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
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qoa Q1e.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
Definition YbK3(node:word64) (child tag:N->word64)a:=exists i,i<16/\ (a=slot_address node i \/ (child i<>n2w 0/\ (a=child i \/(tag i<>n2w 0/\a=(child i+n2w 16)%w)))).
Definition YbK4 node child tag value vlen a:=YbK3 node child tag a \/YbK1 node value vlen a \/w2n Yy<=w2n a.
Definition YbK5(m:Yxn) (node:word64)(child tag:N->word64)(value vlen:word64):heap_assertion.
Proof.
refine {|cells:=YbK4 node child tag value vlen;holds:=fun other=>forall a,YbK4 node child tag value vlen a ->other a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Lemma YbK6 m node child tag len value vlen: (forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\ (child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i)))) ->YbJs(YbK5 m node child tag value vlen)node child tag len.
Proof.
intros Table other Holds i Small;destruct(Table i Small)as(Slot&Child).
assert(Keep:forall a,(a=slot_address node i \/child i<>n2w 0/\(a=child i \/tag i<>n2w 0/\a=(child i+n2w 16)%w)) ->other a=m a).
{ intros a Here;apply Holds;left;exists i;auto. }
split;[rewrite Keep by auto;exact Slot|intros Present;destruct(Child Present)as(T&L);split].
- rewrite Keep by auto;exact T.
- intros Tagged;rewrite Keep by auto 6;apply L;exact Tagged.
Qed.
Lemma YbK7 m node child tag value vlen hp: (forall a,YbK3 node child tag a \/YbK1 node value vlen a ->w2n a+8<=w2n hp) ->Y2a(YbK5 m node child tag value vlen)hp.
Proof. intros Before a[Meta|[Source|High]];[left;apply Before;auto|left;apply Before;auto|right;exact High]. Qed.
End Qa8g.
Module Qa8h.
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
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi6 Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T.
Local Opaque YkC.
Import Q6K Qa81 Q6r.
Import alignment.
Import Qa85 Qa84 QaP Qoa Q1e Qar Qa82 Q6K QU QaZ QaS Qa8b.
Import SourceSemantics.
Import Qa8c Q8Y Qa8f.
Theorem YbK8 {F} (s t:state 64 F)frame floor st pad node buf payload offset value vlen vf ret: @YbJm F frame floor st pad node buf offset ->offset 0=YkC payload ->mapped s ->YZ s ->YbJk s floor st pad ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(YkC payload)) ->Ya s(strlit "payload")payload ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2a frame buf ->w2n buf+YkC payload<=w2n Yy ->w2n buf+offset 16+Ym1 vlen vf<=w2n Yy ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf/\ memory t(node+n2w 16)%w=panSem.Word(n2w(offset 16+Ym1 vlen vf)) /\holds frame(memory t).
Proof.
intros Layout Zero Map Arena Work Own Node Kind Buf Hl Pay Ptr Len First Sources Outside HeaderRoom Room Size C8 C16 E.
assert(R:w2n buf+128<dimword 64)by(change(w2n Yy)with 2952790016 in HeaderRoom;change(dimword 64)with 18446744073709551616;lia).
destruct(YdA YbI1 _ s t ret(fun a b v R=>Ytm YbI1 eq_refl a b(Some(panSem.Return v))R)E)as(u&Header&Rest).
destruct(YbI2 s u buf payload(proj1 Map)Buf Pay ltac:(lia)Header)as(L&G&HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off&fin&Read&Body& ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as<-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;destruct(YdA p _ entry fin ret(fun a b v R=>Ytm p eq_refl a b(Some(panSem.Return v))R)Body)as(mid&Choose&Publish)end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "buf")buf/\Ya entry YK5(n2w(offset 0))).
{ unfold entry,Ya,YK5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Zero;auto. }
destruct Keys as(N&K&B&Off).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame(memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header)as(D&_&Byte&_).
assert(Same:forall a,YbK1 node value vlen a ->memory entry a=memory s a)by(exact(Sources _ Owned)).
assert(Fld:forall i,In i[160;168] ->eval entry(YiO i)=eval s(YiO i)).
{ intros i I;apply(YOy s entry node i Node N D);apply Same;left;destruct I as[<-|[<-|[]]];cbn;auto. }
assert(Fir:YoF entry value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold YoF in*;rewrite Pos in*;exact First].
apply(Y1x s entry _ _ _ D Byte);[apply Same;right;auto|exact First]. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(YbK0,entry)=(None,mid))in Choose.
assert(WorkE:YbJk entry floor st pad)by(unfold YbJk;change(globals entry)with(globals u);rewrite G;exact Work).
destruct(YbK2 entry mid frame floor st pad node buf offset value vlen vf Layout(YI _ _ _ _ Header Map)(YbJz s entry(eq_sym G)Arena)WorkE Owned N B Off(eq_trans(Fld 160 ltac:(cbn;auto))Ptr)(eq_trans(Fld 168 ltac:(cbn;auto))Len)Fir ltac:(intros m OK a Src;rewrite(Same a Src);apply(Sources _ OK _ Src))Outside Room Size Choose)as(Written&_&_&Kept).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbK0 eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbK0 eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YbI0 mid fin node buf _ ret NM BM Written Publish)as(-> &Buffer&Count&Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame(memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qa8h.
Module Qa8i.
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
Import Q75 QWJ Qa6 Qgn QhT QfR Qar QtJ QbL QbY Qbb Qrl Q7T Qa7w.
Local Opaque YkC.
Import Q6r.
Import alignment.
Import QaP Qbw Qoa Q1e Qar QU QaS.
Import SourceSemantics.
Theorem YbK9 {F} (s t:state 64 F)hp fp sp payload st pad ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "hl")(n2w(YkC payload)) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->evaluate(YbFU,s)=(Some(panSem.Return ret),t) ->let bytes:=YkC payload+w2n payload in let floor:=w2n hp+bytes in exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\ memory t=memory fin/\locals entry=locals s|+ (strlit "buf",ValWord hp) /\ mapped entry/\YZ entry/\YbJk entry floor st pad/\floor<=w2n Yy/\ memory entry=memory s/\be entry=be s.
Proof.
intros Map P Ord St Pad Hl Pay PS E bytes floor.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Alloc&Run& ->).
assert(Add:eval s YbFT=Some(ValWord(n2w bytes))).
{ unfold YbFT;cbn[eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(YkC payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Map)in L.
destruct(YAC _ _ _ _(dec_clock s)z hp fp sp _(proj1 Map)P Ord L Alloc)as(-> &Space&Pz&Oz&Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YI _ _ _ _ Alloc Map)as Mz.
destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(m& [= <-] &Key& ->).
destruct(YdX(set_locals ls(dec_clock s))z(n2w bytes)_(proj1 Map)Key Alloc)as(p&Gp&_&Limit&V&_&G).
injection V as<-.
assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbHa payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|split]]]].
- exists(Qad.Yab hp(n2w bytes)),fp,sp;split;assumption.
- assert(W:YbJk entry floor st pad).
{ unfold YbJk;change(globals entry)with(globals z);rewrite G;cbn[set_locals dec_clock globals].
split;[exists(Qad.Yab hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|unfold floor;lia]|rewrite !FLOOKUP_UPDATE;auto]. }
split;[exact W|split;[unfold floor;lia|split;assumption]].
Qed.
End Qa8i.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qoa Q1e.
Import SourceSemantics.
Import Qxs.
Lemma YbKA width base k:YbJq width base k=base+YbJq width 0 k.
Proof. induction k;cbn[YbJq];lia. Qed.
Lemma YbKB width base j k:(j<=k)%nat ->YbJq width base j<=YbJq width base k.
Proof. intros H;induction H;[lia|cbn[YbJq];lia]. Qed.
Theorem YbKC width base buf floor:w2n(buf:word64)+base+Y9A width 0 16<=floor ->forall i,i<16 ->w2n buf+Y9A width base i+width i<=floor.
Proof.
intros Room i Small;replace(w2n buf+Y9A width base i+width i)with(w2n buf+Y9A width base(i+1))by(rewrite YbJr;lia).
unfold Y9A in*;rewrite YbKA.
assert(N.to_nat(i+1)<=N.to_nat 16)%nat by lia.
pose proof(YbKB width 0 _ _ H);lia.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import Q6r.
Import alignment.
Import Qa7r Qbw Q7T QfI.
Theorem YbKD {F} (s t:state 64 F)payload ret:mapped s ->Ya s(strlit "payload")payload ->evaluate(Y6m,s)=(Some(panSem.Return ret),t) ->exists entry fin:state 64 F,evaluate(YbFU,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ locals entry=locals s|+ (strlit "hl",ValWord(n2w(YkC payload))) /\mapped entry/\ globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y4k F(Yh guestFn_rlp_list_header_len)).
{ apply(YTH(arithmetic_function 4) (YtZ 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbHU(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]];auto.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkC.
Import Qa81 Q6r.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 QU Qa8b.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
Import Qa8h Qa8i Qa8j.
Theorem YbKE {F} (s t:state 64 F)frame node hp fp sp payload st pad child tag len value vlen vf ret:let width:=YbJp child tag len in let sz:=Y9A width 0 16 in mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "hl")(n2w(YkC payload)) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->w2n payload=sz+Ym1 vlen vf ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2a frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJs frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (forall i,i<16 ->YS4(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(YbFU,s)=(Some(panSem.Return ret),t) ->let bytes:=YkC payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Hl Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(YbK9 s t hp fp sp payload st pad ret M P Ord StG Pg Hl Pay Size Run)as(entry&fin&Body&Out&Loc&Me&Ae&Work&Limit&Mem&Byte).
set(hw:=YkC payload);set(offset:=Y9A width hw).
assert(E0:offset 0=hw)by reflexivity.
assert(E16:offset 16=hw+sz)by(unfold offset,sz,Y9A;apply YbKA).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "buf")hp/\Ya entry(strlit "hl")(n2w hw) /\Ya entry(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 6. }
destruct K as(N&K&B&H&PayE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(YiO i)=eval s(YiO i)).
{ intro;apply(YOy s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:YoF entry value vlen vf)by(apply(Y1x s entry _ _ _ D Byte);[rewrite Mem;reflexivity|exact First]).
set(floor:=w2n hp+bytes).
assert(Layout:@YbJm F frame floor st pad node hp offset).
{ apply(YbJu frame floor st pad node hp hw child tag len);try assumption.
- unfold floor;lia.
- apply YbKC;change(w2n hp+hw+sz<=floor);unfold floor,bytes,hw;lia. }
assert(OutSize:offset 16+Ym1 vlen vf=bytes)by(unfold bytes;rewrite E16;unfold hw;lia).
destruct(YbK8 entry fin frame floor st pad node hp payload offset value vlen vf ret Layout E0 Me Ae Work ltac:(rewrite Mem;exact Own)N K B H PayE(eq_trans(Field 160)V)(eq_trans(Field 168)L)Fir ltac:(rewrite Mem;exact Sources)Outside ltac:(unfold bytes in*;lia)ltac:(rewrite<-N.add_assoc,OutSize;exact Limit)Len C8 C16 Body)as(-> &C&Sz&Fr).
rewrite OutSize in Sz;rewrite Out;auto 7.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 QU.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
Import Qa8k Qa8l Qa7r.
Theorem YbKF {F} (s t:state 64 F)frame node hp fp sp payload st pad child tag len value vlen vf ret:let width:=YbJp child tag len in let sz:=Y9A width 0 16 in mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->w2n payload=sz+Ym1 vlen vf ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2a frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJs frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (forall i,i<16 ->YS4(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Y6m,s)=(Some(panSem.Return ret),t) ->let bytes:=YkC payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(YbKD s t payload ret M Pay Run)as(entry&fin&Body&Out&Loc&Me&G&Mem&BE).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "hl")(n2w(YkC payload)) /\Ya entry(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct K as(N&KindE&H&PayE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(YiO i)=eval s(YiO i)).
{ intro;apply(YOy s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:YoF entry value vlen vf)by(apply(Y1x s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
rewrite Out;apply(YbKE entry fin frame node hp fp sp payload st pad child tag len value vlen vf ret);try assumption;try solve[unfold YaI;rewrite G;exact P|rewrite G;assumption|rewrite Mem;assumption].
- exact(eq_trans(Field 160)V).
- exact(eq_trans(Field 168)L).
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl QaO Qa7y Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QaP Qoa Q1e Qa87 Qa82 QU.
Import SourceSemantics.
Import Qxs QgB Qa8e Qa87 Qs3 QpF.
Theorem YbKG {F} (s t:state 64 F)n value len first:code s=Yi ->Ya s YvS(n2w n) ->eval s YbFQ=Some(ValWord value) ->eval s YbFP=Some(ValWord len) ->YoF s value len first ->evaluate(YbFR,s)=(None,t) ->Ya t YvS(n2w(n+Ym1 len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&A&L&Call&Update& ->).
cbn[extra.OPT_MMAP]in A;rewrite Ptr,Len in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_value_encoded_len,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt)))in L.
rewrite Code in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ D L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "p")value/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:YbHd entry(strlit "p")len first).
{ unfold YbHd,YoF in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(YbHf entry z len first val Code(proj2 Keys)First Call)as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st)in Update end.
assert(K:Ya resumed YvS(n2w n) /\Ya resumed(strlit "vl2")(n2w(Ym1 len first))).
{ unfold resumed,Ya,YvS;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply Ycy;[discriminate|exact(YbFJ _ _ _ _ _(proj1 K)(proj2 K)Update)].
Qed.
Theorem YbKH {F} (s t:state 64 F)frame node child tag len value vlen vf base:let width:=YbJp child tag len in YbJs frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s YvS(n2w base) ->eval s YbFQ=Some(ValWord value) ->eval s YbFP=Some(ValWord vlen) ->YoF s value vlen vf ->evaluate(YIo,s)=(None,t) ->Ya t YvS(n2w(Y9A width base 16+Ym1 vlen vf)).
Proof.
intros width Reads Dom M Own Node P Ptr Len First E;destruct(YdW _ _ _ _ _ _ E)as(x&z& [= <-] &Body& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(Yqq _ _ _ _ Body)as(u&Loop&Last).
assert(K:Ya start(strlit "node")node/\Ya start(strlit "i")(n2w 0) /\Ya start YvS(n2w base)).
{ unfold start,Ya,YvS;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Id&Pay).
pose proof(YbJy start u frame node child tag len base 0 Reads Dom M Own ltac:(lia)Nd Id Pay Loop)as Sum.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbFH eq_refl start u None Loop Logic.I);exact Nd).
pose proof(f_equal fst(YbFS start u None(proj1 M)Loop))as Mem;change(memory u=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Loop)as(D&_&Endian&_).
assert(Fld:forall i,eval u(YiO i)=eval s(YiO i)).
{ intro;apply(YOy s u node _ Node Nu D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:YoF u value vlen vf)by(apply(Y1x s u _ _ _ D Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact First]).
apply Ycy;[discriminate|exact(YbKG u z _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))Sum(eq_trans(Fld 160)Ptr)(eq_trans(Fld 168)Len)Fir Last)].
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qi6 Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 QU QaZ.
Import SourceSemantics.
Import Qxs Qa8c Qa8f.
Import Qa7r Qa8m Qa8K Qa8n Qqg Qs3 QfI QpF.
Lemma YbKI {F} (s t:state 64 F):code s=Yi ->evaluate(YIo,s)=(None,t) ->Yx t=Yx s.
Proof.
intros C Run;destruct(YdW _ _ _ _ _ _ Run)as(x&z& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(Ya2 _ _ _ _ Body)as(u&Loop&V).
assert(Read:@Y4k F YbFR)by(apply(YTH(arithmetic_function 6)(YtZ 6));vm_compute;reflexivity).
exact(eq_trans(Read u z None(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)V)(YbFS entry u None C Loop)).
Qed.
Theorem YbKJ {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJp child tag len in let sz:=Y9A width 0 16 in mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Ym1 vlen vf+9<dimword 64 ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2a frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJs frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (forall i,i<16 ->YS4(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->let count:=sz+Ym1 vlen vf in let bytes:=YkC(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run count bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YvL s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YvL st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu4 2 YHU)(Seq(Yu4 3 YIo)Y6m),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytm(Yu4 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YvS(n2w 0)).
{ unfold entry,Ya,YvS;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[Yu4 evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytm(Yu4 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[Yu4 evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YIo,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(YiO i)=eval s(YiO i))by(intro;apply(YOy s entry node i Node Ne);reflexivity).
pose proof(YbKH entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKI entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YIo eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YIo eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(YiO i)=eval s(YiO i))by(intro;apply(YOy s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YoF mid value vlen vf)by(apply(Y1x s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YbKF mid last frame node hp fp sp(n2w count)st pad child tag len value vlen vf ret(YI _ _ _ _ Scan M)ltac:(unfold YaI;rewrite G;exact Ptrs)Ord ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg)Nm Km Measured ltac:(rewrite C;exact Small)C(eq_trans(Fm 160)V)(eq_trans(Fm 168)L)Fir ltac:(rewrite Mem;exact Sources)Outside ltac:(rewrite Mem;exact Own)Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Header)as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import Q6K Q7D.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7D Qa82.
Definition YbKK:=match YbHx with Seq _(If _ _ p)=>p|_=>panLang.Skip end.
Example actual_extension_ref:YbKK=DecCall(strlit "w3")One(strlit "node_write_ref") [YiO 48;YbHq](YbHr(strlit "w3")).
Proof. reflexivity. Qed.
Theorem YbKL {F} (s t:state 64 F)child buf off:mapped s ->Ya s(strlit "buf")buf ->Ya s YK5(n2w off) ->eval s(YiO 48)=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->evaluate(YbKK,s)=(None,t) ->let width:=w2n(Y0q s child)in Ya t YK5(n2w(off+width)) /\(YZ s ->YZ t) /\ forall frame,YiA(cells frame)(YnO(w2n buf+off)width) -> (YS4 child(YbJc s child)(child_length s child) ->YbJa s child(child_length s child)frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O Child Room E width;rewrite actual_extension_ref in E.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yo;lia).
destruct(YbJe s t(strlit "w3") (YiO 48)YbHq(YbHr(strlit "w3"))child(buf+n2w off)%w M Child(YbHt s buf off B O)ltac:(rewrite Pos;lia)E)as(mid&last&Update& -> &L&_&Safe&Keep).
assert(Keys:Ya mid YK5(n2w off) /\Ya mid(strlit "w3")(n2w width)).
{ unfold Ya,width,YK5;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
pose proof(offset_add mid last _ off width(proj1 Keys)(proj2 Keys)Update)as New.
destruct(YcZ _ _ _ _ Update)as(v&_& ->).
split;[apply Ycy;[discriminate|exact New]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkC.
Import Q6K Qa81 Q7D.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Q7D Qa82 Q6K QU QaZ.
Import SourceSemantics.
Import Qa8c Qa8p Q8Y.
Lemma YbKM {F} (s t:state 64 F)child len frame:globals t=globals s ->memaddrs t=memaddrs s ->YbJa s child len frame ->YbJa t child len frame.
Proof. intros G D;unfold YbJa;rewrite G,D;auto. Qed.
Theorem YbKN {F} (s t:state 64 F)frame node buf off compact clen cf child tag len:mapped s ->YZ s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "buf")buf ->Ya s YK5(n2w off) ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->YoF s compact clen cf ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->let start:=w2n buf+off in let ks:=Ym1 clen cf in let rs:=w2n(YYT child tag len)in start+ks+128<dimword 64 ->w2n clen+9<dimword 64 ->Y2a frame buf ->start+ks+rs<=w2n Yy ->(YS4 child tag len ->YbJa s child len frame) ->holds frame(memory s) ->evaluate(YbHw,s)=(None,t) ->Ya t YK5(n2w(off+ks+rs)) /\YZ t/\holds frame(memory t).
Proof.
intros Map Arena Node Kind Buf Off Compact Length CFirst Ptr Saved start ks rs Room CS Away Fit Perm Own Run.
assert(KAt:w2n(buf+n2w off)%w=start)by(unfold start;apply Yo;lia).
destruct(YbHp s t(strlit "w")YbHq(Var Local(strlit "cbuf")) (Var Local(strlit "clen"))YbHx(buf+n2w off)%w compact clen cf Map(YbHt _ _ _ Buf Off)Compact Length CFirst ltac:(rewrite KAt;lia)CS Run)as(st&last&Tail& -> &G&L&Ms&Endian&Frame).
change(YdV s st(w2n(buf+n2w off)%w)ks)in Frame;rewrite KAt in Frame.
destruct(Ya2 _ _ _ _ Tail)as(mid&Adv&Choice).
assert(Old:Ya st YK5(n2w off))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:Ya st(strlit "w")(n2w ks))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid(strlit "w")off ks Old Emit Adv)as New.
destruct(YcZ _ _ _ _ Adv)as(v&_& ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid)in*end.
assert(Keys:Ya current(strlit "k")(n2w 2) /\Ya current(strlit "buf")buf/\Ya current(strlit "node")node).
{ unfold current,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as(K&B&N).
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite K in Choice.
change(evaluate(YbKK,current)=(None,last))in Choice.
assert(D:memaddrs current=memaddrs s)by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Kept:holds frame(memory current)).
{ apply(holds_local frame(memory s)(memory current));[intros a Live;apply Frame;specialize(Away a Live);unfold start in*;lia|exact Own]. }
destruct(Saved _ Kept)as(ChildEq&Tag&Len).
assert(Field:eval current(YiO 48)=eval s(YiO 48))by(exact(YOy s current node 48 Node N D ChildEq)).
assert(Tg:YbJc current child=tag)by(unfold YbJc;rewrite Tag;reflexivity).
assert(Ln:child_length current child=len)by(unfold child_length;rewrite Len;reflexivity).
assert(W:w2n(Y0q current child)=rs)by(unfold Y0q;rewrite Tg,Ln;reflexivity).
destruct(YbKL current last child buf(off+ks)Ms B New(eq_trans Field Ptr)ltac:(unfold start in Room;lia)Choice)as(Cursor&Safe&FrameEnd).
rewrite W in Cursor,FrameEnd;rewrite Tg,Ln in FrameEnd.
split;[apply Ycy;[discriminate|exact Cursor]|split].
- apply Safe;apply(YbJz s current(eq_sym G)Arena).
- apply FrameEnd;[intros a Live Over;specialize(Away a Live);unfold YnO in Over;unfold start in Fit;lia|intros Need;apply(YbKM s current _ _ _ G D(Perm Need))|exact Kept].
Qed.
End Qa8q.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import Q6r.
Import alignment.
Import QaP Qoa Q1e Qar QU QaS.
Import SourceSemantics.
Import Qa8k Qa8i Qa7r.
Theorem YbKO {F} (s t:state 64 F)hp fp sp payload st pad ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->evaluate(Y6m,s)=(Some(panSem.Return ret),t) ->let bytes:=YkC payload+w2n payload in let floor:=w2n hp+bytes in exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\ memory t=memory fin/\locals entry=(locals s|+ (strlit "hl",ValWord(n2w(YkC payload)))) |+ (strlit "buf",ValWord hp) /\ mapped entry/\YZ entry/\YbJk entry floor st pad/\floor<=w2n Yy/\ memory entry=memory s/\be entry=be s.
Proof.
intros M P Ord St Pad Pay Small Run.
destruct(YbKD s t payload ret M Pay Run)as(u&last&Fill&Out&Loc&Mu&G&Mem&BE).
assert(K:Ya u(strlit "hl")(n2w(YkC payload)) /\Ya u(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct(YbK9 u last hp fp sp payload st pad ret Mu ltac:(unfold YaI;rewrite G;exact P)Ord ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad) (proj1 K)(proj2 K)Small Fill)as(entry&fin&Body&Out2&L&M2&A&W&Hi&Mem2&BE2).
exists entry,fin;rewrite Out,Out2,L,Loc;split;[exact Body|split;[reflexivity|split;[reflexivity|split;[exact M2|split;[exact A|split;[exact W|split;[exact Hi|split;congruence]]]]]]].
Qed.
End Qa8r.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y QaS.
Import SourceSemantics.
Import Qa8c.
Theorem YbKP {F} (s:state 64 F)frame buf floor st pad child len:mapped s ->YbJk s floor st pad ->w2n buf<=floor ->Y2a frame buf ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) ->ordinaryDomain(child+n2w 16)%w ->w2n len+136<dimword 64 ->~cells frame(child+n2w 24)%w ->YbJa s child len frame.
Proof.
intros Map((hp&Hp&Above&High) &St&Pad)Buf Away Al Ap Rs Rp DS DP D Size Sep.
exists hp,st,pad;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:intros a Live Over;specialize(Away a Live);unfold YnO in Over;lia.
Qed.
End Qa8s.
Module Qa8t.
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
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi6 Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T.
Local Opaque YkC.
Import Q6K Qa81 Q6r.
Import alignment.
Import Qa85 Qa84 QaP Qoa Q1e Qa8Y Qar Qa82 Q6K QU QaZ.
Import SourceSemantics.
Import Qa8c Q8Y Qa8q.
Theorem YbKQ {F} (s t:state 64 F)frame node buf payload compact clen cf child tag len ret:mapped s ->YZ s ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(YkC payload)) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->YoF s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n buf) ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y2a frame buf ->(YS4 child tag len ->YbJa s child len frame) ->let hw:=YkC payload in let ks:=Ym1 clen cf in let rs:=w2n(YYT child tag len)in w2n buf+hw+ks+rs<=w2n Yy ->w2n clen+9<dimword 64 ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf/\memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+rs)) /\holds frame(memory t).
Proof.
intros Map Arena Own Node Kind Buf Hl Pay Comp Cl First Low Ptr Sources Outside Perm hw ks rs Fit Size C8 C16 E.
assert(R:w2n buf+hw+ks+128<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(YdA YbI1 _ s t ret(fun a b v R=>Ytm YbI1 eq_refl a b(Some(panSem.Return v))R)E)as(u&Header&Rest).
destruct(YbI2 s u buf payload(proj1 Map)Buf Pay ltac:(unfold hw in R;lia)Header)as(L&G&HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off&fin&Read&Body& ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as<-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;destruct(YdA p _ entry fin ret(fun a b v R=>Ytm p eq_refl a b(Some(panSem.Return v))R)Body)as(mid&Choose&Publish)end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "buf")buf/\Ya entry YK5(n2w hw) /\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya,YK5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as(N&K&B&Off&C&Clen).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame(memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);unfold hw in Fit;lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header)as(D&_&Byte&_).
destruct(Sources _ Owned)as(Field&_).
assert(Fir:YoF entry compact clen cf).
{ destruct((n2w 0<+clen)%w)eqn:Pos;[|unfold YoF in*;rewrite Pos in*;exact First].
apply(Y1x s entry _ _ _ D Byte);[apply HF;left;apply Low;reflexivity|exact First]. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(YbHw,entry)=(None,mid))in Choose.
destruct(YbKN entry mid frame node buf hw compact clen cf child tag len(YI _ _ _ _ Header Map) (YbJz s entry(eq_sym G)Arena)N K B Off C Clen Fir(eq_trans(YOy s entry node 48 Node N D Field)Ptr)ltac:(intros m H;rewrite Field;exact(Sources m H))R Size Outside Fit ltac:(intros Need;exact(YbKM s entry _ _ _ G D(Perm Need)))Owned Choose)as(Written&_&Kept).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHw eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHw eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YbI0 mid fin node buf _ ret NM BM Written Publish)as(-> &Buffer&Count&Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame(memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qa8t.
Module Qa8u.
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
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8r Qa8s Qa8t Qa7r.
Theorem YbKR {F} (s t:state 64 F)frame node hp fp sp st pad payload compact clen cf child tag len ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->YoF s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y2a frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (YS4 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->w2n payload=Ym1 clen cf+w2n(YYT child tag len) ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Y6m,s)=(Some(panSem.Return ret),t) ->let bytes:=YkC payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Kind Pay C Cl First Low Ptr Sources Out As Ap Rs Rp St Pad Digest Sum Size CS C8 C16 E bytes.
destruct(YbKO s t hp fp sp payload st pad ret M P Ord StG Pg Pay Size E)as(entry&fin&Body&MemOut&Loc&Me&A&Work&Limit&Mem&BE).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "buf")hp/\ Ya entry(strlit "hl")(n2w(YkC payload)) /\Ya entry(strlit "payload")payload/\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as(N&KindE&B&H&PayE&Ce&ClE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:eval entry(YiO 48)=eval s(YiO 48))by(apply(YOy s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:YoF entry compact clen cf)by(apply(Y1x s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(Perm:YS4 child tag len ->YbJa entry child len frame).
{ intro Need;destruct(Digest Need)as(Dom&Room&Sep);apply(YbKP entry frame hp(w2n hp+bytes)st pad child len);try assumption;lia. }
destruct(YbKQ entry fin frame node hp payload compact clen cf child tag len ret Me A ltac:(rewrite Mem;exact Own)N KindE B H PayE Ce ClE Fir Low(eq_trans Field Ptr)ltac:(rewrite Mem;exact Sources)Out Perm ltac:(lia)CS C8 C16 Body)as(-> &Cache&Count&Keep).
assert(Eq:YkC payload+Ym1 clen cf+w2n(YYT child tag len)=bytes)by(unfold bytes;lia).
rewrite Eq in Count;rewrite MemOut;auto 6.
Qed.
End Qa8u.
Module Qa8v.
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
Import QaB Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qnn Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qbw Qoa Q1e Qa8Z Qa82 QU.
Import SourceSemantics.
Import QpF Qqg Qs3.
Theorem YbKS {F} (s t:state 64 F)n child:code s=Yi ->Ya s YvS(n2w n) ->eval s(YiO 48)=Some(ValWord child) ->evaluate(YHU,s)=(None,t) ->Ya t YvS(n2w(n+w2n(Y0q s child))) /\Yx t=Yx s.
Proof.
intros C Len Child E;split.
- destruct(Yhp _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&A&L&Call&Run& ->).
change(extra.OPT_MMAP(eval s)[YiO 48]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite Child in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_ref_len")=Some([(strlit "child",One)],(Yh guestFn_node_ref_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Yeb _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Key& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st)in Call end.
pose proof(YbIw start z child(YbJc s child)(child_length s child)val C Key(YbJd _)(YbJd _)Call)as Ret.
change(val=ValWord(Y0q s child))in Ret;rewrite Ret in Run.
set(k:=w2n(Y0q s child));assert(W:n2w k=Y0q s child)by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(P:Ya entry YvS(n2w n) /\Ya entry(strlit "rl")(n2w k)).
{ unfold entry,Ya,YvS;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W;auto. }
apply Ycy;[discriminate|exact(YbFJ entry u _ n k(proj1 P)(proj2 P)Run)].
- apply(YbEP(reader_env scan_readers)(YbEQ scan_readers ltac:(vm_compute;reflexivity))YHU ltac:(vm_compute;reflexivity)s t None C E).
Qed.
End Qa8v.
Module Qa8w.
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
Import QQ.
Import Parameters SourceSemantics.
Import Qi6 Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QaO Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa7r Qa8u Qa8v Qa8K Qqg Qs3.
Theorem YbKT {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Ym1 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y2a frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (YS4 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Ym1 clen cf+w2n(YYT child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->let bytes:=YkC(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YvL s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(Ym1 clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YvL st(strlit "fr")fr 40(n2w(Ym1 clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YvL st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YvL st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu4 2 YHU)(Seq(Yu4 3 YIo)Y6m),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytm(Yu4 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Ym1 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[Yu4 evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YHU,entry)=(None,mid))in Ext.
assert(Fe:eval entry(YiO 48)=eval s(YiO 48))by(apply(YOy s entry node 48 Node Ne);reflexivity).
destruct(YbKS entry mid(Ym1 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y0q entry child=YYT child tag len)by(unfold Y0q,YbJc,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YHU=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YHU Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdA _ _ _ _ _(fun a b v R=>Ytm(Yu4 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[Yu4 evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Field:eval mid(YiO 48)=eval s(YiO 48))by(apply(YOy s mid node _ Node Nm D0);rewrite Mem;reflexivity).
assert(Fir:YoF mid compact clen cf)by(apply(Y1x s mid _ _ _ D0 BE);[rewrite Mem;reflexivity|exact First]).
pose proof(YbKR mid last frame node hp fp sp st pad(n2w count)compact clen cf child tag len ret(YI _ _ _ _ Ext M)ltac:(unfold YaI;rewrite G;exact P)Ord ltac:(rewrite Mem;exact Own)ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg)Nm Km Measured(Keep _ _ Co eq_refl)(Keep _ _ Cl eq_refl)Fir Low(eq_trans Field Ptr)ltac:(rewrite Mem;exact Sources)Out As Ap Rs Rpad St Pad Digest C ltac:(rewrite C;exact Small)CS C8 C16 Header)as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
Qed.
End Qa8w.
Module Qa8x.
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
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qa87 Qar Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8M Qa8L QnU QrW Qa8w.
Definition YbKU(node child a:word64):=In a[(node+n2w 48)%w;child;(child+n2w 16)%w].
Definition YbKV(m:Yxn)(node child:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>YbKU node child a \/w2n Yy<=w2n a;holds:=fun m'=>forall a,YbKU node child a \/w2n Yy<=w2n a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition YbKW {F} (s:state 64 F)fr node:=exists hp fp sp st pad compact clen cf child tag len,let frame:=YbKV(memory s)node child in YaI s hp fp sp/\YbA hp fp sp/\ FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ memory s node=panSem.Word(n2w 2) /\memory s(fr+n2w 40)%w=panSem.Word(n2w(Ym1 clen cf)) /\ memory s(fr+n2w 24)%w=panSem.Word compact/\memory s(fr+n2w 32)%w=panSem.Word clen/\ YoF s compact clen cf/\((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\ memory s(node+n2w 48)%w=panSem.Word child/\memaddrs s(node+n2w 48)%w/\ memory s child=panSem.Word tag/\memory s(child+n2w 16)%w=panSem.Word len/\ Y2a frame hp/\aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ YiA(cells frame)(YnO(w2n st)200) /\YiA(cells frame)(YnO(w2n pad)136) /\ (YS4 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) /\ Ym1 clen cf+w2n(YYT child tag len)+9<dimword 64/\w2n clen+9<dimword 64/\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w.
Theorem YbKX {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykl s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKW s fr node ->evaluate(YyJ,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKV(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKU;cbn;auto. }
destruct(YbKT entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run)as(_&_&_&_&Saved).
intros a InA;apply Saved;right;pose proof(YbIT _ _ _ Links a InA);change(w2n Yy)with scratchStart;lia.
Qed.
End Qa8x.
Module Qa8y.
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
Import Parameters SourceSemantics.
Import Qa2 ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import Qgb ProtectedGlobal.
Import Qs7.
Example begin_stores_global key:call_global_check key(preserves_key key 0)YbFK=true.
Proof. reflexivity. Qed.
Theorem YbKY {F} (s t:state 64 F)ret:code s=Yi ->eval s YbFN=Some(ValWord(n2w 3)) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Code Tag E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
change(eval s YbFN=Some tag)in Read;rewrite Tag in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry(strlit "k")(n2w 3))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body eval]in Run;rewrite K in Run;change(evaluate(YbFK,entry)=(Some(panSem.Return ret),last))in Run|| (change(evaluate(panLang.Skip,entry))with(None,entry)in Run;change(evaluate(YbFK,entry)=(Some(panSem.Return ret),last))in Run).
change(globals last=globals entry);apply fmap_eq_flookup;intro key.
exact(YbN key _(YbK _ 0)YbFK(begin_stores_global key)entry last _ Code Run).
Qed.
Example begin_keeps_workspace key:In key(map strlit["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->call_global_check key(preserves_key key 16)(Yh guestFn__node_rlp_begin)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem YbKZ {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->forall key,In key(map strlit["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E key H;exact(YbN key _(YbK _ 16)_(begin_keeps_workspace key H)s t _ C E). Qed.
End Qa8y.
Module Qa8z.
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
Import Qaa QQ Qbr.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal Qbr.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import Qs7 Qa8F Qa8H QeZ Qa8Y Qoa QaP Qa8N Qa8x Qa8y Qo4.
Definition YbKa {F} (s:state 64 F) (node hp st pad:word64):=exists child tag len,let frame:=YbKV(memory s)node child in memory s node=panSem.Word(n2w 2) /\w2n node+56<=w2n hp/\memory s(node+n2w 48)%w=panSem.Word child/\memaddrs s(node+n2w 48)%w/\ memory s child=panSem.Word tag/\memory s(child+n2w 16)%w=panSem.Word len/\ (forall a,YbKU node child a ->w2n a+8<=w2n hp) /\ aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ YiA(cells frame)(YnO(w2n st)200) /\YiA(cells frame)(YnO(w2n pad)136) /\ (YS4 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) /\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w.
Lemma YbKb child tag len:w2n(YYT child tag len)<=33.
Proof.
unfold YYT,YbIt;destruct(bool_decide(child=n2w 0));[vm_compute;discriminate|].
destruct(bool_decide(tag=n2w 0));[reflexivity|];destruct((len<+n2w 32)%w)eqn:Small;[|reflexivity].
rewrite word_lo_w2n in Small;apply N.ltb_lt in Small;change(w2n len<32)in Small;lia.
Qed.
Theorem YbKc {F} (s t:state 64 F)fr node hp fp sp st pad ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbFN=Some(ValWord(n2w 2)) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->YbKa s node hp st pad ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbKW t fr node.
Proof.
intros M P Ord StG Pg Fr Node Tag Low High(child&tag&len&Kind&Before&Ptr&Pd&ChildTag&Length&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16)Run.
destruct(YbIM s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_intror eq_refl)Run)as(next&Next&Adv&Fit).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp)by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n Yy ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;change(w2n Yy)with scratchStart in Lo;lia. }
destruct(YbII s t fr node hp(n2w 2)0 ret M(proj1 P)Base Fr Node Tag(or_introl(conj eq_refl eq_refl)) (Apart(byte_align hp)ltac:(lia))Run)as(clen&cf&Buf&Cl&Pay&Clsize&CF&Keep);rewrite N.add_0_r in Pay.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a H;apply Keep;[left;exact H|apply Apart;lia]).
assert(Saved:forall a,YbKU node child a ->memory t a=memory s a)by(intros a H;apply Old,Below;exact H).
assert(AT:YZ t).
{ apply(Yv0 walk_helpers YbHE(Yh guestFn__node_rlp_begin)ltac:(vm_compute;reflexivity)s t(Some(panSem.Return ret))M);[exists hp,fp,sp;auto|exact Run|exact Logic.I]. }
destruct AT as(h2&f2&s2&Pt&Ot);pose proof(proj1 Pt)as H;rewrite Next in H;injection H as<-.
pose proof(YbKZ s t ret(proj1 M)Run)as G;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
exists next,f2,s2,st,pad,hp,clen,cf,child,tag,len;split;[exact Pt|split;[exact Ot|split;[rewrite G by(cbn;auto);exact StG|split;[rewrite G by(cbn;auto);exact Pg|]]]].
split;[rewrite Old by lia;exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[lia|]]]]]].
split;[rewrite Saved by(unfold YbKU;cbn;auto);exact Ptr|split;[rewrite D;exact Pd|split;[rewrite Saved by(unfold YbKU;cbn;auto);exact ChildTag|split;[rewrite Saved by(unfold YbKU;cbn;auto);exact Length|]]]].
split;[intros a[Meta|Hi];[left;specialize(Below a Meta);lia|right;exact Hi]|].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(YbKb child tag len);pose proof(YbIW clen cf);change heapEnd with 33806089704 in Clsize.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
Qed.
End Qa8z.
Module Qa90.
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
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl Qa7x Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qa87 Qar Qa82 QU.
Import SourceSemantics.
Import Qxs Qa8f Qa8g Qa8o Qa8M Qa8L QnU QrW.
Definition YbKd {F} (s:state 64 F)fr node:=exists hp fp sp st pad child tag len value vlen vf,let frame:=YbK5(memory s)node child tag value vlen in YaI s hp fp sp/\YbA hp fp sp/\ FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ memory s node=panSem.Word(n2w 3) /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0) /\ Y9A(YbJp child tag len)0 16+Ym1 vlen vf+9<dimword 64/\ memory s(node+n2w 160)%w=panSem.Word value/\memory s(node+n2w 168)%w=panSem.Word vlen/\ memaddrs s(node+n2w 160)%w/\memaddrs s(node+n2w 168)%w/\YoF s value vlen vf/\ (forall a,YbK3 node child tag a \/YbK1 node value vlen a ->w2n a+8<=w2n hp) /\ w2n vlen+9<dimword 64/\~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w/\ (forall i,i<16 ->ordinaryDomain(slot_address node i)) /\ (forall i,i<16 ->memory s(slot_address node i)=panSem.Word(child i) /\ (child i<>n2w 0 ->memory s(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->memory s(child i+n2w 16)%w=panSem.Word(len i)))) /\ aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ YiA(cells frame)(YnO(w2n st)200) /\YiA(cells frame)(YnO(w2n pad)136) /\ (forall i,i<16 ->YS4(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w).
Theorem YbKe {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykl s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKd s fr node ->evaluate(YyJ,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK5(memory s)node child tag value vlen).
destruct(YbKJ entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbK7 _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbK6 _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run)as(_&_&_&_&Saved).
intros a InA;apply Saved;right;right;pose proof(YbIT _ _ _ Links a InA);change(w2n Yy)with scratchStart;lia.
Qed.
End Qa90.
Module QqZ.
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
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QeZ QaP Qoa Q1e Qa8Y Qar Qa8Z.
Import SourceSemantics.
Import Qxs Qa8f Qa8g Qa90 Qa8z Qa8N.
Definition YkX(m:Yxn)node i:=theWord(m(slot_address node i)).
Definition tag_at(m:Yxn)node i:=theWord(m(YkX m node i)).
Definition length_at(m:Yxn)node i:=theWord(m(YkX m node i+n2w 16)%w).
Lemma YbKf child tag len k:YbJq(YbJp child tag len)0 k<=33*N.of_nat k.
Proof. induction k;[reflexivity|cbn[YbJq];rewrite Nat2N.inj_succ;assert(W:YbJp child tag len(N.of_nat k)<=33)by apply YbKb;lia]. Qed.
Lemma YbKg {F} (s:state 64 F)value vlen: ((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) ->exists vf,YoF s value vlen vf.
Proof.
intros D;unfold YoF;destruct((n2w 0<+vlen)%w)eqn:Pos;[|exists(n2w 0);reflexivity].
cbn[eval ValWord];unfold mem_load_byte;destruct(memory s(byte_align value));destruct(classical_dec _)as[Yes|No];[eexists;reflexivity|exfalso;apply No,D;reflexivity].
Qed.
Definition YbKh {F} (s:state 64 F) (node hp st pad:word64):=let m:=memory s in let child:=YkX m node in let tag:=tag_at m node in let len:=length_at m node in let value:=theWord(m(node+n2w 160)%w)in let vlen:=theWord(m(node+n2w 168)%w)in let frame:=YbK5 m node child tag value vlen in m node=panSem.Word(n2w 3) /\memaddrs s(node+n2w 160)%w/\memaddrs s(node+n2w 168)%w/\ ((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) /\w2n vlen<=heapEnd/\ (forall a,YbK3 node child tag a \/YbK1 node value vlen a ->w2n a+8<=w2n hp) /\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w/\ (forall i,i<16 ->ordinaryDomain(slot_address node i)) /\aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ YiA(cells frame)(YnO(w2n st)200) /\YiA(cells frame)(YnO(w2n pad)136) /\ (forall i,i<16 ->YS4(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w).
Theorem YbKi {F} (s:state 64 F)fr node hp fp sp st pad:YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->YbKh s node hp st pad ->YbKd s fr node.
Proof.
intros P O Sg Pg Pay;unfold YbKh.
set(m:=memory s);set(child:=YkX m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind&DV&DL&D&Bound&Below&C8&C16&Table&As&Ap&Rs&Rp&St&Pad&Hash).
destruct(YbKg s value vlen D)as(vf&First).
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[exact Kind|split;[exact Pay|]]]]]].
pose proof(YbKf child tag len 16)as Ref;change(Y9A(YbJp child tag len)0 16<=528)in Ref.
pose proof(YbIW vlen vf)as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64)with 18446744073709551616;lia|split;[apply YbJd|split;[apply YbJd|split;[exact DV|split;[exact DL|split;[exact First|split;[exact Below|]]]]]]].
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros;split;[apply YbJd|intros;split;[apply YbJd|intros;apply YbJd]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End QqZ.
Module Qa91.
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
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import Qa81.
Import alignment.
Import QaP Qoa Q1e Qar Qa8Z Qa82.
Import SourceSemantics.
Import Qxs Qa8f Qa8g Qa90 Qa8N QqZ.
Theorem YbKj {F} (s t:state 64 F)fr node hp fp sp st pad:YaI t hp fp sp ->YbA hp fp sp ->FLOOKUP(globals t)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals t)(strlit "keccak_pad")=Some(ValWord pad) ->memory t(fr+n2w 40)%w=panSem.Word(n2w 0) ->memory t node=memory s node ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbKh s node hp st pad ->YbKd t fr node.
Proof.
intros P O Sg Pg Pay Node Dom BE Same;unfold YbKh.
set(m:=memory s);set(child:=YkX m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind&DV&DL&D&Bound&Below&C8&C16&Table&As&Ap&Rs&Rp&St&Pad&Hash).
destruct(YbKg s value vlen D)as(vf&First).
assert(Keep:forall a,YbK3 node child tag a \/YbK1 node value vlen a ->memory t a=m a)by(intros a H;exact(Same a(Below a H))).
assert(V:memory t(node+n2w 160)%w=panSem.Word value).
{ rewrite Keep by(right;left;cbn;auto);apply YbJd. }
assert(L:memory t(node+n2w 168)%w=panSem.Word vlen).
{ rewrite Keep by(right;left;cbn;auto);apply YbJd. }
assert(Fir:YoF t value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold YoF in*;rewrite Pos in*;exact First].
apply(Y1x s t _ _ _ Dom BE);[apply Keep;right;right;auto|exact First]. }
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[rewrite Node;exact Kind|split;[exact Pay|]]]]]].
pose proof(YbKf child tag len 16)as Ref;change(Y9A(YbJp child tag len)0 16<=528)in Ref.
pose proof(YbIW vlen vf)as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact V|split;[exact L|split;[rewrite Dom;exact DV|split;[rewrite Dom;exact DL|split;[exact Fir|split;[exact Below|]]]]]]].
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros i I;assert(K:forall a,a=slot_address node i \/child i<>n2w 0/\(a=child i \/tag i<>n2w 0/\a=(child i+n2w 16)%w) ->memory t a=m a).
{ intros;apply Keep;left;exists i;auto. }
split;[rewrite K by auto;apply YbJd|intros N;split;[rewrite K by auto;apply YbJd|intros Tg;rewrite K by auto 6;apply YbJd]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qa91.
Module Qa92.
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
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qoa Q1e Qar QU.
Import SourceSemantics.
Import Qa90 Qs7 QqZ Qa91 Qa8y.
Theorem YbKk {F} (s t:state 64 F)fr node hp fp sp st pad ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "fr")fr ->eval s YbFN=Some(ValWord(n2w 3)) ->w2n node+8<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->YbKh s node hp st pad ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbKd t fr node.
Proof.
intros M P Ord St Pad Fr Tag Head Low High Input Run;destruct(YbFO s t fr ret Fr Tag Run)as(Pay&Away).
pose proof(YbKY s t ret(proj1 M)Tag Run)as G.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below;apply Away;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;destruct Ord as(_&Hi&_);lia. }
exact(YbKj s t fr node hp fp sp st pad ltac:(unfold YaI;rewrite G;exact P)Ord ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)Pay(Old node Head)D BE Old Input).
Qed.
End Qa92.
Module Qr9.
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
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import Qa8M Qa8K Qa8N Qa87 Qs7 Qlv Qup Qa8z Qa92 QqZ Qa90 Qa8x.
Definition YJT {F} (s:state 64 F)fr node:=YbIU s fr node \/YbKW s fr node \/YbKd s fr node.
Definition Y5b {F} (s:state 64 F)node hp:=YbId s hp node \/exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ (YbKa s node hp st pad \/(w2n node+8<=w2n hp/\YbKh s node hp st pad)).
Theorem YbKl {F} (s t:state 64 F)fr node hp fp sp ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Y5b s node hp ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YJT t fr node.
Proof.
intros M P O Fr Node Low Room Input Run.
assert(Tag:forall kind,memory s node=panSem.Word kind ->eval s YbFN=Some(ValWord kind)).
{ intros kind H;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&_).
assert(V:v=ValWord kind)by(apply(YvL s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact H|exact Read]);exact(eq_trans Read(f_equal Some V)). }
destruct Input as[(value&vlen&vf&K&Before&Ptr&Len&Pd&Ld&First&Sep&Bound)|(st&pad&St&Pad& [Ext|[Below Branch]])].
- left;exact(YbIX s t fr node hp fp sp value vlen vf ret M P O Fr Node(Tag _ K)K Before Low Room Ptr Len Pd Ld First Sep Bound Run).
- right;left;apply(YbKc s t fr node hp fp sp st pad ret M P O St Pad Fr Node);try assumption.
apply Tag;destruct Ext as(child&tag&len&K&_);exact K.
- right;right;exact(YbKk s t fr node hp fp sp st pad ret M P O St Pad Fr(Tag _(proj1 Branch))Below Low Room Branch Run).
Qed.
Theorem YbKm {F} (s t:state 64 F)fr_expr node_expr fr node hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->eval s fr_expr=Some(ValWord fr) ->eval s node_expr=Some(ValWord node) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Y5b s node hp ->evaluate(panLang.Call(Some(None,None))(strlit "_node_rlp_begin")[fr_expr;node_expr],s)=(None,t) ->YJT t fr node.
Proof.
intros M P O Fr Node Low Room Input E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&z&A&L&Run&_& ->).
cbn[extra.OPT_MMAP]in A;rewrite Fr,Node in A;injection A as<-.
rewrite(proj1 M)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbG5 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
exact(YbKl entry z fr node hp fp sp ret M P O(proj1 Keys)(proj2 Keys)Low Room Input Run).
Qed.
End Qr9.
Module Qa93.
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
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qoa Q1e Qa8Y.
Import SourceSemantics.
Import Qa8g QqZ.
Record same_branch_slots(m m':Yxn)node:Prop:={
YbKn:forall i,i<16 ->YkX m' node i=YkX m node i;same_tag:forall i,i<16 ->YkX m node i<>n2w 0 ->tag_at m' node i=tag_at m node i;YbKo:forall i,i<16 ->YkX m node i<>n2w 0 ->tag_at m node i<>n2w 0 ->length_at m' node i=length_at m node i }.
Lemma YbKp m m' node: (forall a,YbK3 node(YkX m node)(tag_at m node)a ->m' a=m a) ->same_branch_slots m m' node.
Proof.
intros Keep;assert(Ptr:forall i,i<16 ->YkX m' node i=YkX m node i).
{ intros i I;unfold YkX;rewrite Keep;[reflexivity|exists i;auto]. }
constructor;[exact Ptr| |].
- intros i I N;unfold tag_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 6].
- intros i I N T;unfold length_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 7].
Qed.
Lemma YbKq m m' node:same_branch_slots m m' node ->forall a,YbK3 node(YkX m' node)(tag_at m' node)a<->YbK3 node(YkX m node)(tag_at m node)a.
Proof.
intros[P T L]a;split;intros(i&I& [Slot|(N& [Self|(Tag&Cell)])]);exists i;split;try exact I;try(left;exact Slot).
- rewrite P in N,Self by exact I;auto.
- rewrite P in N,Cell by exact I;rewrite T in Tag by assumption;auto 6.
- rewrite P by exact I;auto.
- rewrite P by exact I;rewrite T by assumption;auto 6.
Qed.
Lemma YbKr m m' node i:same_branch_slots m m' node ->i<16 ->YS4(YkX m' node i)(tag_at m' node i)(length_at m' node i) ->YS4(YkX m node i)(tag_at m node i)(length_at m node i) /\length_at m' node i=length_at m node i.
Proof.
intros[P T L]I(NZ&Tag&Long);rewrite P in NZ by exact I;rewrite T in Tag by assumption.
rewrite L in Long by assumption;split;[exact(conj NZ(conj Tag Long))|apply L;assumption].
Qed.
End Qa93.
Module Qa94.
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
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import QaP Qoa Q1e.
Import SourceSemantics.
Import Qa8f Qa8g QqZ Qa93.
Theorem YbKs {F} (s t:state 64 F)node hp next st pad:YbKh s node hp st pad ->memaddrs t=memaddrs s ->w2n hp<=w2n next ->memory t node=memory s node -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbKh t node next st pad.
Proof.
unfold YbKh;set(m:=memory s);set(other:=memory t).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind&DV&DL&D&Bound&Below&C8&C16&Table&As&Ap&Rs&Rp&St&Pad&Hash)Dom Rise Tag Same.
assert(Keep:forall a,YbK3 node(YkX m node)(tag_at m node)a \/YbK1 node value vlen a ->other a=m a)by(intros a Src;apply Same,Below;exact Src).
assert(E160:other(node+n2w 160)%w=m(node+n2w 160)%w)by(apply Keep;right;left;cbn;auto).
assert(E168:other(node+n2w 168)%w=m(node+n2w 168)%w)by(apply Keep;right;left;cbn;auto).
rewrite E160,E168;fold value vlen;rewrite Dom;change(memory t node=memory s node)in Tag;change(other node=m node)in Tag;rewrite Tag.
assert(Slots:same_branch_slots m other node)by(apply YbKp;intros a H;apply Keep;auto).
assert(H:forall a,cells(YbK5 other node(YkX other node)(tag_at other node)value vlen)a ->cells(YbK5 m node(YkX m node)(tag_at m node)value vlen)a).
{ intros a[Meta|[V|High]];[left;exact(proj1(YbKq m other node Slots a)Meta)|right;auto|right;auto]. }
split;[exact Kind|split;[exact DV|split;[exact DL|split;[exact D|split;[exact Bound|split]]]]].
- intros a[Meta|V];[pose proof(Below a(or_introl(proj1(YbKq m other node Slots a)Meta)))|pose proof(Below a(or_intror V))];lia.
- split;[intros Live;apply C8,H,Live|split;[intros Live;apply C16,H,Live|split;[exact Table|]]].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[intros a A;apply St,H,A|split;[intros a A;apply Pad,H,A|]]]]]].
intros i I Need;destruct(YbKr m other node i Slots I Need)as(Old&L).
rewrite(YbKn _ _ _ Slots i I),L;destruct(Hash i I Old)as(Ptr&Safe&Sep);split;[exact Ptr|split;[exact Safe|intros A;apply Sep,H,A]].
Qed.
End Qa94.
Module Qvb.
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
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkC.
Import alignment.
Import Qup Qa8z Qa8x Qr9 Qa94.
Lemma YbKt {F} (s t:state 64 F)node hp st pad:YbKa s node hp st pad ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbKa t node hp st pad.
Proof.
intros(child&tag&len&K&Bounds&Ptr&Dom&Tag&Len&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16)D Same.
assert(Keep:forall a,YbKU node child a ->memory t a=memory s a)by(intros a H;apply Same,Below;exact H).
exists child,tag,len;rewrite Same by lia;split;[exact K|split;[exact Bounds|]].
split;[rewrite Keep by(unfold YbKU;cbn;auto);exact Ptr|split;[rewrite D;exact Dom|split;[rewrite Keep by(unfold YbKU;cbn;auto);exact Tag|split;[rewrite Keep by(unfold YbKU;cbn;auto);exact Len|]]]].
exact(conj Below(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad(conj Digest(conj C8 C16))))))))).
Qed.
Theorem YbKu {F} (s t:state 64 F)node hp:Y5b s node hp ->memaddrs t=memaddrs s ->be t=be s -> (forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y5b t node hp.
Proof.
intros[Leaf|(st&pad&S&P& [Ext|[Lo Br]])]D BE G Same.
- left;exact(YbIe s t hp node D BE Same Leaf).
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|left;exact(YbKt s t node hp st pad Ext D Same)]].
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|right;split;[exact Lo|exact(YbKs s t node hp hp st pad Br D(N.le_refl _) (Same node Lo)Same)]]].
Qed.
End Qvb.
