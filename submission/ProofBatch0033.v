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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QaO Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP Qbw QnV Q0y Qa8Z QU.
Import SourceSemantics.
Import QwY Qgt Qo1.
Definition YbJR:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma YbJS {F} (s:state 64 F)node i child:Ya s(strlit "node")node ->Ya s(strlit "i")(n2w i) ->memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->eval s YbJR=Some(ValWord child).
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
Lemma YbJT {F} (s t:state 64 F)i n child:code s=Yi ->Ya s(strlit "i")(n2w i) ->Ya s YwL(n2w n) ->eval s YbJR=Some(ValWord child) ->evaluate(YbEm,s)=(None,t) ->Ya t(strlit "i")(n2w(i+1)) /\Ya t YwL(n2w(n+w2n(Y4e s child))).
Proof.
intros C Id Len Child E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&A&L&Call&Run& ->).
change(extra.OPT_MMAP(eval s)[YbJR]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite Child in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_ref_len")=Some([(strlit "child",One)],(Yh guestFn_node_ref_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Yd8 _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Key& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st)in Call end.
pose proof(YbIR start z child(YbJ7 s child)(child_length s child)val C Key(YbJ8 _)(YbJ8 _)Call)as Ret.
change(val=ValWord(Y4e s child))in Ret;rewrite Ret in Run.
set(k:=w2n(Y4e s child));assert(W:n2w k=Y4e s child)by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqz _ _ _ _ Run)as(mid&Update&Inc).
assert(P:Ya entry YwL(n2w n) /\Ya entry(strlit "rl2")(n2w k) /\Ya entry(strlit "i")(n2w i)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite W;auto. }
destruct P as(Nn&Mm&Ii);pose proof(YbEn entry mid _ n k Nn Mm Update)as Sum.
assert(Im:Ya mid(strlit "i")(n2w i)).
{ unfold Ya;lazymatch type of Update with evaluate(?p,_)=_=>rewrite(Ybf(strlit "i")p eq_refl _ _ _ Update I)end;exact Ii. }
split.
- apply Ycw;[discriminate|].
lazymatch type of Inc with evaluate(?p,_)=_=>pose proof(YpR(strlit "i")p 1 eq_refl mid _ Im)as Adv end;rewrite Inc in Adv;cbn[Yvs]in Adv;rewrite word_add_n2w in Adv;exact Adv.
- apply Ycw;[discriminate|].
unfold Ya;lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(Ybf YwL p eq_refl _ _ _ Inc I)end;exact Sum.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qi2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QmY QqB QaO Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP QnV Q0y QU Ql4.
Import SourceSemantics.
Import QwY Ql4 QoY Qa8d Qo1 Qsr.
Theorem YbJU {F} (s t:state 64 F)frame node child tag len base i:let width:=YbJK child tag len in let offset:=YbJM width base in YbJO frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->Ya s(strlit "i")(n2w i) ->Ya s YwL(n2w(offset i)) ->evaluate(YbEl,s)=(None,t) ->Ya t YwL(n2w(offset 16)).
Proof.
intros width offset Reads Domain;remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel M Own Bound Node Id P Run;change(evaluate(While scan_guard YbEm,s)=(None,t))in Run.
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
destruct(clock s=?0);[discriminate|];destruct(evaluate(YbEm,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YuF YbEm eq_refl _ _ _ Step)as Exit;destruct r;contradiction||discriminate Run. }
pose proof(YbJP(dec_clock s)frame node child tag len i Reads Own Small)as Eq.
destruct(Reads _ Own i Small)as(Ptr&_).
assert(Ch:eval(dec_clock s)YbJR=Some(ValWord(child i))).
{ apply(YbJS(dec_clock s)node i _ Node Id);[change(memaddrs s(slot_address node i));rewrite(proj2 M);apply Domain;exact Small|exact Ptr]. }
destruct(YbJT(dec_clock s)u i(offset i) (child i)(proj1 M)Id P Ch Step)as[Iu Pu].
rewrite Eq in Pu;change(Ya u YwL(n2w(offset i+width i)))in Pu.
assert(O:offset(i+1)=offset i+width i)by apply YbJN;rewrite<-O in Pu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbEm eq_refl _ _ _ Step Logic.I);exact Node).
assert(Read:@Y3Z F YbEm).
{ apply(YbDt(reader_env scan_readers)(YbDu scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. }
pose proof(f_equal fst(Read(dec_clock s)u None(proj1 M)Step))as Mem.
change(memory u=memory s)in Mem.
exact(IH(16-(i+1))ltac:(lia)u t(i+1)eq_refl(YI _ _ _ _ Step M)ltac:(rewrite Mem;exact Own)ltac:(lia)Nu Iu Pu Run).
- apply N.ltb_ge in Active;assert(i=16)by lia;subst i;injection Run as<-;exact P.
Qed.
End Qa8e.
Module Q8H.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN.
Open Scope N_scope.
Import Qas.
Import Ast.
Import Qv2.
Local Opaque Yi.
Lemma YbJV {F} (a b:state 64 F):globals a=globals b ->Y7 a ->Y7 b.
Proof.
intros G(hp&fp&sp&P&O);exists hp,fp,sp;split;[unfold YaH in*;rewrite<-G;exact P|exact O].
Qed.
End Q8H.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81 Q7F.
Import alignment.
Import QaP QnV Q0y Qas Q7F Qa82 Q6G QU QaS Qa8b.
Import SourceSemantics.
Import Qa8c Qgt Q8H.
Definition YbJW:=Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq YbHI(YbHN(strlit "w5")(Yjt 160)(Yjt 168))).
Definition YbJX(node value vlen a:word64):=In a[(node+n2w 160)%w;(node+n2w 168)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value).
Theorem YbJY {F} (s t:state 64 F)frame floor st pad node buf offset value vlen vf: @YbJH F frame floor st pad node buf offset ->mapped s ->Y7 s ->YbJF s floor st pad ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s YKQ(n2w(offset 0)) ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame buf ->w2n buf+offset 16+Yn7 vlen vf<=w2n Yy ->w2n vlen+9<dimword 64 ->evaluate(YbJW,s)=(None,t) ->Ya t YKQ(n2w(offset 16+Yn7 vlen vf)) /\Y7 t/\YbJF t floor st pad/\holds frame(memory t).
Proof.
intros Layout M A W Own Node B O V L First Sources Outside Room Size Run.
destruct(YdV _ _ _ _ _ _ Run)as(x&fin& [= <-] &Body& ->).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s)in*.
destruct(Yqz _ _ _ _ Body)as(u&Loop&Last).
assert(K:Ya start(strlit "node")node/\Ya start(strlit "buf")buf/\Ya start(strlit "j")(n2w 0) /\Ya start YKQ(n2w(offset 0))).
{ unfold start,Ya,YKQ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Bu&J&Off).
destruct(YbJI start u frame floor st pad node buf offset 0 Layout M A W Own ltac:(lia)Nd Bu J Off Loop)as(End&Au&Wu&Ou).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHI eq_refl start u None Loop Logic.I);exact Nd).
assert(Bu':Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHI eq_refl start u None Loop Logic.I);exact Bu).
pose proof(evaluate_invariants _ _ _ _ Loop)as(D&_&Endian&_).
assert(Fld:forall i,In i[160;168] ->eval u(Yjt i)=eval s(Yjt i)).
{ intros i Inp;apply(YRB s u node _ Node Nu D);apply(Sources _ Ou);left;destruct Inp as[<-|[<-|[]]];cbn;auto. }
assert(Fir:Ype u value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Ype in*;rewrite Pos in*;exact First].
apply(Y3g s u _ _ _ D Endian);[apply(Sources _ Ou);right;auto|exact First]. }
assert(R:w2n buf+offset 16+128<dimword 64)by(change(w2n Yy)with 2952790016 in Room;change(dimword 64)with 18446744073709551616;lia).
destruct(YbHP u fin(strlit "w5")(Yjt 160)(Yjt 168)buf _ _ _ _ ltac:(discriminate) (YI _ _ _ _ Loop M)Bu' End(eq_trans(Fld 160 ltac:(cbn;auto))V) (eq_trans(Fld 168 ltac:(cbn;auto))L)Fir R Size Last)as(Final&G&Range).
split;[apply Ycw;[discriminate|exact Final]|].
split;[apply(YbJV u fin(eq_sym G)Au)|split].
- change(YbJF fin floor st pad);unfold YbJF;rewrite G;exact Wu.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP QnV Q0y.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
Definition YbJZ(node:word64) (child tag:N->word64)a:=exists i,i<16/\ (a=slot_address node i \/ (child i<>n2w 0/\ (a=child i \/(tag i<>n2w 0/\a=(child i+n2w 16)%w)))).
Definition YbJa node child tag value vlen a:=YbJZ node child tag a \/YbJX node value vlen a \/w2n Yy<=w2n a.
Definition YbJb(m:Yxe) (node:word64)(child tag:N->word64)(value vlen:word64):heap_assertion.
Proof.
refine {|cells:=YbJa node child tag value vlen;holds:=fun other=>forall a,YbJa node child tag value vlen a ->other a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Lemma YbJc m node child tag len value vlen: (forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\ (child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i)))) ->YbJO(YbJb m node child tag value vlen)node child tag len.
Proof.
intros Table other Holds i Small;destruct(Table i Small)as(Slot&Child).
assert(Keep:forall a,(a=slot_address node i \/child i<>n2w 0/\(a=child i \/tag i<>n2w 0/\a=(child i+n2w 16)%w)) ->other a=m a).
{ intros a Here;apply Holds;left;exists i;auto. }
split;[rewrite Keep by auto;exact Slot|intros Present;destruct(Child Present)as(T&L);split].
- rewrite Keep by auto;exact T.
- intros Tagged;rewrite Keep by auto 6;apply L;exact Tagged.
Qed.
Lemma YbJd m node child tag value vlen hp: (forall a,YbJZ node child tag a \/YbJX node value vlen a ->w2n a+8<=w2n hp) ->Y5O(YbJb m node child tag value vlen)hp.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi2 Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81 Q6R.
Import alignment.
Import Qa85 Qa84 QaP QnV Q0y Qas Qa82 Q6G QU QaZ QaS Qa8b.
Import SourceSemantics.
Import Qa8c Q8H Qa8f.
Theorem YbJe {F} (s t:state 64 F)frame floor st pad node buf payload offset value vlen vf ret: @YbJH F frame floor st pad node buf offset ->offset 0=Ykz payload ->mapped s ->Y7 s ->YbJF s floor st pad ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(Ykz payload)) ->Ya s(strlit "payload")payload ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame buf ->w2n buf+Ykz payload<=w2n Yy ->w2n buf+offset 16+Yn7 vlen vf<=w2n Yy ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf/\ memory t(node+n2w 16)%w=panSem.Word(n2w(offset 16+Yn7 vlen vf)) /\holds frame(memory t).
Proof.
intros Layout Zero Map Arena Work Own Node Kind Buf Hl Pay Ptr Len First Sources Outside HeaderRoom Room Size C8 C16 E.
assert(R:w2n buf+128<dimword 64)by(change(w2n Yy)with 2952790016 in HeaderRoom;change(dimword 64)with 18446744073709551616;lia).
destruct(YdE YbHW _ s t ret(fun a b v R=>YuF YbHW eq_refl a b(Some(panSem.Return v))R)E)as(u&Header&Rest).
destruct(YbHX s u buf payload(proj1 Map)Buf Pay ltac:(lia)Header)as(L&G&HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off&fin&Read&Body& ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as<-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;destruct(YdE p _ entry fin ret(fun a b v R=>YuF p eq_refl a b(Some(panSem.Return v))R)Body)as(mid&Choose&Publish)end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "buf")buf/\Ya entry YKQ(n2w(offset 0))).
{ unfold entry,Ya,YKQ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Zero;auto. }
destruct Keys as(N&K&B&Off).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame(memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header)as(D&_&Byte&_).
assert(Same:forall a,YbJX node value vlen a ->memory entry a=memory s a)by(exact(Sources _ Owned)).
assert(Fld:forall i,In i[160;168] ->eval entry(Yjt i)=eval s(Yjt i)).
{ intros i I;apply(YRB s entry node i Node N D);apply Same;left;destruct I as[<-|[<-|[]]];cbn;auto. }
assert(Fir:Ype entry value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Ype in*;rewrite Pos in*;exact First].
apply(Y3g s entry _ _ _ D Byte);[apply Same;right;auto|exact First]. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(YbJW,entry)=(None,mid))in Choose.
assert(WorkE:YbJF entry floor st pad)by(unfold YbJF;change(globals entry)with(globals u);rewrite G;exact Work).
destruct(YbJY entry mid frame floor st pad node buf offset value vlen vf Layout(YI _ _ _ _ Header Map)(YbJV s entry(eq_sym G)Arena)WorkE Owned N B Off(eq_trans(Fld 160 ltac:(cbn;auto))Ptr)(eq_trans(Fld 168 ltac:(cbn;auto))Len)Fir ltac:(intros m OK a Src;rewrite(Same a Src);apply(Sources _ OK _ Src))Outside Room Size Choose)as(Written&_&_&Kept).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbJW eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbJW eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YbHV mid fin node buf _ ret NM BM Written Publish)as(-> &Buffer&Count&Cache).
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas QtE QbJ QbX Qbb QqB Q7Q Qa7w.
Local Opaque Ykz.
Import Q6R.
Import alignment.
Import QaP Qbw QnV Q0y Qas QU QaS.
Import SourceSemantics.
Theorem YbJf {F} (s t:state 64 F)hp fp sp payload st pad ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "hl")(n2w(Ykz payload)) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->evaluate(YbEy,s)=(Some(panSem.Return ret),t) ->let bytes:=Ykz payload+w2n payload in let floor:=w2n hp+bytes in exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\ memory t=memory fin/\locals entry=locals s|+ (strlit "buf",ValWord hp) /\ mapped entry/\Y7 entry/\YbJF entry floor st pad/\floor<=w2n Yy/\ memory entry=memory s/\be entry=be s.
Proof.
intros Map P Ord St Pad Hl Pay PS E bytes floor.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Alloc&Run& ->).
assert(Add:eval s YbEx=Some(ValWord(n2w bytes))).
{ unfold YbEx;cbn[eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(Ykz payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Map)in L.
destruct(YAp _ _ _ _(dec_clock s)z hp fp sp _(proj1 Map)P Ord L Alloc)as(-> &Space&Pz&Oz&Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YI _ _ _ _ Alloc Map)as Mz.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(m& [= <-] &Key& ->).
destruct(YdU(set_locals ls(dec_clock s))z(n2w bytes)_(proj1 Map)Key Alloc)as(p&Gp&_&Limit&V&_&G).
injection V as<-.
assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbH5 payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|split]]]].
- exists(Qad.Yac hp(n2w bytes)),fp,sp;split;assumption.
- assert(W:YbJF entry floor st pad).
{ unfold YbJF;change(globals entry)with(globals z);rewrite G;cbn[set_locals dec_clock globals].
split;[exists(Qad.Yac hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|unfold floor;lia]|rewrite !FLOOKUP_UPDATE;auto]. }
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP QnV Q0y.
Import SourceSemantics.
Import QwY.
Lemma YbJg width base k:YbJL width base k=base+YbJL width 0 k.
Proof. induction k;cbn[YbJL];lia. Qed.
Lemma YbJh width base j k:(j<=k)%nat ->YbJL width base j<=YbJL width base k.
Proof. intros H;induction H;[lia|cbn[YbJL];lia]. Qed.
Theorem YbJi width base buf floor:w2n(buf:word64)+base+YbJM width 0 16<=floor ->forall i,i<16 ->w2n buf+YbJM width base i+width i<=floor.
Proof.
intros Room i Small;replace(w2n buf+YbJM width base i+width i)with(w2n buf+YbJM width base(i+1))by(rewrite YbJN;lia).
unfold YbJM in*;rewrite YbJg.
assert(N.to_nat(i+1)<=N.to_nat 16)%nat by lia.
pose proof(YbJh width 0 _ _ H);lia.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import Q6R.
Import alignment.
Import Qa7r Qbw Q7Q QfW.
Theorem YbJj {F} (s t:state 64 F)payload ret:mapped s ->Ya s(strlit "payload")payload ->evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->exists entry fin:state 64 F,evaluate(YbEy,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ locals entry=locals s|+ (strlit "hl",ValWord(n2w(Ykz payload))) /\mapped entry/\ globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y3Z F(Yh guestFn_rlp_list_header_len)).
{ apply(YTs(arithmetic_function 4) (YtP 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbGz(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81 Q6R.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 QU Qa8b.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
Import Qa8h Qa8i Qa8j.
Theorem YbJk {F} (s t:state 64 F)frame node hp fp sp payload st pad child tag len value vlen vf ret:let width:=YbJK child tag len in let sz:=YbJM width 0 16 in mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "hl")(n2w(Ykz payload)) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->w2n payload=sz+Yn7 vlen vf ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJO frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(YbEy,s)=(Some(panSem.Return ret),t) ->let bytes:=Ykz payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Hl Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(YbJf s t hp fp sp payload st pad ret M P Ord StG Pg Hl Pay Size Run)as(entry&fin&Body&Out&Loc&Me&Ae&Work&Limit&Mem&Byte).
set(hw:=Ykz payload);set(offset:=YbJM width hw).
assert(E0:offset 0=hw)by reflexivity.
assert(E16:offset 16=hw+sz)by(unfold offset,sz,YbJM;apply YbJg).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "buf")hp/\Ya entry(strlit "hl")(n2w hw) /\Ya entry(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 6. }
destruct K as(N&K&B&H&PayE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(Yjt i)=eval s(Yjt i)).
{ intro;apply(YRB s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Ype entry value vlen vf)by(apply(Y3g s entry _ _ _ D Byte);[rewrite Mem;reflexivity|exact First]).
set(floor:=w2n hp+bytes).
assert(Layout:@YbJH F frame floor st pad node hp offset).
{ apply(YbJQ frame floor st pad node hp hw child tag len);try assumption.
- unfold floor;lia.
- apply YbJi;change(w2n hp+hw+sz<=floor);unfold floor,bytes,hw;lia. }
assert(OutSize:offset 16+Yn7 vlen vf=bytes)by(unfold bytes;rewrite E16;unfold hw;lia).
destruct(YbJe entry fin frame floor st pad node hp payload offset value vlen vf ret Layout E0 Me Ae Work ltac:(rewrite Mem;exact Own)N K B H PayE(eq_trans(Field 160)V)(eq_trans(Field 168)L)Fir ltac:(rewrite Mem;exact Sources)Outside ltac:(unfold bytes in*;lia)ltac:(rewrite<-N.add_assoc,OutSize;exact Limit)Len C8 C16 Body)as(-> &C&Sz&Fr).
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 QU.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
Import Qa8k Qa8l Qa7r.
Theorem YbJl {F} (s t:state 64 F)frame node hp fp sp payload st pad child tag len value vlen vf ret:let width:=YbJK child tag len in let sz:=YbJM width 0 16 in mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 3) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->w2n payload=sz+Yn7 vlen vf ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJO frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->let bytes:=Ykz payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(YbJj s t payload ret M Pay Run)as(entry&fin&Body&Out&Loc&Me&G&Mem&BE).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry(strlit "hl")(n2w(Ykz payload)) /\Ya entry(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct K as(N&KindE&H&PayE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(Yjt i)=eval s(Yjt i)).
{ intro;apply(YRB s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Ype entry value vlen vf)by(apply(Y3g s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
rewrite Out;apply(YbJk entry fin frame node hp fp sp payload st pad child tag len value vlen vf ret);try assumption;try solve[unfold YaH;rewrite G;exact P|rewrite G;assumption|rewrite Mem;assumption].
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QaO Qa7y Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QaP QnV Q0y Qa87 Qa82 QU.
Import SourceSemantics.
Import QwY Qgt Qa8e Qa87 Qsr Qo1.
Theorem YbJm {F} (s t:state 64 F)n value len first:code s=Yi ->Ya s YwL(n2w n) ->eval s YbEu=Some(ValWord value) ->eval s YbEt=Some(ValWord len) ->Ype s value len first ->evaluate(YbEv,s)=(None,t) ->Ya t YwL(n2w(n+Yn7 len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&A&L&Call&Update& ->).
cbn[extra.OPT_MMAP]in A;rewrite Ptr,Len in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_value_encoded_len,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt)))in L.
rewrite Code in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ D L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "p")value/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:YbH8 entry(strlit "p")len first).
{ unfold YbH8,Ype in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(YbHA entry z len first val Code(proj2 Keys)First Call)as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st)in Update end.
assert(K:Ya resumed YwL(n2w n) /\Ya resumed(strlit "vl2")(n2w(Yn7 len first))).
{ unfold resumed,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply Ycw;[discriminate|exact(YbEn _ _ _ _ _(proj1 K)(proj2 K)Update)].
Qed.
Theorem YbJn {F} (s t:state 64 F)frame node child tag len value vlen vf base:let width:=YbJK child tag len in YbJO frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s YwL(n2w base) ->eval s YbEu=Some(ValWord value) ->eval s YbEt=Some(ValWord vlen) ->Ype s value vlen vf ->evaluate(YP3,s)=(None,t) ->Ya t YwL(n2w(YbJM width base 16+Yn7 vlen vf)).
Proof.
intros width Reads Dom M Own Node P Ptr Len First E;destruct(YdV _ _ _ _ _ _ E)as(x&z& [= <-] &Body& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(Yqz _ _ _ _ Body)as(u&Loop&Last).
assert(K:Ya start(strlit "node")node/\Ya start(strlit "i")(n2w 0) /\Ya start YwL(n2w base)).
{ unfold start,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Id&Pay).
pose proof(YbJU start u frame node child tag len base 0 Reads Dom M Own ltac:(lia)Nd Id Pay Loop)as Sum.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbEl eq_refl start u None Loop Logic.I);exact Nd).
pose proof(f_equal fst(YbEw start u None(proj1 M)Loop))as Mem;change(memory u=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Loop)as(D&_&Endian&_).
assert(Fld:forall i,eval u(Yjt i)=eval s(Yjt i)).
{ intro;apply(YRB s u node _ Node Nu D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Ype u value vlen vf)by(apply(Y3g s u _ _ _ D Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact First]).
apply Ycw;[discriminate|exact(YbJm u z _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))Sum(eq_trans(Fld 160)Ptr)(eq_trans(Fld 168)Len)Fir Last)].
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qi2 Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 QU QaZ.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
Import Qa7r Qa8m Qa8K Qa8n QpA Qsr QfW Qo1.
Lemma YbJo {F} (s t:state 64 F):code s=Yi ->evaluate(YP3,s)=(None,t) ->Yx t=Yx s.
Proof.
intros C Run;destruct(YdV _ _ _ _ _ _ Run)as(x&z& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(Ya1 _ _ _ _ Body)as(u&Loop&V).
assert(Read:@Y3Z F YbEv)by(apply(YTs(arithmetic_function 6)(YtP 6));vm_compute;reflexivity).
exact(eq_trans(Read u z None(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)V)(YbEw entry u None C Loop)).
Qed.
Theorem YbJp {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJK child tag len in let sz:=YbJM width 0 16 in mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Yn7 vlen vf+9<dimword 64 ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJO frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->let count:=sz+Yn7 vlen vf in let bytes:=Ykz(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run count bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YzQ 2 YPk)(Seq(YzQ 3 YP3)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 2 YPk)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YwL(n2w 0)).
{ unfold entry,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YzQ evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 3 YP3)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YzQ evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YP3,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s entry node i Node Ne);reflexivity).
pose proof(YbJn entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbJo entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YP3 eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YP3 eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Ype mid value vlen vf)by(apply(Y3g s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YbJl mid last frame node hp fp sp(n2w count)st pad child tag len value vlen vf ret(YI _ _ _ _ Scan M)ltac:(unfold YaH;rewrite G;exact Ptrs)Ord ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg)Nm Km Measured ltac:(rewrite C;exact Small)C(eq_trans(Fm 160)V)(eq_trans(Fm 168)L)Fir ltac:(rewrite Mem;exact Sources)Outside ltac:(rewrite Mem;exact Own)Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Header)as Result.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import Q6G Q7F.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82.
Definition YbJq:=match YbHS with Seq _(If _ _ p)=>p|_=>panLang.Skip end.
Example actual_extension_ref:YbJq=DecCall(strlit "w3")One(strlit "node_write_ref") [Yjt 48;YbHL](YbHM(strlit "w3")).
Proof. reflexivity. Qed.
Theorem YbJr {F} (s t:state 64 F)child buf off:mapped s ->Ya s(strlit "buf")buf ->Ya s YKQ(n2w off) ->eval s(Yjt 48)=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->evaluate(YbJq,s)=(None,t) ->let width:=w2n(Y4e s child)in Ya t YKQ(n2w(off+width)) /\(Y7 s ->Y7 t) /\ forall frame,Yiy(cells frame)(Yn5(w2n buf+off)width) -> (YVu child(YbJ7 s child)(child_length s child) ->YbJ5 s child(child_length s child)frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O Child Room E width;rewrite actual_extension_ref in E.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yo;lia).
destruct(YbJ9 s t(strlit "w3") (Yjt 48)YbHL(YbHM(strlit "w3"))child(buf+n2w off)%w M Child(YbHO s buf off B O)ltac:(rewrite Pos;lia)E)as(mid&last&Update& -> &L&_&Safe&Keep).
assert(Keys:Ya mid YKQ(n2w off) /\Ya mid(strlit "w3")(n2w width)).
{ unfold Ya,width,YKQ;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
pose proof(offset_add mid last _ off width(proj1 Keys)(proj2 Keys)Update)as New.
destruct(YcZ _ _ _ _ Update)as(v&_& ->).
split;[apply Ycw;[discriminate|exact New]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81 Q7F.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 Q6G QU QaZ.
Import SourceSemantics.
Import Qa8c Qa8p Q8H.
Lemma YbJs {F} (s t:state 64 F)child len frame:globals t=globals s ->memaddrs t=memaddrs s ->YbJ5 s child len frame ->YbJ5 t child len frame.
Proof. intros G D;unfold YbJ5;rewrite G,D;auto. Qed.
Theorem YbJt {F} (s t:state 64 F)frame node buf off compact clen cf child tag len:mapped s ->Y7 s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "buf")buf ->Ya s YKQ(n2w off) ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ype s compact clen cf ->eval s(Yjt 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->let start:=w2n buf+off in let ks:=Yn7 clen cf in let rs:=w2n(Y14 child tag len)in start+ks+128<dimword 64 ->w2n clen+9<dimword 64 ->Y5O frame buf ->start+ks+rs<=w2n Yy ->(YVu child tag len ->YbJ5 s child len frame) ->holds frame(memory s) ->evaluate(YbHR,s)=(None,t) ->Ya t YKQ(n2w(off+ks+rs)) /\Y7 t/\holds frame(memory t).
Proof.
intros Map Arena Node Kind Buf Off Compact Length CFirst Ptr Saved start ks rs Room CS Away Fit Perm Own Run.
assert(KAt:w2n(buf+n2w off)%w=start)by(unfold start;apply Yo;lia).
destruct(YbHK s t(strlit "w")YbHL(Var Local(strlit "cbuf")) (Var Local(strlit "clen"))YbHS(buf+n2w off)%w compact clen cf Map(YbHO _ _ _ Buf Off)Compact Length CFirst ltac:(rewrite KAt;lia)CS Run)as(st&last&Tail& -> &G&L&Ms&Endian&Frame).
change(YdS s st(w2n(buf+n2w off)%w)ks)in Frame;rewrite KAt in Frame.
destruct(Ya1 _ _ _ _ Tail)as(mid&Adv&Choice).
assert(Old:Ya st YKQ(n2w off))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:Ya st(strlit "w")(n2w ks))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid(strlit "w")off ks Old Emit Adv)as New.
destruct(YcZ _ _ _ _ Adv)as(v&_& ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid)in*end.
assert(Keys:Ya current(strlit "k")(n2w 2) /\Ya current(strlit "buf")buf/\Ya current(strlit "node")node).
{ unfold current,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as(K&B&N).
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite K in Choice.
change(evaluate(YbJq,current)=(None,last))in Choice.
assert(D:memaddrs current=memaddrs s)by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Kept:holds frame(memory current)).
{ apply(holds_local frame(memory s)(memory current));[intros a Live;apply Frame;specialize(Away a Live);unfold start in*;lia|exact Own]. }
destruct(Saved _ Kept)as(ChildEq&Tag&Len).
assert(Field:eval current(Yjt 48)=eval s(Yjt 48))by(exact(YRB s current node 48 Node N D ChildEq)).
assert(Tg:YbJ7 current child=tag)by(unfold YbJ7;rewrite Tag;reflexivity).
assert(Ln:child_length current child=len)by(unfold child_length;rewrite Len;reflexivity).
assert(W:w2n(Y4e current child)=rs)by(unfold Y4e;rewrite Tg,Ln;reflexivity).
destruct(YbJr current last child buf(off+ks)Ms B New(eq_trans Field Ptr)ltac:(unfold start in Room;lia)Choice)as(Cursor&Safe&FrameEnd).
rewrite W in Cursor,FrameEnd;rewrite Tg,Ln in FrameEnd.
split;[apply Ycw;[discriminate|exact Cursor]|split].
- apply Safe;apply(YbJV s current(eq_sym G)Arena).
- apply FrameEnd;[intros a Live Over;specialize(Away a Live);unfold Yn5 in Over;unfold start in Fit;lia|intros Need;apply(YbJs s current _ _ _ G D(Perm Need))|exact Kept].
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import Q6R.
Import alignment.
Import QaP QnV Q0y Qas QU QaS.
Import SourceSemantics.
Import Qa8k Qa8i Qa7r.
Theorem YbJu {F} (s t:state 64 F)hp fp sp payload st pad ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 ->evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->let bytes:=Ykz payload+w2n payload in let floor:=w2n hp+bytes in exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\ memory t=memory fin/\locals entry=(locals s|+ (strlit "hl",ValWord(n2w(Ykz payload)))) |+ (strlit "buf",ValWord hp) /\ mapped entry/\Y7 entry/\YbJF entry floor st pad/\floor<=w2n Yy/\ memory entry=memory s/\be entry=be s.
Proof.
intros M P Ord St Pad Pay Small Run.
destruct(YbJj s t payload ret M Pay Run)as(u&last&Fill&Out&Loc&Mu&G&Mem&BE).
assert(K:Ya u(strlit "hl")(n2w(Ykz payload)) /\Ya u(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct(YbJf u last hp fp sp payload st pad ret Mu ltac:(unfold YaH;rewrite G;exact P)Ord ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad) (proj1 K)(proj2 K)Small Fill)as(entry&fin&Body&Out2&L&M2&A&W&Hi&Mem2&BE2).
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y QaS.
Import SourceSemantics.
Import Qa8c.
Theorem YbJv {F} (s:state 64 F)frame buf floor st pad child len:mapped s ->YbJF s floor st pad ->w2n buf<=floor ->Y5O frame buf ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) ->ordinaryDomain(child+n2w 16)%w ->w2n len+136<dimword 64 ->~cells frame(child+n2w 24)%w ->YbJ5 s child len frame.
Proof.
intros Map((hp&Hp&Above&High) &St&Pad)Buf Away Al Ap Rs Rp DS DP D Size Sep.
exists hp,st,pad;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:intros a Live Over;specialize(Away a Live);unfold Yn5 in Over;lia.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi2 Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81 Q6R.
Import alignment.
Import Qa85 Qa84 QaP QnV Q0y Qa8Y Qas Qa82 Q6G QU QaZ.
Import SourceSemantics.
Import Qa8c Q8H Qa8q.
Theorem YbJw {F} (s t:state 64 F)frame node buf payload compact clen cf child tag len ret:mapped s ->Y7 s ->holds frame(memory s) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(Ykz payload)) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ype s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n buf) ->eval s(Yjt 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y5O frame buf ->(YVu child tag len ->YbJ5 s child len frame) ->let hw:=Ykz payload in let ks:=Yn7 clen cf in let rs:=w2n(Y14 child tag len)in w2n buf+hw+ks+rs<=w2n Yy ->w2n clen+9<dimword 64 ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf/\memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+rs)) /\holds frame(memory t).
Proof.
intros Map Arena Own Node Kind Buf Hl Pay Comp Cl First Low Ptr Sources Outside Perm hw ks rs Fit Size C8 C16 E.
assert(R:w2n buf+hw+ks+128<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(YdE YbHW _ s t ret(fun a b v R=>YuF YbHW eq_refl a b(Some(panSem.Return v))R)E)as(u&Header&Rest).
destruct(YbHX s u buf payload(proj1 Map)Buf Pay ltac:(unfold hw in R;lia)Header)as(L&G&HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off&fin&Read&Body& ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as<-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;destruct(YdE p _ entry fin ret(fun a b v R=>YuF p eq_refl a b(Some(panSem.Return v))R)Body)as(mid&Choose&Publish)end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "buf")buf/\Ya entry YKQ(n2w hw) /\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya,YKQ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as(N&K&B&Off&C&Clen).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame(memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);unfold hw in Fit;lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header)as(D&_&Byte&_).
destruct(Sources _ Owned)as(Field&_).
assert(Fir:Ype entry compact clen cf).
{ destruct((n2w 0<+clen)%w)eqn:Pos;[|unfold Ype in*;rewrite Pos in*;exact First].
apply(Y3g s entry _ _ _ D Byte);[apply HF;left;apply Low;reflexivity|exact First]. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(YbHR,entry)=(None,mid))in Choose.
destruct(YbJt entry mid frame node buf hw compact clen cf child tag len(YI _ _ _ _ Header Map) (YbJV s entry(eq_sym G)Arena)N K B Off C Clen Fir(eq_trans(YRB s entry node 48 Node N D Field)Ptr)ltac:(intros m H;rewrite Field;exact(Sources m H))R Size Outside Fit ltac:(intros Need;exact(YbJs s entry _ _ _ G D(Perm Need)))Owned Choose)as(Written&_&Kept).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHR eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHR eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YbHV mid fin node buf _ ret NM BM Written Publish)as(-> &Buffer&Count&Cache).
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8r Qa8s Qa8t Qa7r.
Theorem YbJx {F} (s t:state 64 F)frame node hp fp sp st pad payload compact clen cf child tag len ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ype s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yjt 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y5O frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (YVu child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->w2n payload=Yn7 clen cf+w2n(Y14 child tag len) ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(YbGY,s)=(Some(panSem.Return ret),t) ->let bytes:=Ykz payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Kind Pay C Cl First Low Ptr Sources Out As Ap Rs Rp St Pad Digest Sum Size CS C8 C16 E bytes.
destruct(YbJu s t hp fp sp payload st pad ret M P Ord StG Pg Pay Size E)as(entry&fin&Body&MemOut&Loc&Me&A&Work&Limit&Mem&BE).
assert(K:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "buf")hp/\ Ya entry(strlit "hl")(n2w(Ykz payload)) /\Ya entry(strlit "payload")payload/\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as(N&KindE&B&H&PayE&Ce&ClE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:eval entry(Yjt 48)=eval s(Yjt 48))by(apply(YRB s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:Ype entry compact clen cf)by(apply(Y3g s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(Perm:YVu child tag len ->YbJ5 entry child len frame).
{ intro Need;destruct(Digest Need)as(Dom&Room&Sep);apply(YbJv entry frame hp(w2n hp+bytes)st pad child len);try assumption;lia. }
destruct(YbJw entry fin frame node hp payload compact clen cf child tag len ret Me A ltac:(rewrite Mem;exact Own)N KindE B H PayE Ce ClE Fir Low(eq_trans Field Ptr)ltac:(rewrite Mem;exact Sources)Out Perm ltac:(lia)CS C8 C16 Body)as(-> &Cache&Count&Keep).
assert(Eq:Ykz payload+Yn7 clen cf+w2n(Y14 child tag len)=bytes)by(unfold bytes;lia).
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QmY QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP Qbw QnV Q0y Qa8Z Qa82 QU.
Import SourceSemantics.
Import Qo1 QpA Qsr.
Theorem YbJy {F} (s t:state 64 F)n child:code s=Yi ->Ya s YwL(n2w n) ->eval s(Yjt 48)=Some(ValWord child) ->evaluate(YPk,s)=(None,t) ->Ya t YwL(n2w(n+w2n(Y4e s child))) /\Yx t=Yx s.
Proof.
intros C Len Child E;split.
- destruct(Yhl _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&A&L&Call&Run& ->).
change(extra.OPT_MMAP(eval s)[Yjt 48]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite Child in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_ref_len")=Some([(strlit "child",One)],(Yh guestFn_node_ref_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Yd8 _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Key& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st)in Call end.
pose proof(YbIR start z child(YbJ7 s child)(child_length s child)val C Key(YbJ8 _)(YbJ8 _)Call)as Ret.
change(val=ValWord(Y4e s child))in Ret;rewrite Ret in Run.
set(k:=w2n(Y4e s child));assert(W:n2w k=Y4e s child)by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(P:Ya entry YwL(n2w n) /\Ya entry(strlit "rl")(n2w k)).
{ unfold entry,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W;auto. }
apply Ycw;[discriminate|exact(YbEn entry u _ n k(proj1 P)(proj2 P)Run)].
- apply(YbDt(reader_env scan_readers)(YbDu scan_readers ltac:(vm_compute;reflexivity))YPk ltac:(vm_compute;reflexivity)s t None C E).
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qi2 Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa8Z Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa7r Qa8u Qa8v Qa8K QpA Qsr.
Theorem YbJz {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Yn7 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ype s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yjt 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y5O frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (YVu child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Yn7 clen cf+w2n(Y14 child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->let bytes:=Ykz(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp/\ memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n Yy/\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(Yn7 clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40(n2w(Yn7 clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YzQ 2 YPk)(Seq(YzQ 3 YP3)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 2 YPk)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Yn7 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YzQ evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YPk,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yjt 48)=eval s(Yjt 48))by(apply(YRB s entry node 48 Node Ne);reflexivity).
destruct(YbJy entry mid(Yn7 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y4e entry child=Y14 child tag len)by(unfold Y4e,YbJ7,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YPk=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YPk Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 3 YP3)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YzQ evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Field:eval mid(Yjt 48)=eval s(Yjt 48))by(apply(YRB s mid node _ Node Nm D0);rewrite Mem;reflexivity).
assert(Fir:Ype mid compact clen cf)by(apply(Y3g s mid _ _ _ D0 BE);[rewrite Mem;reflexivity|exact First]).
pose proof(YbJx mid last frame node hp fp sp st pad(n2w count)compact clen cf child tag len ret(YI _ _ _ _ Ext M)ltac:(unfold YaH;rewrite G;exact P)Ord ltac:(rewrite Mem;exact Own)ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg)Nm Km Measured(Keep _ _ Co eq_refl)(Keep _ _ Cl eq_refl)Fir Low(eq_trans Field Ptr)ltac:(rewrite Mem;exact Sources)Out As Ap Rs Rpad St Pad Digest C ltac:(rewrite C;exact Small)CS C8 C16 Header)as Result.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qa87 Qas Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8M Qa8L QnC Qrg Qa8w.
Definition YbK0(node child a:word64):=In a[(node+n2w 48)%w;child;(child+n2w 16)%w].
Definition YbK1(m:Yxe)(node child:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>YbK0 node child a \/w2n Yy<=w2n a;holds:=fun m'=>forall a,YbK0 node child a \/w2n Yy<=w2n a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition YbK2 {F} (s:state 64 F)fr node:=exists hp fp sp st pad compact clen cf child tag len,let frame:=YbK1(memory s)node child in YaH s hp fp sp/\YbA hp fp sp/\ FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ memory s node=panSem.Word(n2w 2) /\memory s(fr+n2w 40)%w=panSem.Word(n2w(Yn7 clen cf)) /\ memory s(fr+n2w 24)%w=panSem.Word compact/\memory s(fr+n2w 32)%w=panSem.Word clen/\ Ype s compact clen cf/\((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\ memory s(node+n2w 48)%w=panSem.Word child/\memaddrs s(node+n2w 48)%w/\ memory s child=panSem.Word tag/\memory s(child+n2w 16)%w=panSem.Word len/\ Y5O frame hp/\aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ Yiy(cells frame)(Yn5(w2n st)200) /\Yiy(cells frame)(Yn5(w2n pad)136) /\ (YVu child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) /\ Yn7 clen cf+w2n(Y14 child tag len)+9<dimword 64/\w2n clen+9<dimword 64/\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w.
Theorem YbK3 {F} (s t:state 64 F)sp fr rest node:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK2 s fr node ->evaluate(YzY,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK1(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbK0;cbn;auto. }
destruct(YbJz entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run)as(_&_&_&_&Saved).
intros a InA;apply Saved;right;pose proof(YbHy _ _ _ Links a InA);change(w2n Yy)with scratchStart;lia.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qf1 ProtectedGlobal.
Import Qsv.
Example begin_stores_global key:call_global_check key(preserves_key key 0)YbEo=true.
Proof. reflexivity. Qed.
Theorem YbK4 {F} (s t:state 64 F)ret:code s=Yi ->eval s YbEr=Some(ValWord(n2w 3)) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Code Tag E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
change(eval s YbEr=Some tag)in Read;rewrite Tag in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry(strlit "k")(n2w 3))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body eval]in Run;rewrite K in Run;change(evaluate(YbEo,entry)=(Some(panSem.Return ret),last))in Run|| (change(evaluate(panLang.Skip,entry))with(None,entry)in Run;change(evaluate(YbEo,entry)=(Some(panSem.Return ret),last))in Run).
change(globals last=globals entry);apply fmap_eq_flookup;intro key.
exact(YbP key _(YbL _ 0)YbEo(begin_stores_global key)entry last _ Code Run).
Qed.
Example begin_keeps_workspace key:In key(map strlit["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->call_global_check key(preserves_key key 16)(Yh guestFn__node_rlp_begin)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem YbK5 {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->forall key,In key(map strlit["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E key H;exact(YbP key _(YbL _ 16)_(begin_keeps_workspace key H)s t _ C E). Qed.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import Qaa QQ Qbq.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qsv Qa8F Qa8H QeT Qa8Y QnV QaP Qa8N Qa8x Qa8y Qoz.
Definition YbK6 {F} (s:state 64 F) (node hp st pad:word64):=exists child tag len,let frame:=YbK1(memory s)node child in memory s node=panSem.Word(n2w 2) /\w2n node+56<=w2n hp/\memory s(node+n2w 48)%w=panSem.Word child/\memaddrs s(node+n2w 48)%w/\ memory s child=panSem.Word tag/\memory s(child+n2w 16)%w=panSem.Word len/\ (forall a,YbK0 node child a ->w2n a+8<=w2n hp) /\ aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ Yiy(cells frame)(Yn5(w2n st)200) /\Yiy(cells frame)(Yn5(w2n pad)136) /\ (YVu child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) /\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w.
Lemma YbK7 child tag len:w2n(Y14 child tag len)<=33.
Proof.
unfold Y14,YbIO;destruct(bool_decide(child=n2w 0));[vm_compute;discriminate|].
destruct(bool_decide(tag=n2w 0));[reflexivity|];destruct((len<+n2w 32)%w)eqn:Small;[|reflexivity].
rewrite word_lo_w2n in Small;apply N.ltb_lt in Small;change(w2n len<32)in Small;lia.
Qed.
Theorem YbK8 {F} (s t:state 64 F)fr node hp fp sp st pad ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbEr=Some(ValWord(n2w 2)) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->YbK6 s node hp st pad ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbK2 t fr node.
Proof.
intros M P Ord StG Pg Fr Node Tag Low High(child&tag&len&Kind&Before&Ptr&Pd&ChildTag&Length&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16)Run.
destruct(YbHr s t fr node hp fp sp _ ret M P Ord Fr Node Tag(or_intror eq_refl)Run)as(next&Next&Adv&Fit).
assert(Base:w2n hp<=w2n Yy)by lia.
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp)by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n Yy ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;change(w2n Yy)with scratchStart in Lo;lia. }
destruct(YbHn s t fr node hp(n2w 2)0 ret M(proj1 P)Base Fr Node Tag(or_introl(conj eq_refl eq_refl)) (Apart(byte_align hp)ltac:(lia))Run)as(clen&cf&Buf&Cl&Pay&Clsize&CF&Keep);rewrite N.add_0_r in Pay.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a H;apply Keep;[left;exact H|apply Apart;lia]).
assert(Saved:forall a,YbK0 node child a ->memory t a=memory s a)by(intros a H;apply Old,Below;exact H).
assert(AT:Y7 t).
{ apply(YvQ walk_helpers YbGj(Yh guestFn__node_rlp_begin)ltac:(vm_compute;reflexivity)s t(Some(panSem.Return ret))M);[exists hp,fp,sp;auto|exact Run|exact Logic.I]. }
destruct AT as(h2&f2&s2&Pt&Ot);pose proof(proj1 Pt)as H;rewrite Next in H;injection H as<-.
pose proof(YbK5 s t ret(proj1 M)Run)as G;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
exists next,f2,s2,st,pad,hp,clen,cf,child,tag,len;split;[exact Pt|split;[exact Ot|split;[rewrite G by(cbn;auto);exact StG|split;[rewrite G by(cbn;auto);exact Pg|]]]].
split;[rewrite Old by lia;exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[lia|]]]]]].
split;[rewrite Saved by(unfold YbK0;cbn;auto);exact Ptr|split;[rewrite D;exact Pd|split;[rewrite Saved by(unfold YbK0;cbn;auto);exact ChildTag|split;[rewrite Saved by(unfold YbK0;cbn;auto);exact Length|]]]].
split;[intros a[Meta|Hi];[left;specialize(Below a Meta);lia|right;exact Hi]|].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(YbK7 child tag len);pose proof(YbI1 clen cf);change heapEnd with 33806089704 in Clsize.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qa87 Qas Qa82 QU.
Import SourceSemantics.
Import QwY Qa8f Qa8g Qa8o Qa8M Qa8L QnC Qrg.
Definition YbK9 {F} (s:state 64 F)fr node:=exists hp fp sp st pad child tag len value vlen vf,let frame:=YbJb(memory s)node child tag value vlen in YaH s hp fp sp/\YbA hp fp sp/\ FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ memory s node=panSem.Word(n2w 3) /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0) /\ YbJM(YbJK child tag len)0 16+Yn7 vlen vf+9<dimword 64/\ memory s(node+n2w 160)%w=panSem.Word value/\memory s(node+n2w 168)%w=panSem.Word vlen/\ memaddrs s(node+n2w 160)%w/\memaddrs s(node+n2w 168)%w/\Ype s value vlen vf/\ (forall a,YbJZ node child tag a \/YbJX node value vlen a ->w2n a+8<=w2n hp) /\ w2n vlen+9<dimword 64/\~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w/\ (forall i,i<16 ->ordinaryDomain(slot_address node i)) /\ (forall i,i<16 ->memory s(slot_address node i)=panSem.Word(child i) /\ (child i<>n2w 0 ->memory s(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->memory s(child i+n2w 16)%w=panSem.Word(len i)))) /\ aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ Yiy(cells frame)(Yn5(w2n st)200) /\Yiy(cells frame)(Yn5(w2n pad)136) /\ (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w).
Theorem YbKA {F} (s t:state 64 F)sp fr rest node:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK9 s fr node ->evaluate(YzY,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbJb(memory s)node child tag value vlen).
destruct(YbJp entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbJd _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbJc _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run)as(_&_&_&_&Saved).
intros a InA;apply Saved;right;right;pose proof(YbHy _ _ _ Links a InA);change(w2n Yy)with scratchStart;lia.
Qed.
End Qa90.
Module Qqd.
Import alist.
Import Base Classical.
Import words.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa8Z.
Import SourceSemantics.
Import QwY Qa8f Qa8g Qa90 Qa8z Qa8N.
Definition YkV(m:Yxe)node i:=theWord(m(slot_address node i)).
Definition tag_at(m:Yxe)node i:=theWord(m(YkV m node i)).
Definition length_at(m:Yxe)node i:=theWord(m(YkV m node i+n2w 16)%w).
Lemma YbKB child tag len k:YbJL(YbJK child tag len)0 k<=33*N.of_nat k.
Proof. induction k;[reflexivity|cbn[YbJL];rewrite Nat2N.inj_succ;assert(W:YbJK child tag len(N.of_nat k)<=33)by apply YbK7;lia]. Qed.
Lemma YbKC {F} (s:state 64 F)value vlen: ((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) ->exists vf,Ype s value vlen vf.
Proof.
intros D;unfold Ype;destruct((n2w 0<+vlen)%w)eqn:Pos;[|exists(n2w 0);reflexivity].
cbn[eval ValWord];unfold mem_load_byte;destruct(memory s(byte_align value));destruct(classical_dec _)as[Yes|No];[eexists;reflexivity|exfalso;apply No,D;reflexivity].
Qed.
Definition YbKD {F} (s:state 64 F) (node hp st pad:word64):=let m:=memory s in let child:=YkV m node in let tag:=tag_at m node in let len:=length_at m node in let value:=theWord(m(node+n2w 160)%w)in let vlen:=theWord(m(node+n2w 168)%w)in let frame:=YbJb m node child tag value vlen in m node=panSem.Word(n2w 3) /\memaddrs s(node+n2w 160)%w/\memaddrs s(node+n2w 168)%w/\ ((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) /\w2n vlen<=heapEnd/\ (forall a,YbJZ node child tag a \/YbJX node value vlen a ->w2n a+8<=w2n hp) /\ ~cells frame(node+n2w 8)%w/\~cells frame(node+n2w 16)%w/\ (forall i,i<16 ->ordinaryDomain(slot_address node i)) /\aligned 3 st/\aligned 3 pad/\w2n st+200<=dimword 64/\w2n pad+136<=dimword 64/\ Yiy(cells frame)(Yn5(w2n st)200) /\Yiy(cells frame)(Yn5(w2n pad)136) /\ (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w).
Theorem YbKE {F} (s:state 64 F)fr node hp fp sp st pad:YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->YbKD s node hp st pad ->YbK9 s fr node.
Proof.
intros P O Sg Pg Pay;unfold YbKD.
set(m:=memory s);set(child:=YkV m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind&DV&DL&D&Bound&Below&C8&C16&Table&As&Ap&Rs&Rp&St&Pad&Hash).
destruct(YbKC s value vlen D)as(vf&First).
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[exact Kind|split;[exact Pay|]]]]]].
pose proof(YbKB child tag len 16)as Ref;change(YbJM(YbJK child tag len)0 16<=528)in Ref.
pose proof(YbI1 vlen vf)as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64)with 18446744073709551616;lia|split;[apply YbJ8|split;[apply YbJ8|split;[exact DV|split;[exact DL|split;[exact First|split;[exact Below|]]]]]]].
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros;split;[apply YbJ8|intros;split;[apply YbJ8|intros;apply YbJ8]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qqd.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QaP QnV Q0y Qas Qa8Z Qa82.
Import SourceSemantics.
Import QwY Qa8f Qa8g Qa90 Qa8N Qqd.
Theorem YbKF {F} (s t:state 64 F)fr node hp fp sp st pad:YaH t hp fp sp ->YbA hp fp sp ->FLOOKUP(globals t)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals t)(strlit "keccak_pad")=Some(ValWord pad) ->memory t(fr+n2w 40)%w=panSem.Word(n2w 0) ->memory t node=memory s node ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbKD s node hp st pad ->YbK9 t fr node.
Proof.
intros P O Sg Pg Pay Node Dom BE Same;unfold YbKD.
set(m:=memory s);set(child:=YkV m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind&DV&DL&D&Bound&Below&C8&C16&Table&As&Ap&Rs&Rp&St&Pad&Hash).
destruct(YbKC s value vlen D)as(vf&First).
assert(Keep:forall a,YbJZ node child tag a \/YbJX node value vlen a ->memory t a=m a)by(intros a H;exact(Same a(Below a H))).
assert(V:memory t(node+n2w 160)%w=panSem.Word value).
{ rewrite Keep by(right;left;cbn;auto);apply YbJ8. }
assert(L:memory t(node+n2w 168)%w=panSem.Word vlen).
{ rewrite Keep by(right;left;cbn;auto);apply YbJ8. }
assert(Fir:Ype t value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Pos;[|unfold Ype in*;rewrite Pos in*;exact First].
apply(Y3g s t _ _ _ Dom BE);[apply Keep;right;right;auto|exact First]. }
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[rewrite Node;exact Kind|split;[exact Pay|]]]]]].
pose proof(YbKB child tag len 16)as Ref;change(YbJM(YbJK child tag len)0 16<=528)in Ref.
pose proof(YbI1 vlen vf)as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact V|split;[exact L|split;[rewrite Dom;exact DV|split;[rewrite Dom;exact DL|split;[exact Fir|split;[exact Below|]]]]]]].
split;[change(dimword 64)with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros i I;assert(K:forall a,a=slot_address node i \/child i<>n2w 0/\(a=child i \/tag i<>n2w 0/\a=(child i+n2w 16)%w) ->memory t a=m a).
{ intros;apply Keep;left;exists i;auto. }
split;[rewrite K by auto;apply YbJ8|intros N;split;[rewrite K by auto;apply YbJ8|intros Tg;rewrite K by auto 6;apply YbJ8]].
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP QnV Q0y Qas QU.
Import SourceSemantics.
Import Qa90 Qsv Qqd Qa91 Qa8y.
Theorem YbKG {F} (s t:state 64 F)fr node hp fp sp st pad ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "fr")fr ->eval s YbEr=Some(ValWord(n2w 3)) ->w2n node+8<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->YbKD s node hp st pad ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbK9 t fr node.
Proof.
intros M P Ord St Pad Fr Tag Head Low High Input Run;destruct(YbEs s t fr ret Fr Tag Run)as(Pay&Away).
pose proof(YbK4 s t ret(proj1 M)Tag Run)as G.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below;apply Away;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;destruct Ord as(_&Hi&_);lia. }
exact(YbKF s t fr node hp fp sp st pad ltac:(unfold YaH;rewrite G;exact P)Ord ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)Pay(Old node Head)D BE Old Input).
Qed.
End Qa92.
Module Qrm.
Import alist.
Import Base Classical.
Import words.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qa8M Qa8K Qa8N Qa87 Qsv Qk7 Qt1 Qa8z Qa92 Qqd Qa90 Qa8x.
Definition YJI {F} (s:state 64 F)fr node:=YbHz s fr node \/YbK2 s fr node \/YbK9 s fr node.
Definition Y4S {F} (s:state 64 F)node hp:=YbI8 s hp node \/exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\ (YbK6 s node hp st pad \/(w2n node+8<=w2n hp/\YbKD s node hp st pad)).
Theorem YbKH {F} (s t:state 64 F)fr node hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Y4S s node hp ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YJI t fr node.
Proof.
intros M P O Fr Node Low Room Input Run.
assert(Tag:forall kind,memory s node=panSem.Word kind ->eval s YbEr=Some(ValWord kind)).
{ intros kind H;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&_).
assert(V:v=ValWord kind)by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact H|exact Read]);exact(eq_trans Read(f_equal Some V)). }
destruct Input as[(value&vlen&vf&K&Before&Ptr&Len&Pd&Ld&First&Sep&Bound)|(st&pad&St&Pad& [Ext|[Below Branch]])].
- left;exact(YbI2 s t fr node hp fp sp value vlen vf ret M P O Fr Node(Tag _ K)K Before Low Room Ptr Len Pd Ld First Sep Bound Run).
- right;left;apply(YbK8 s t fr node hp fp sp st pad ret M P O St Pad Fr Node);try assumption.
apply Tag;destruct Ext as(child&tag&len&K&_);exact K.
- right;right;exact(YbKG s t fr node hp fp sp st pad ret M P O St Pad Fr(Tag _(proj1 Branch))Below Low Room Branch Run).
Qed.
Theorem YbKI {F} (s t:state 64 F)fr_expr node_expr fr node hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->eval s fr_expr=Some(ValWord fr) ->eval s node_expr=Some(ValWord node) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->Y4S s node hp ->evaluate(panLang.Call(Some(None,None))(strlit "_node_rlp_begin")[fr_expr;node_expr],s)=(None,t) ->YJI t fr node.
Proof.
intros M P O Fr Node Low Room Input E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&z&A&L&Run&_& ->).
cbn[extra.OPT_MMAP]in A;rewrite Fr,Node in A;injection A as<-.
rewrite(proj1 M)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbFZ L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
exact(YbKH entry z fr node hp fp sp ret M P O(proj1 Keys)(proj2 Keys)Low Room Input Run).
Qed.
End Qrm.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP QnV Q0y Qa8Y.
Import SourceSemantics.
Import Qa8g Qqd.
Record same_branch_slots(m m':Yxe)node:Prop:={
YbKJ:forall i,i<16 ->YkV m' node i=YkV m node i;same_tag:forall i,i<16 ->YkV m node i<>n2w 0 ->tag_at m' node i=tag_at m node i;YbKK:forall i,i<16 ->YkV m node i<>n2w 0 ->tag_at m node i<>n2w 0 ->length_at m' node i=length_at m node i }.
Lemma YbKL m m' node: (forall a,YbJZ node(YkV m node)(tag_at m node)a ->m' a=m a) ->same_branch_slots m m' node.
Proof.
intros Keep;assert(Ptr:forall i,i<16 ->YkV m' node i=YkV m node i).
{ intros i I;unfold YkV;rewrite Keep;[reflexivity|exists i;auto]. }
constructor;[exact Ptr| |].
- intros i I N;unfold tag_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 6].
- intros i I N T;unfold length_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 7].
Qed.
Lemma YbKM m m' node:same_branch_slots m m' node ->forall a,YbJZ node(YkV m' node)(tag_at m' node)a<->YbJZ node(YkV m node)(tag_at m node)a.
Proof.
intros[P T L]a;split;intros(i&I& [Slot|(N& [Self|(Tag&Cell)])]);exists i;split;try exact I;try(left;exact Slot).
- rewrite P in N,Self by exact I;auto.
- rewrite P in N,Cell by exact I;rewrite T in Tag by assumption;auto 6.
- rewrite P by exact I;auto.
- rewrite P by exact I;rewrite T by assumption;auto 6.
Qed.
Lemma YbKN m m' node i:same_branch_slots m m' node ->i<16 ->YVu(YkV m' node i)(tag_at m' node i)(length_at m' node i) ->YVu(YkV m node i)(tag_at m node i)(length_at m node i) /\length_at m' node i=length_at m node i.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import QaP QnV Q0y.
Import SourceSemantics.
Import Qa8f Qa8g Qqd Qa93.
Theorem YbKO {F} (s t:state 64 F)node hp next st pad:YbKD s node hp st pad ->memaddrs t=memaddrs s ->w2n hp<=w2n next ->memory t node=memory s node -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbKD t node next st pad.
Proof.
unfold YbKD;set(m:=memory s);set(other:=memory t).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros(Kind&DV&DL&D&Bound&Below&C8&C16&Table&As&Ap&Rs&Rp&St&Pad&Hash)Dom Rise Tag Same.
assert(Keep:forall a,YbJZ node(YkV m node)(tag_at m node)a \/YbJX node value vlen a ->other a=m a)by(intros a Src;apply Same,Below;exact Src).
assert(E160:other(node+n2w 160)%w=m(node+n2w 160)%w)by(apply Keep;right;left;cbn;auto).
assert(E168:other(node+n2w 168)%w=m(node+n2w 168)%w)by(apply Keep;right;left;cbn;auto).
rewrite E160,E168;fold value vlen;rewrite Dom;change(memory t node=memory s node)in Tag;change(other node=m node)in Tag;rewrite Tag.
assert(Slots:same_branch_slots m other node)by(apply YbKL;intros a H;apply Keep;auto).
assert(H:forall a,cells(YbJb other node(YkV other node)(tag_at other node)value vlen)a ->cells(YbJb m node(YkV m node)(tag_at m node)value vlen)a).
{ intros a[Meta|[V|High]];[left;exact(proj1(YbKM m other node Slots a)Meta)|right;auto|right;auto]. }
split;[exact Kind|split;[exact DV|split;[exact DL|split;[exact D|split;[exact Bound|split]]]]].
- intros a[Meta|V];[pose proof(Below a(or_introl(proj1(YbKM m other node Slots a)Meta)))|pose proof(Below a(or_intror V))];lia.
- split;[intros Live;apply C8,H,Live|split;[intros Live;apply C16,H,Live|split;[exact Table|]]].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[intros a A;apply St,H,A|split;[intros a A;apply Pad,H,A|]]]]]].
intros i I Need;destruct(YbKN m other node i Slots I Need)as(Old&L).
rewrite(YbKJ _ _ _ Slots i I),L;destruct(Hash i I Old)as(Ptr&Safe&Sep);split;[exact Ptr|split;[exact Safe|intros A;apply Sep,H,A]].
Qed.
End Qa94.
Module QuF.
Import alist.
Import Base Classical.
Import words.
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
Import QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qt1 Qa8z Qa8x Qrm Qa94.
Lemma YbKP {F} (s t:state 64 F)node hp st pad:YbK6 s node hp st pad ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbK6 t node hp st pad.
Proof.
intros(child&tag&len&K&Bounds&Ptr&Dom&Tag&Len&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16)D Same.
assert(Keep:forall a,YbK0 node child a ->memory t a=memory s a)by(intros a H;apply Same,Below;exact H).
exists child,tag,len;rewrite Same by lia;split;[exact K|split;[exact Bounds|]].
split;[rewrite Keep by(unfold YbK0;cbn;auto);exact Ptr|split;[rewrite D;exact Dom|split;[rewrite Keep by(unfold YbK0;cbn;auto);exact Tag|split;[rewrite Keep by(unfold YbK0;cbn;auto);exact Len|]]]].
exact(conj Below(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad(conj Digest(conj C8 C16))))))))).
Qed.
Theorem YbKQ {F} (s t:state 64 F)node hp:Y4S s node hp ->memaddrs t=memaddrs s ->be t=be s -> (forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y4S t node hp.
Proof.
intros[Leaf|(st&pad&S&P& [Ext|[Lo Br]])]D BE G Same.
- left;exact(YbI9 s t hp node D BE Same Leaf).
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|left;exact(YbKP s t node hp st pad Ext D Same)]].
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|right;split;[exact Lo|exact(YbKO s t node hp hp st pad Br D(N.le_refl _) (Same node Lo)Same)]]].
Qed.
End QuF.
