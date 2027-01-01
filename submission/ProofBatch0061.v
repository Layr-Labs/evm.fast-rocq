From Candidate Require Import ProofBatch0060 ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0047 ProofBatch0002 ProofBatch0012 ProofBatch0032 ProofBatch0039 ProofBatch0011 ProofBatch0004 ProofBatch0010 ProofBatch0031 ProofBatch0001 ProofBatch0040 ProofBatch0035 ProofBatch0042 ProofBatch0049 ProofBatch0044 ProofBatch0037 ProofBatch0023 ProofBatch0034 ProofBatch0036 ProofBatch0007 ProofBatch0014 ProofBatch0059 ProofBatch0006 ProofBatch0045 ProofBatch0026 ProofBatch0022 ProofBatch0018 ProofBatch0025 ProofBatch0024 ProofBatch0046 ProofBatch0038 ProofBatch0053 ProofBatch0055 ProofBatch0051 ProofBatch0020 ProofBatch0052 ProofBatch0054 ProofBatch0050 ProofBatch0028 ProofBatch0043 ProofBatch0009 ProofBatch0041 ProofBatch0008 ProofBatch0030 ProofBatch0033 ProofBatch0056 ProofBatch0057 ProofBatch0017 ProofBatch0048.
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
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qah5.
Import Qah0.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Q1M Q1N Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QaZ QagT QdH QagX.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qd0 QaN QaA.
Import ast.
Import Qae QagZ Qad QcB QaQ Qaga Qagb Qagc Qah3 Qah4 QagX Qah2.
Definition YdVA n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition YdVB g:=If g(YdVA 1)(YdVA 128).
Lemma YdVC {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->evaluate(YdVB g,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdVA n,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p)).
{ intros n E;destruct(Ya5 _ _ _ _ E)as(u&Put&SetW);destruct(Yc5 _ _ _ _ SetW)as(v& [= <-] & ->).
destruct(YG3(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L&G&W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn[YdVB evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma YdVD {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(YdVB guard)(Seq(YdSp "p" "p") (Seq(YQj(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(YdSp "p" "p")(YdV8 g yes no)))).
Theorem YdVE {F}(s t:state 64 F)buf hp st pad front guard g yes no ret:mapped s ->Yn s hp ->w2n buf<=w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->YdUu buf yes no ret/\ (forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n Yy+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(YdO(YdVB guard)_ _ _ _(fun a b w E=>YfU(YdVB guard)eq_refl a b _ E)Run)as(u&Status&Tail).
destruct(YaG(YdSp "p" "p")_ _ _ _ eq_refl Tail)as(v&Advance&Tail2).
destruct(YdVC s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdSq "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaG(YQj(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x&Word&Tail3).
destruct(YaG(YdSp "p" "p")_ _ _ _ eq_refl Tail3)as(y&Inc&Scope).
assert(Both:evaluate(Y24(loc "cumulative_gas"),v)=(None,y))by(exact(YdVD _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YI _ _ _ _ Status M).
destruct(YbEt v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybg(strlit "start")(Y24(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yn y hp)by(unfold Yn;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
destruct(YdV9 y t hp buf _ st pad front g yes no ret(YI _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qah5.
Module QXz.
Import Qah0.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qax Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qa1.
Import ast.
Import Qae QagZ QaSJ Qad QcB QaQ Qaga Qagb Qagc Qah3 Qah4 Qah2 Qah5 Qbf Qxe.
Definition YdVF:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition YdVG k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition YdVH:=panLang.RStruct[YdV0;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdVI:=panLang.RStruct[loc "start";loc "w"].
Theorem YdVJ {F}(s t:state 64 F)hp st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->YdUu hp YdVH YdVI ret/\ (forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&_&Look&Bound&Alloc& ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Bound M).
assert(Hb:Yn b hp)by(unfold Yn;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b YdVF=Some(ValWord w)).
{ destruct(Ybd _ _ _ _ _ _ _ _ Alloc)as(vs' &pc' &ls' &sh' &val' &mid' &last' &A&_).
change(OPT_MMAP(eval b)[YdVF]=Some vs')in A;cbn[OPT_MMAP]in A;destruct(eval b YdVF)as[x|]eqn:E;[|discriminate A].
destruct(YbDG b YdVF x eq_refl E)as(w& ->);exists w;reflexivity. }
destruct Size as(size&Sz).
destruct(YcdU b last(strlit "buf")YdVF _(w2n size)hp ret Mb Hb Fit(w2n_lt size)ltac:(rewrite n2w_w2n;exact Sz)Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&_&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start&z&Read&Run1& ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybj _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Read&Run2& ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybj _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w&z2&_&Fields& ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YdVG "succeeded")(YdVG "tx_type")YdVH YdVI,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(YdVE head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia)Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem YdVK {F}(s t:state 64 F)hp st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(YdVJ s t hp st pad front ret M H Fit S Run)).
Qed.
End QXz.
Module Qah6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qbe.
Import Qav Qdc ProtectedGlobal.
Import QXz QaQ.
Definition YdVL(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(YaD YdVL Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End Qah6.
Module Q7A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QAc Qa5 QhI QaM Qdx Qbe Qaf QY QcT Qh0 Qkx QaQ Qav.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition YdVM(p:prog 64):=match p with|Seq(Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global k;Const n]);_]_) =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16) |_=>false end.
Definition YdVN f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:forallb(Yrq YdVM YdVN)(functions guestAst)=true/\ forallb(YaD(Yiw YdVM(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YdVM query=true/\excludes_site(Yiw YdVM(fun _=>false))(fun _=>true)Yb9=true/\ YdVM Yb9=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdVO {F}(start caller en:state 64 F):code start=Yi ->reached QG.entry_call start Yee caller ->reached Yb9 caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YN _ _ C _ _ Root)as Cc.
destruct(Ygm YdVM(fun _=>false)YdVN Decl Parents Yb9 caller en query Cc Good Off At Mark)as(p&u&Visit&_& [Bad|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root(Y63 YKe Yee caller p u f args query ls rt Visit Here Enter)).
Qed.
End Q7A.
Module Qah7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaq QiB QG QU Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QCr QgV Q7A QaM.
Lemma YdVP {F}(s:state 64 F)args b ls rt dst:code s=Yi ->Ya s(strlit "a")dst ->YJ Yw0(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[YJ]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
End Qah7.
Module Qah8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbs QbN QbK Qdx Qaj Qaq.
Section LeafPrefix.
Variables(leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else if mark p&&leaf_mark p then true else match p with|Dec _ _ _ b=>leaf_prefix_check b|Seq a b=>leaf_prefix_check a&&leaf_prefix_check b&&(excludes_site mark allow b||Yfm leaf callee a) |If _ a b=>leaf_prefix_check a&&leaf_prefix_check b|DecCall _ _ f _ b=>allow f&&callee f&&leaf_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yez root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->YcR root start P p f args.
Hypothesis closed:forallb(YaD mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall(s u:state 64 F)q,~child_run p s q u.
Theorem YdVQ p:leaf_prefix_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR mark allow closed _ _ _ _ C Safe At);congruence];try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end; [apply andb_true_iff in Marked as(_&Childless);destruct(Ya3 _ _ _ _ At)as[(_& ->)|(x&u&Edge&_)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);try discriminate Check;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(YfE _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaR mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(YAr root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaR mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Paid) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaR mark allow closed _ _ _ _ Cu Off Tail);congruence.
+eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qah8.
Module QBN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QQ Qaj QaQ Qad QaK Qaa QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QdC Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qaj Qaq QbI Qkx Qak Qac QgG Qbe Qaf.
Import Qav QdC Qdc QdD ProtectedGlobal Qeq Qaen.
Import QGc QXz QSL Qag QcB Qan QVc QaQ Qagm Qah6 Qbf QzK Qago Qah8 QbK Qdx QaK Qam QgI QEY.
  Definition YdVR(p:prog 64):=match p with panLang.Store _(RField i(Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0||N.eqb i 1)|_=>false end.
Definition YdVS f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48] |_=>false end.
Definition YdVT p:=counter_store p||YdVR p||arithmetic_read_only Y18 p.
Definition YdVU f:=Y18 f||YWe f||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:forallb(YaD YdVR YdVS)(functions guestAst)=true/\ leaf_prefix_check YdVR YdVR YdVS YdVT YdVU Yb9=true/\ YdVR(panLang.Store(YTl false)(YZd false))=true/\ YdVR(panLang.Store(YTl true)(YZd true))=true/\ keeps_key(strlit "bo")Yoq Yb9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdVV p:counter_store p=true ->exists n o args,p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n[0;8;16;48].
Proof.
unfold counter_store;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n&In&Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:YdVL(Yh guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:YbjS(Yh guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdVW {G}(u:state 64 G)args ls rt err v:code u=Yi ->QJ.entry_call u(strlit "encode_receipt")args(Yh guestFn_encode_receipt)ls rt ->evaluate(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed&Roots).
assert(Member:YdUX(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(YeI _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(YdUG _ _ Closed(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))Cu Good err v E).
Qed.
Lemma YdVX {G}(s u:state 64 G)a e v:code s=Yi ->reached Yb9 s(panLang.Store a e)u ->YdVR(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn[YdVR]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(YdTu s u receipt_first _ _ v C At eq_refl V).
- exact(YdTu s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:YkB(YlB(w2n out+96))s.
Hypothesis Sponge:YdUb s out.
Hypothesis Front:w2n YG<=w2n bo.
Lemma YdVY p:counter_store p=true ->Yez Yb9 s field_word p.
Proof.
intros K u r v At Live W _.
destruct(YdVV p K)as(n&o0&l0& -> &In).
assert(Small:n<=48)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold field_word in*;rewrite<-Live.
pose proof(YdQ u(strlit "bo")bo n Name)as A;unfold YfP in A.
set(e:=Op o0 l0:exp 64)in*.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yyk u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbT _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
Qed.
Lemma YdVZ(x y:state 64 F):Yx y=Yx x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma YdVa a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out/\w2n YG<=w2n a.
Proof. intros ->;rewrite Yq by lia;lia. Qed.
Lemma YdVb p args:YJ p(strlit "lst_new")args ->YcR Yb9 s field_word p(strlit "lst_new")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb9 s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yqf _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re list_entry_marked)as(hp&Heap&Low&Limit).
unfold field_word in*;rewrite(YdJn en v hp r(bo+n2w 32)%w(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(YdVa _ eq_refl);lia)E).
exact Live.
Qed.
Lemma YdVc en:reached Yb9 s(Yh guestFn_encode_receipt)en ->FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge(strlit "keccak_st")ltac:(cbn;auto))as(_&Q&T)|destruct(fixed_receipt_sponge(strlit "keccak_pad")ltac:(cbn;auto))as(_&Q&T)];exact(proj2(Yaf _ _ T _ s _ en(proj1 M)Q Re)).
Qed.
Lemma YdVd en:reached Yb9 s(Yh guestFn_encode_receipt)en ->Yb5 s YcZ YcY YG ->Yb5 en YcZ YcY YG.
Proof.
intros Re(S&P&Rest);destruct(YdVc en Re)as(K1&K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma YdVe en:reached Yb9 s(Yh guestFn_encode_receipt)en ->exists hp,Yn en hp/\w2n out+96<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros Re;destruct(Yqf YdVL Yb9 s en(Yh guestFn_encode_receipt)_ receipt_encoder_observed(proj1 M)receipt_heap_track Floor Re encoder_entry_marked)as(hp&H&Low&Hi).
exists hp;auto.
Qed.
Lemma YdVf en v rv:reached Yb9 s(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(YdVe en Re)as(hp&H&Low&Hi).
pose proof(YdVd en Re(proj2 Sponge))as Actual.
destruct(YdVa _ eq_refl)as(Top&Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(YdVK en v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E(bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in*;rewrite Same;exact Live.
Qed.
Lemma YdVg p args:YJ p(strlit "encode_receipt")args ->YcR Yb9 s field_word p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb9 s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YdVf _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdVW u args ls rt err v Cu Enter E).
Qed.
Lemma YdVh p f args:YWe f=true ->YcR Yb9 s field_word p f args.
Proof.
intros Div;unfold YWe in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YN _ _(proj1 M)_ _ At)as Cu.
pose proof(YeI YdJh Y1r division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*.
unfold field_word in*;rewrite<-Live.
refine(Yh0 b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaR _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YdVi: (forall p args,YJ p(strlit "create_ether")args ->YcR Yb9 s field_word p(strlit "create_ether")args) -> (forall p,YdVR p=true ->Yez Yb9 s field_word p) ->forall high u,reached Yb9 s(panLang.Store(YTl high)(YZd high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed&Check&Low&High&_).
refine(YdVQ YdVR YdVR YdVS YdVT YdVU Yb9 s field_word YdVZ _ _ Closed _ Yb9 Check s _ u(proj1 M) (reached_root _ _)Init At _).
- intros p Leaf;unfold YdVT in Leaf;destruct(counter_store p)eqn:K;[exact(YdVY p K)|].
destruct(YdVR p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only Y18 p=true)in Leaf;cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(YdJ _ YdJg p Leaf w v r(YN _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(YdVZ w v Data Live).
- intros p f args Allow Here;unfold YdVU in Allow.
destruct(Y18 f)eqn:R.
{ intros w b ls rt r v Aw Live(vs&A&L&Tick)Ev Good.
pose proof(YN _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(YdJg f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(YdVZ _ v Data Live). }
destruct(YWe f)eqn:Dv;[exact(YdVh p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn[orb]in Allow;apply existsb_exists in Allow as(k&In&Ek);apply bool_decide_spec in Ek;subst f.
cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Create p args Here).
+exact(YdVb p args Here).
+exact(YdVg p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.
Definition YdVj:=forall a e w dst,reached Yb9 s(panLang.Store a e)w ->YdVR(panLang.Store a e)=true ->field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma YdVk:YdVj ->forall p,YdVR p=true ->Yez Yb9 s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in*;rewrite<-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;injection E as _<-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity].
destruct(YdVX s w e e0 val(proj1 M)At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbT _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem YdVl: (forall p args,YJ p(strlit "create_ether")args ->YcR Yb9 s field_word p(strlit "create_ether")args) ->YdVj ->forall high u,reached Yb9 s(panLang.Store(YTl high)(YZd high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(YdVi Create(YdVk Dest)). Qed.
End Field.
End QBN.
Module Qah9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ QiB Qbe QaQ QgV QaM QaMx.
Import ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ QiB QaQ Qdc QhI QaM Qdx Qbe.
Import alist.
Import option.
Import QT QaQ QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YdVm(frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a/\w2n a+8<=hi.
    End Qah9.
Module Qv0.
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
Import QT QN Qae Qad QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QG Qbd QaW QgG Qcc Qai Qar Qb9 QaXW Qad QQ Qac QbN QaI Qbs.
Local Opaque guestAst.
  Theorem YS9 {F} mark site(start en:state 64 F)lower: (forallb(cut_entry YiI mark YwV)(functions guestAst)=true/\ YfA YiI mark YwV QG.entry_call=true/\ YfA YiI mark YwV site=false/\ forallb(YaD mark Qdc.writer_family)(functions guestAst)=true/\ excludes_site mark Qdc.writer_family Yup=true/\ forallb(YaD mark YRp)(functions guestAst)=true/\excludes_site mark YRp Yq9=true/\ mark Yaq=false/\mark(Seq Yq9 Ytm)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo initial,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\ reached QG.entry_call start Yaq initial/\Yn initial bo/\reached Yaq initial site en.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
exists bo,s;split;[|exact(conj At(conj(proj1 Ps)Path))].
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq Yup(Seq Yq9 Ytm))s site en)in Path.
change(mark(Seq Yup(Seq Yq9 Ytm))=false)in NoInit.
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaR _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya3 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaR _ _ T _ _ _ _(YfE _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(Yup,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yq9,_)=(None,_) |- _=>pose proof(Ycpb _ _ bo(YfE _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yac bo(n2w 88)));lia)Run)as G end.
pose proof(YfE _ _ _ _(YfE _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
rewrite(proj2(Yaf _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qv0.
Module QahA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qbe QaE.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\w2n log+YP<=w2n out.
End QahA.
Module QahB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QQ QaQ QiF Qef Qae QJ Qaf QdC Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ Qaf QiB Qa6 Qae QG QY QQ Qbe QaQ QgV QaM QdC QaMx.
Import QbB Qag ProtectedGlobal QdD Qdc Qeq.
Import words alignment.
Import QT QN QJ Qae QG QiB QY QQ QaQ Qeq QdD Qdc QhI QaM Qdx QbB Qbd Qa6 QaW Qag Qbe Qaf.
Import alist.
Import option.
Import QT QaQ QQ Qaf QJ Qab QN Qae Qa6 Qb9 QY Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybk.
  Import SourceSemantics.
Import QcN QnI QEK Qa6 Qbd.
Theorem YdVn input ctxt s0 k s bo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yaq s ->Yn s bo ->exists bs,w2n bs+80<=w2n bo/\forall p u,reached Yaq s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(YcU8 input ctxt s0 k st D Reach)as(hp&Heap&Hi&bs&tab&Bs&Slot&Low&Gap&End&Rep).
assert(Floor:YkB(YlB(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(Yqf YiI Yev st s Yaq(w2n bs+80)output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&Ptr&Bound&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(Yaf _ _(proj1 QnI.block_pointer_after_init)_ _ _ _ C(proj2 QnI.block_pointer_after_init) (reached_trans _ _ _ _ _ _ Sub Path)))Bs).
Qed.
End QahB.
Module QXn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QQ QaQ QiF Qef Qae QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ QiB Qae QG QQ Qbe QaQ QgV QaM QaMx.
Import QbB ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ Qae QG QiB QQ QaQ Qdc QhI QaM Qdx QbB Qbd QaW Qbe.
Import alist.
Import option.
Import QT QaQ QQ QJ Qab QN Qae Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybk.
  Import SourceSemantics.
Import QEK Qbd QahB QMK QTl.
Theorem YdVo input ctxt s0 k s bo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yaq s ->Yn s bo ->Y2w start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcW1 input ctxt s0 k st Yaq s D Reach Sub)as(key&bs&Key&B&Low).
destruct(YdVn input ctxt s0 k s bo D M At H)as(bs' &Fit&Glob).
rewrite(Glob _ _(reached_root _ _))in B;injection B as<-.
intros other G;fold start in Key;rewrite Key in G;injection G as<-;lia.
Qed.
End QXn.
Module QXs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QXn QTl Qc0 QWo QQw QS9 QeS Qe0 QnG QII QJ Qaq SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Example receipt_tail_slots:forallb(fun k=>keeps_local k Yj8&&nobind k Yj8) [strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QagQ.
Theorem YdVp input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start -> (forall u w,reached QG.entry_call start YuL u ->Ya u(strlit "ntx")w ->exists n,n<=2^32/\n2w n=w) ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start YuL source/\reached QG.entry_call start Yj8 rows/\lreach Yj8 rows site caller/\ Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\ Y2w start tx/\Y2w start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yy/\Yn rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
destruct(YdSE _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u&At&To).
pose proof(reached_trans _ _ _ _ _ _ En At)as Pub.
destruct(Ycpd start u M B Sites Pub)as(bo&tx&w&rc& (init&Begin&BoHeap) &Tx&N&Bo&Dom&Slot&Gap&Fit&Hp&Cap).
pose proof(YdVo input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n&Bound& <-).
destruct(YmD _ _ _ _ _ _ _ _ To)as[(-> &_)|(body&ls&rt&val&z&Enter&Run&Sh&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs&Args&Look&Tick).
assert(Ret:rt=One)by exact(proj2(proj2(YdSa u _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Pub)Yey Look))).
assert(Edge:reached QG.entry_call start Yj8(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(YcpS u vs Args)as(arg&A& ->).
unfold Ya in A;rewrite N in A;injection A as<-.
destruct(Yo1 u _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Pub)Yey Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(Yd8 st z(YI0(n2w n))val(YN _ _(proj1 M)_ _ Pub)eq_refl Run)as(ptr&P0&Space&Limit& -> &Mem&G)end.
change(Yn u ptr)in P0;unfold Yn in Hp,P0;rewrite Hp in P0;injection P0 as<-.
specialize(Space Cap).
assert(Bytes:w2n(YI0(n2w n))=16*n+16).
{ unfold YI0,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in*end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(YjI key Yj8 rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(Yac rc(YI0(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold Ya;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QXs.
Module QahC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qagk QXs QTl QnG Qaq QJ SiteTracker QG Qah QQ Qb6 Qcy QU Qaw Qae QT QZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem YdVq input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start YuL source/\reached QG.entry_call start Yj8 rows/\lreach Yj8 rows site caller/\ Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\ Y2w start tx/\Y2w start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\ w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yy/\Yn rows top.
Proof.
intros D start Sites En Path Here.
refine(YdVp input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Pr Sv].
intros u w Pub N;destruct(YdTc start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdTe input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yl in Stored;rewrite Word in Stored;injection Stored as<-.
exists n;auto.
Qed.
Theorem YdVr input ctxt s0 k en site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->exists source rows tx rc n top,reached QG.entry_call start YuL source/\lreach Yj8 rows site caller/\ Ya caller(strlit "txs")tx/\Ya caller(strlit "rcs")rc/\Ya caller(strlit "ntx")(n2w n) /\ Y2w start tx/\Y2w start rc/\n<=2^32/\w2n tx+16*n+16<=w2n rc/\ w2n rc+16*n+16<=w2n top/\w2n top<=w2n Yy/\Yn rows top.
Proof.
intros D start Sites En Path Here.
destruct(YdVq input ctxt s0 k en site caller args D Sites En Path Here)as(u&rows&tx&rc&n&top&Pub&_&Rest&All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End QahC.
Module QWy.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qav QaW.
Import words.
Import QdC Qfm Qdc QbB Qbd QaW QgG Qcc Qai Qar Qad QQ Qeq QdD Qav QbN QaI Qbs QiZ Qf7 QCA Qgw Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition YdVs(receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition YdVt:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition YdVu receipt(p:prog 64):=match p with|DecCall k One f[Const w;Const n]_=>bool_decide(k=YdVs receipt) &&bool_decide(f=strlit "lst_new") &&bool_decide(w=n2w 8) &&bool_decide(n=n2w 16) |_=>false end.
Definition YdVv(p:prog 64):=match p with DecCall _ _ _ _ q=>YFd q|_=>false end.
Definition YdVw:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,forallb(cut_entry(YdVu receipt)Y5Q YwV)(functions guestAst)=true/\ YfA(YdVu receipt)Y5Q YwV QG.entry_call=true/\ YfA(YdVu receipt)Y5Q YwV Ybk=false/\ forallb YdVv(Ye1(YdVu receipt)QG.entry_call)=true/\ forallb(YaD Y5Q YdVw)(functions guestAst)=true/\ forallb(YaD(YdVu receipt)Ynx)(functions guestAst)=true/\ forallb(YaD(YdVu receipt)Ykd)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma YdVx receipt p:YdVu receipt p=true ->exists tail,p=DecCall(YdVs receipt)One(strlit "lst_new")YdVt tail.
Proof. destruct p;try discriminate;unfold YdVu;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K&N) &W) &Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition YdVy {F}(s:state 64 F):=set_locals((FEMPTY|+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma YdVz {F}(s:state 64 F)b ls rt:code s=Yi ->QJ.entry_call s(strlit "lst_new")YdVt b ls rt ->b=Yh guestFn_lst_new/\set_locals ls(dec_clock s)=YdVy s.
Proof.
intros C(vs&A&L&_);injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;split;reflexivity|discriminate L].
Qed.
Local Opaque guestAst Yi Ye1 Ybk.
Theorem YdW0 {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybk en ->lower<=clock en ->exists tail s ret l data hp,reached QG.entry_call start(DecCall(YdVs receipt)One(strlit "lst_new")YdVt tail)s/\ evaluate(Yh guestFn_lst_new,YdVy s)=(Some(panSem.Return(ValWord l)),ret) /\ Yn s l/\ reached QG.entry_call start tail(set_var(YdVs receipt)(ValWord l)(set_locals(locals s)ret)) /\ YeR ret l data 0 16/\ w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp/\ reached tail(set_var(YdVs receipt)(ValWord l)(set_locals(locals s)ret))Ybk en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed&Root&Bad&Tails&Ex&NoArena&NoInit).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(cmd&s&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(YdVx _ _ Mark)as(tail& ->).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
assert(A:YZ s).
{ eapply(Yld(YdVu receipt)start s _ lower);try eassumption;try reflexivity;try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(Yas _ _ _ _ Path);lia]. }
destruct A as(l&fp&sp&Ptr&Ord).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&caller&Edge&Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Ex _ _ _ _ _ _ C H(eq_refl:YdVw(strlit "lst_new")=true))as No end.
pose proof(YaR _ _ Ex _ _ _ _(YfE _ _ _ _ C Edge)No Rest)as X;destruct block_output_dominates_messages as(_&_&_&_&_&_&Yes);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdVz _ _ _ _ C H)as(Body&State);subst;rewrite State in*end.
match goal with Run:evaluate(Yh guestFn_lst_new,YdVy s)=(Some(panSem.Return ?rv),?ret) |- _=>destruct(YdJo(YdVy s)ret l rv C(proj1 Ptr)(proj1(proj2 Ord))Run)as(esz&cap&Esz&Cap&Next&Room& -> &Header&Words);change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;injection Esz as<-;injection Cap as<-;set(data:=Yac l(n2w 24))in*;set(next:=Yac data(n2w 128))in*;change(Yn ret next)in Next;change(w2n data+128<=w2n next<=w2n Yy)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in*end.
assert(Floor:YkB(YlB(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_&_&_&_&Writers&_&Yes).
destruct(Yqf _ _ _ _ _ _ Writers(YfE _ _ _ _ C Edge)Tails Floor Rest Yes)as(hp&Heap&Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End QWy.
Module QOn.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QG Qav QaW.
Import words.
Import Qfm Qdc QbB Qbd QaW QgG Qav QiZ Qf7.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QnG Qam.
Definition YdW1(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition YdW2:=Store(YfP(strlit "bo")32)(Var Local(strlit "rcs")).
Definition Y6X:=match Yj8 with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:forallb(cut_entry YdW1 Y5Q YwV)(functions guestAst)=true/\ YfA YdW1 Y5Q YwV QG.entry_call=true/\ YfA YdW1 Y5Q YwV Ybk=false/\ Ye1 YdW1 QG.entry_call=[YuL] /\ forallb(YaD YdW1 Ynx)(functions guestAst)=true/\ forallb(YaD YdW1 Ykd)(functions guestAst)=true/\ YFd Yj8=true/\ Yj8=Seq YdW2 Y6X.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QOn.
Module QahD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdC Qdc QOn QnG Qav SiteTracker Qaq QJ Qa5 Qae Qad QN.
Open Scope N_scope.
Local Definition YdW3(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaD YdW3 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdW4 {F}(rows caller:state 64 F)site args top:code caller=Yi ->lreach Yj8 rows site caller ->YJ site(strlit "build_mpt_indexed")args ->Yn rows top ->w2n top<=w2n Yy ->exists mark,Yn caller mark/\w2n top<=w2n mark<=w2n Yy.
Proof.
intros C Path Here Hp Fit.
assert(P:=Y8 _ _ _ _ Path).
assert(C0:code rows=Yi)by(rewrite<-(YlT _ _ _ _ P);exact C).
assert(On:YdW3 site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
refine(Yqf YdW3 Yj8 rows caller site(w2n top)outside_writers C0 ltac:(pose proof receipt_array_cuts;tauto)_ P On).
exists top;split;[exact Hp|lia].
Qed.
End QahD.
Module QahE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QahC QahD QTl Qafk QS9 Qis QfN Qae Qaf Qaq SiteTracker Qe0 QU QG Qb6 QJ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma YdW5 {A B}(f:A->option B)x y z a b vs:f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.
Definition YdW6 {F}(start:state 64 F):=forall en site caller key root arr n mark,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller -> ((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->YJ site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->Yn caller mark ->w2n arr+16*n<=w2n mark ->YoT caller arr mark n.
Definition YdW7 {F}(start:state 64 F):=forall en site caller args ls,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->Some args=List.nth_error Y5k 2 ->YdQR start(set_locals ls(dec_clock caller)).
Theorem YdW8 input ctxt s0 k en site caller args ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdW6 start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One -> (Some args=List.nth_error Y5k 0 \/Some args=List.nth_error Y5k 1) ->YdQR start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(YdVr input ctxt s0 k en site caller args D Sites En Path Here)as(source&rows&tx&rc&n&top&_&Tail&Tx&Rc&N&TxOrder&RcOrder&Bound&TxRoom&RcRoom&Fit&Hp).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=Yi)by exact(Ydb _ _ _ _(YN _ _ Cs _ _ En)Path).
destruct(YdW4 rows caller site args top C Tail Here Hp Fit)as(mark&Mark&High&Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->YdQR start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:Ya caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:Y2w start arr)by(destruct Ch as[(_&_& ->)|(_&_& ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_&_& ->)|(_&_& ->)];lia).
assert(V:YoT caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs&Args&Lookup&Tick).
destruct(YdW5(eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)_ _ _ Ar N Args)as(out&A).
destruct(Yo1 caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_& ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y7Q;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build(strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build(strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem YdW9 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdW6 start ->YdW7 start ->Y7y start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(YdW8 input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(YdW8 input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End QahE.
Module QahF.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagH QagJ QagR Qagg QahE QbY QS9 QTl QaQ Qae Qaf QN QT QJ SiteTracker Qaq Qad Qe0 QG Qb6 QQ Qaw Qah Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdWA input ctxt s0 k block s site caller args hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdW6 start ->reached QG.entry_call start Yjs block ->lreach Yjs block tx_root_allocation s ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 2 ->Yn s hp ->w2n hp<=w2n Yy -> (forall a,cells frame a ->w2n YG<=w2n a/\Y2w start a/\w2n a+8<=w2n hp) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdSM block s caller site args hp frame C Start Trail Here Which H0 Limit Held)as(b&top&AtB&R&Hb&Before&Cap&Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Call.
eapply(YdSc input ctxt s0 k u z x y(strlit key)dst mark frame D Sites Call).
- intros ls En;eapply(YdW8 input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front&Key&Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(YdTG start b caller site args top frame M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ AtB))R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front&_&Old);split;[exact Front|lia].
Qed.
End QahF.
Module QahG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QafC QafF QcT Qaf Qaq QG SiteTracker QJ Qav QN QT QeS.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:forallb(Yrq builder_shape builder_named)(functions guestAst)=true/\ forallb(YaD(Yiw builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qe0 QS9 QagH QbY.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdWB {F}(start s caller:state 64 F)site args:code start=Yi ->reached QG.entry_call start tx_root_allocation s ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 2 ->exists block,reached QG.entry_call start Yjs block/\lreach Yjs block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(YOu _ _ _ _ Path)as[Local|(p&initial&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Ygi _ _ _ _ _ _(YdSK _ _ _ _ _ _ Local Trail)Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Ygi _ _ _ _ _ _(YdSK _ _ _ _ _ _ Local Trail)Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdPG(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0060.QS9.lists_checked)in M.
destruct ProofBatch0060.QS9.declarations as(B&S);destruct ProofBatch0060.QS9.lists_checked as(_&BA&_).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=Yjs)by(unfold Yjs;congruence);subst pc;eauto.
Qed.
End QahG.
Module QahH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qaq QG QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import Qan Qad Qah Qaa Qafe Qb6 Qe0 QbY.
Import Qag7 Qafd QQ QU Qep QagB QagF QTl SiteTracker.
Import extra.
Lemma YdWC input ctxt s0 k en si0 pl0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->w2n YG<=w2n(pl0+n2w 56)%w/\ Y2w start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdRn input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&_&Keys).
assert(Cap64:w2n Yy+56<dimword 64)by(vm_compute;reflexivity).
unfold Y2w;rewrite Yq by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem YdWD input ctxt s0 k block site caller args pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl ->w2n YG<=w2n(pl+n2w 56)%w/\Y2w start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(YdRz input ctxt s0 k block site caller D Sites At(Y8 _ _ _ _ Path))as(rows&arr&n&hdr&mark&_&_&_&_&_&_&_&_&_&_&_&en&si&p&Header&Si&Obj&_&_&InSi&InObj&_).
pose proof(YdS9 block caller site args si p InSi InObj Path Here)as Pc.
unfold Ya in Pc;rewrite Pl in Pc;injection Pc as<-.
exact(YdWC input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import QaQ Qhu.
Lemma YdWE {F}(start:state 64 F)pl arr mark n:w2n YG<=w2n(pl+n2w 56)%w ->Y2w start(pl+n2w 56)%w ->w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->forall a,cells(YdSA pl arr mark n)a ->w2n YG<=w2n a/\ Y2w start a/\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a/\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j&J& [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
- unfold Ynm;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End QahH.
Module QrM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagH QaM SiteTracker Qe0 QeS Qaq QJ.
Open Scope N_scope.
Fixpoint first_mark_before_call(mark:prog 64->bool)name p:option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q=>first_mark_before_call mark name q|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q|Seq a b=>match allcalls name a with[]=>first_mark_before_call mark name b|_=>None end|_=>None end.
Lemma YsW {F} mark name p q(s u:state 64 F)target args:first_mark_before_call mark name p=Some q ->lreach p s target u ->YJ target name args ->exists mid,caller_path mark q mid p s/\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;try solve[injection Check as<-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
+pose proof(Ygi _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+destruct(IHp2 _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply Yxi;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
+destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma YAH {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply YdSK;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End QrM.
Module QahI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QagH QnG Qb8 QdC Qdc Qfm Qav QJ Qae Qad QN QaS.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:forallb(YaD(YvV(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:YFd YaM=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdWF {F}(s t:state 64 F)low:code s=Yi ->YaJ low(globals s) ->reached YaM s tx_root_allocation t ->exists hp,Yn t hp/\low<=w2n hp<=w2n Yy.
Proof.
intros C Floor Path;exact(Yqf(YvV(strlit "txroot"))YaM s t tx_root_allocation low txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End QahI.
Module QahJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaQ Qafq QY QJ Qaq SiteTracker QbY Qb6 QG QaS QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QdC Qdc QTP QS9 Qis Qaf QY Qe0 QT QagF QagG QTl QZ Qdd Qep QaQ.
Local Lemma YdWG {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.
Theorem YdWH input ctxt s0 k block site caller args ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 2 ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One -> (forall t bo pl arr n mark,reached Yjs block YaM t ->lreach YaM t site caller ->Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)Y0A=Some(ValWord arr) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals t) ->w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(YdSA pl arr mark n)mark ->holds(YdSA pl arr mark n)(memory t) ->holds(YdSA pl arr mark n)(memory caller)) ->YdQR start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(YdSB input ctxt s0 k block site caller args D Sites At Path Here)as(t&bo&pl&arr&n&mark&Reach&Tail&Pl&Ptr&Bound&Fits&Room&Gap&Order&Bo&Floor&Below&Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_&CountWord&Values).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=Yi)by exact(YN _ _ Cs _ _(reached_trans _ _ _ _ _ _ At Reach)).
pose proof(Y8 _ _ _ _ Tail)as Rest.
assert(On:ProofBatch0060.QagG.YdSC site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct ProofBatch0060.QagG.frontier_checks as[Outside Flow].
destruct(Yqf _ YaM t caller site(w2n bo+88)Outside Ct Flow Floor Rest On)as(top&Hp&High).
change(Some args=Some[Var Global Y0A;YjY(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs&A&Look&Tick).
destruct(YdWG _ _ _ _ _ A)as(value&Read).
destruct(YgT _ _ _ Read)as(w& ->).
destruct(YMg _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Pl in X;injection X as<-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold Yl in W;rewrite CountWord in W;injection W as<-.
destruct(ProofBatch0060.QagG.YdSD(eval caller) (Var Global Y0A) (YjY(strlit "pl")56) (Var Local(strlit "wroot"))_ _ _ Ptr Read A)as(out&Args).
destruct(Yo1 caller _ _ _ _ _ _ _ _ _(YN _ _ Ct _ _ Rest)builder_decl Enter Args)as(_& ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(YcgV caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End QahJ.
Module QU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaXr Qfc Qab QaQ Qqb QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdWI(p:prog 64):=match p with Assign Global _ _=>true|_=>YRz p end.
Lemma YdWJ {F} root(start:state 64 F)frame p:YdWI p=true ->YHg root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply YcrB];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as<- <-;exact Held.
Qed.
Fixpoint returning_memory_reader(depth:nat)f:bool:=if bool_decide(f=strlit "trap_with")then true else match depth with|O=>false|S d=>match FLOOKUP Yi f with|Some(_, (p,_))=>checked_frame_control YdWI(returning_memory_reader d)p|None=>false end end.
Lemma YdWK {F} root(start:state 64 F)frame depth:code start=Yi ->Yyp root start(fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YPi in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YRb _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YNH root start _ C YdWI(returning_memory_reader d)IH(YdWJ root start frame)b Safe s t _ R Run Logic.I).
Qed.
End QU8.
Module QahK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU8 Qfc QaM QJ QN Qab QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint prefix_frame_check(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=if mark p then true else match p with|Dec _ _ _ q=>prefix_frame_check mark allow q|Seq a b=>checked_frame_control YdWI allow a&&prefix_frame_check mark allow b|DecCall _ _ f _ q=>allow f&&prefix_frame_check mark allow q|_=>false end.
Definition YdWL:=List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition YdWM f:=existsb(fun k=>bool_decide(f=k))YdWL.
End QahK.
Module QahL.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahI Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qb6 Qcy Qcc QmJ QaS QaQ Qae Qdc Qav Qab Qaw Qah QiZ Qf7 Qar QdC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition YdWN(p:prog 64):=match p with|Seq(panLang.Call(Some(Some(Global,k),None))f[Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc") |_=>false end.
Local Example fresh_tx_exclusions:forallb(YaD YdWN Ynx)(functions guestAst)=true/\ forallb(YaD YdWN Ykd)(functions guestAst)=true/\ forallb(YaD YdWN Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdWO input ctxt s0 k b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YaM b ->YaJ low(globals b) ->reached YaM b(Yh guestFn_state_fresh_tx)s -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Sites))as(Prior&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct fresh_tx_exclusions as(A&I&W).
assert(Arenas:YZ s).
{ refine(Yld YdWN start s(Yh guestFn_state_fresh_tx)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp&fp&sp&Ptr&O).
destruct(Yqf YdWN YaM b s(Yh guestFn_state_fresh_tx)low W C QahI.beacon_tracks_floor Floor Site eq_refl)as(mark&Hp&Bound).
pose proof(proj1 Ptr)as H;change(Yn s hp)in H;unfold Yn in H;rewrite Hp in H;injection H as<-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(YbDu s t ret a(path_mapped _ _ _ _ M R)Run mark fp sp Ptr O ltac:(lia))as(next&_&_&_&Same);exact Same.
Qed.
End QahL.
Module QahM.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahK QN QT QJ SiteTracker QaQ Qdc Qab QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaM.
Definition YdWP f:=YdWM f&&negb(bool_decide(f=strlit "state_fresh_tx")).
End QahM.
Module QQV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU8 Qfc QaM QJ QN Qaf Qab QaQ QnG Qb8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint contextual_prefix_check(special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=if mark p then true else match p with|Dec _ _ _ q=>contextual_prefix_check special mark allow q|Seq a b=>checked_frame_control special allow a&&contextual_prefix_check special mark allow b|DecCall _ _ f _ q=>allow f&&contextual_prefix_check special mark allow q|_=>false end.
Theorem YdWQ {F} root(start:state 64 F)frame special mark allow q u p s:code start=Yi ->(forall p,special p=true ->YHg root start(fun st=>holds frame(memory st))p) ->Yyp root start(fun st=>holds frame(memory st))allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(YNH root start _ C special allow Calls Special a Head s mid None(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply reached_child;[exact At|eapply continuation_run;eassumption].
+pose proof H0 as(vs&Args&Look&Tick);rewrite(YN _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import QahM QlG.
Definition YdWR(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1) |_=>false end.
Lemma YdWS p:YdWR p=true ->p=YpM.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[YdWR];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition YdWT p:=YdWR p||YdWI p.
Definition YdWU f:=YdWP f&&negb(bool_decide(f=strlit "track_ancestor_access")).
Definition YdWV f:=YdWU f||bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check YdWT(YvV(strlit "txroot"))YdWV YaM=true.
Proof. vm_compute;reflexivity. Qed.
End QQV.
Module QahN.
Import QaSC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgP QJ Qaf QG Qg1 QT QN QU Qdf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZI.
Import SourceSemantics.
Import QaXJ Qae Qah QaZ3 Qaa QgP Qag Qafd Qafe Qep Qe0 Qafy Qac QQ.
Import extra.
Lemma YdWW input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->Ya h(strlit "si")si ->memory h si=Word pl ->exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycoe input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycwc input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &Bs&Before).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qaz.
Theorem YdWX input ctxt s0 k en fin ret rows si0 pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->reached YgG en YOs rows ->FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs/\w2n bs+80<=w2n arr0/\w2n(YE bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdWW input ctxt s0 k h si pl D To Si Obj)as(bs&Block&RecordLow).
destruct(YdRQ true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&arr&R&W&Hd&Up&_).
rewrite Array in W;injection W as<-.
destruct Table as(bs1&tab&B&_&_&Gap&Fit&_);rewrite Block in B;injection B as<-.
destruct(Ycx7 input ctxt s0 k h D To)as(bs2&hp&Name&Heap&KeyEnd&_).
rewrite Block in Name;injection Name as<-.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists bs;split;[|rewrite Yq by(pose proof(w2n_lt bs);lia);lia].
rewrite(Yao _ _(proj1 QgP.block_pointer_after_init)(YgG,_) (proj1 Me)eq_refl _ _ Run);exact Block.
Qed.
End QahN.
Module QahO.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qaq QbY QaX Qafr Qag0 QG Qb6 Qaf Qhp QY Qah Qafq.
Import SourceSemantics.
Import Qag6 Qag7 Qag8 Qag9 QagA QagF QahN Qag QgP QaM Qaz.
Theorem YdWY input ctxt s0 k block site caller args pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl0 ->FLOOKUP(globals caller)Y0A=Some(ValWord arr0) ->exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs/\ w2n bs+80<=w2n arr0/\w2n(YE bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(Y8 _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdRw start block M At)as(before&A&Edge).
destruct(YdRq start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdRU input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)Y0A=FLOOKUP(globals rows)Y0A)by(exact(YdRG en rows caller h fin ret site(YN _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdRm input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdRo input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdRm input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdRv _ resumed before(YN _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdRr before block si(YN _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdS9 block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold Ya in L,Local;rewrite L in Local;injection Local as<-.
rewrite Ptr,Addr in Published;injection Published as<-.
destruct(YdWX input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs&Record&Before&After).
exists bs;split;[|exact(conj Before After)].
destruct(Yaf _ _(proj1 QgP.block_pointer_after_init)constructor_tail resumed _ before(YN _ _(proj1 M)_ _ Resume)eq_refl To)as(_&Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End QahO.
Module QahP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaQ Qafq QY QJ Qaq SiteTracker QbY Qb6 QG QaS QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc QS9 Qaf QY Qe0 QT QagF QaQ QahF QahG QahH QrM QaM QnG QagH QahI QahJ QahE Qafk.
Definition YdWZ {F}(start:state 64 F):=forall block t s site caller args bo pl arr n mark,reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->reached Yjs block YaM t ->caller_path(YvV(strlit "txroot"))tx_root_allocation s YaM t ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 2 ->Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)Y0A=Some(ValWord arr) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals t) ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(YdSA pl arr mark n)mark ->holds(YdSA pl arr mark n)(memory t) ->holds(YdSA pl arr mark n)(memory s).
Theorem YdWa input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdW6 start ->YdWZ start ->Y7y start.
Proof.
intros D start Sites Values Prefix.
apply(YdW9 input ctxt s0 k D Sites Values).
intros block site caller args ls At Path Here Enter Which.
apply(YdWH input ctxt s0 k block site caller args ls D Sites At Path Here Which Enter).
intros t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held.
destruct(YsW(YvV(strlit "txroot"))(strlit "build_mpt_indexed")YaM tx_root_allocation t caller site args eq_refl Tail Here)as(s&Cut&Rest).
pose proof(Y8 _ _ _ _(YAH _ _ _ _ _ Cut))as Step.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as AtT;pose proof(reached_trans _ _ _ _ _ _ AtT Step)as AtS.
destruct(YdWB start s caller site args Cs AtS Rest Here Which)as(owner&Owner&Local).
destruct(YdWF t s(w2n bo+88) (YN _ _ Cs _ _ AtT)Floor Step)as(hp&H&Low&Cap).
pose proof(Prefix block t s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held)as F0.
destruct(YdWD input ctxt s0 k block site caller args pl D Sites At Path Here Pl)as(Front&Key).
apply(YdWA input ctxt s0 k owner s site caller args hp(YdSA pl arr mark n)D Sites Values Owner Local Rest Here Which H Cap);[|exact F0].
intros a Cell;destruct(YdWE start pl arr mark n Front Key Fits Room a Cell)as(F&K&Old).
split;[exact F|split;[exact K|lia]].
Qed.
End QahP.
Module QahQ.
Import alist.
Import Base Classical.
Import words.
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
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX.
Import Q1G QaQ QaXa Qo0.
Theorem YdWb {F}(s t:state 64 F)tx hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(YCk,s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YCk in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBy _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YI _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCn bound last _ _ _ _ Mb Pm O Tb Fit Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(Ycpv bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
End QahQ.
Module QahR.
Import alist.
Import Base Classical.
Import words.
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
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX.
Import Qa7X Qa7Z Q1G QaQ Q0P QaXa QahQ QaXd QaN.
Lemma YdWc {F}(s t:state 64 F)key(tag:word 64)body:evaluate(If(Cmp asm.Equal(Var Local key)(Const tag))body Skip,s)=(None,t) ->Ya s key tag \/t=s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)key)as[[[w]| |]|]eqn:K;try discriminate E.
destruct(classical_dec(w=tag))as[->|Diff];[left;exact K|right].
cbn[ValWord asm.word_cmp]in E;destruct(bool_decide(w=tag))eqn:Eq in E;[apply bool_decide_spec in Eq;contradiction|].
change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
Lemma YdWd {F}(s t:state 64 F)auth tx a hp fp sp:mapped s ->Ya s(strlit "tx")tx ->YaH s hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate((if auth:bool then YZz else YRk),s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,i<400 ->a<>(tx+n2w i)%w)by(intros;apply Ycpu;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
destruct auth.
- destruct(YdWc s t(strlit "t")(n2w 4)YbCH Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YbD5 s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(YdWc s t(strlit "t")(n2w 3)(match YRk with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(Ycq6 s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YdWe {F}(s t:state 64 F)tx hp fp sp a rv:mapped s ->Ya s(strlit "tx")tx ->YaH s hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(Seq YCk after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaG YCk after_access s t rv eq_refl Run)as(u&Acc&Rest).
destruct(YdWb s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1&P1&O1&G1&E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YCk eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YI _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaG YRk(Seq YZz YbCK)u t rv eq_refl Rest)as(v&Blob&R2).
destruct(YdWd u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2&P2&O2&G2&E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YRk eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YI _ u v _ Blob Mu)as Mv.
destruct(YaG YZz YbCK v t rv eq_refl R2)as(z&Auth&Sign).
destruct(YdWd v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3&P3&O3&G3&E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YZz eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(YbCe z t tx rv a ltac:(intros;apply Ycpu;[pose proof(w2n_lt hp);lia|exact Low|lia]) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_&E4).
now rewrite E4,E3,E2,E1.
Qed.
End QahR.
Module QahS.
Import alist.
Import Base Classical.
Import words.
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
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaB QQ QfX Qaj Qdb Qbb.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QgI Qiw Qf0 Qar Q5z QtU QbX Qa7X Q1G QA7 Qbl QlY QaXg QahR QcA.
Import alignment.
Lemma YdWf {F} mark target(u s:state 64 F)p tx hp fp sp a:caller_path mark target u p s -> @YcqC F(before_mark mark p) ->mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx Al Fit Low;destruct(YfS _ _ _ _ _ Path)as(z&Run&Same).
rewrite<-(f_equal fst Same:memory z=memory u);exact(proj2(Check _ _ _ _ _ _ M P O Tx Al Fit Run)a Low).
Qed.
Example decoder_before_alloc_check:YmY no_reads(before_mark(YfK "tx")YxM)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdWg {F}(s t:state 64 F)base frame scratch cell rv:mapped s ->YaH s base frame scratch ->YbD base frame scratch ->w2n cell+8<=w2n base ->evaluate(YxM,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M Pin Oin Low E;assert(Arenas:YZ s)by(exists base,frame,scratch;auto);destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(Yhh _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(YsJ _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbH _ _ _ _ R1);apply M]).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAE _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&CleanAlloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhh _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbH _ _ _ _ Rb);apply M]).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDb _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBo(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2&CleanSlice&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(Yhh _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbDb _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yac h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
destruct(YaG YCk after_access pre last rv eq_refl End)as(post&Arm&Rest).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(YsJ _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(YsJ _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
  destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct(YfS _ _ _ _ _ Path1)as(zero&Run0&Same0).
pose proof(YgH _(@Yh3 F)_ decoder_before_alloc_check _ _ _(proj1 M)Run0)as SameStart.
pose proof(eq_trans(eq_sym Same0)SameStart)as PreAlloc.
assert(Base:tx=base)by(pose proof(proj1 P)as H;rewrite(f_equal snd PreAlloc:globals a=globals s)in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;pose proof(proj1 Pin)as J;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in J;rewrite J in H;injection H;auto).
assert(LowTx:w2n cell+8<=w2n tx)by(now rewrite Base).
assert(Al:aligned 3 tx)by(unfold YbD in O;tauto).
assert(Bound:w2n tx+400<=w2n h)by(change(w2n(n2w 400:word 64))with 400 in Room;rewrite Hh;exact Room).
assert(T2:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
change(w2n(n2w 400:word 64))with 400 in Room.
pose proof(YdWf _ _ _ _ _ _ _ _ _ cell Path2(@YcqF F)M1 P1 O1 T1 Al Room LowTx)as Header.
pose proof(YdWf _ _ _ _ _ _ _ _ _ cell Path3(@YcqM F)M2 P2 O2 T2 Al ltac:(eapply N.le_trans;[exact Bound|];eapply N.le_trans;[|exact SliceRoom];lia)LowTx)as Fields.
pose proof(YdWe _ _ _ _ _ _ cell _ Mp Tp P3 O3 Before LowTx End)as Suffix.
rewrite(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last),Suffix,Fields.
change(memory mid cell=memory s cell).
rewrite(proj2(proj2 CleanSlice)cell ltac:(lia));change(memory b cell=memory s cell);rewrite Header.
change(memory allocated cell=memory s cell);rewrite CleanAlloc;exact(f_equal(fun g=>fst g cell)PreAlloc).
Qed.
Theorem YdWh {F}(s t:state 64 F)hp fp sp a rv:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n a+8<=w2n hp ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M P O Low Run.
destruct(YbDc s t rv M Run)as(en&last&Body&Me&Enter&Exit).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite(f_equal snd Enter:globals en=globals s);exact P).
rewrite(f_equal fst Exit:memory t=memory last),(YdWg en last hp fp sp a rv Me Pe O Low Body).
exact(f_equal(fun g=>fst g a)Enter).
Qed.
End QahS.
Module QahT.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahI Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qb6 Qcy Qcc QaS QaQ Qae Qdc Qfm Qav Qab Qaw Qah QiZ Qf7 Qar QdC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahS.
Local Definition YdWi(p:prog 64):=match p with|Dec tx _(Const _) (Dec rc _(Const _)_)=>bool_decide(tx=strlit "tx" /\rc=strlit "rc") |_=>false end.
Local Example tx_decode_exclusions:forallb(YaD YdWi Ynx)(functions guestAst)=true/\ forallb(YaD YdWi Ykd)(functions guestAst)=true/\ forallb(YaD YdWi Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdWj input ctxt s0 k root b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YFd root=true ->Yhl start ->reached QG.entry_call start root b ->YaJ low(globals b) ->reached root b(Yh guestFn_decode_transaction)s -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yh guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Tracks Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa _ M Base(Yfb _(proj1 M)Sites))as(Prior&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct tx_decode_exclusions as(A&I&W).
assert(Arenas:YZ s).
{ refine(Yld YdWi start s(Yh guestFn_decode_transaction)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp&fp&sp&Ptr&O).
destruct(Yqf YdWi root b s(Yh guestFn_decode_transaction)low W C Tracks Floor Site eq_refl)as(mark&Hp&Bound).
pose proof(proj1 Ptr)as H;change(Yn s hp)in H;unfold Yn in H;rewrite Hp in H;injection H as<-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
exact(YdWh s t mark fp sp a ret(path_mapped _ _ _ _ M R)Ptr O ltac:(lia)Run).
Qed.
Theorem YdWk input ctxt s0 k b s t low frame ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YaM b ->YaJ low(globals b) ->reached YaM b(Yh guestFn_decode_transaction)s -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(Yh guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start;exact(YdWj input ctxt s0 k YaM b s t low frame ret D QahI.beacon_tracks_floor).
Qed.
End QahT.
Module QahU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QJ SiteTracker QbY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc Qe0 QT QaQ QaM QQV QahO.
Definition YdWl f:=YdWU f&&negb(bool_decide(f=strlit "decode_transaction")).
End QahU.
Module QWg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY QaP QT.
Open Scope N_scope.
Import QJ QfN.
Definition YQM {F}(s:state 64 F)tx rc mark i:=YoT s tx mark i/\YoT s rc mark i.
End QWg.
Module QahV.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaX.
Import QtU ProtectedGlobal.
Import QbY.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QahV.
Module QahW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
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
Import QaM Qwt Qav QbH Qlc Qaq Qce.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qce Qaq QbH Qav Qe3.
Import alignment.
Import QaS Qqp QdD Qfd.
Import Qdc Qlc QbY.
Theorem YdWm {F}(s t:state 64 F)low:let p:=QbY.YdC in code s=Yi ->YaJ low(globals s) ->evaluate(p,s)=(None,t) ->YaJ low(globals t).
Proof.
intros p C Init E.
assert(Marks:check_marks[]p=true)by reflexivity.
assert(Pure:Yg8 p=true)by reflexivity.
assert(No:excludes_site Ynb Yno p=true)by reflexivity.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE p s low 0).
{ apply(YbeH p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA p s lower(YlB low)C(Y33 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybe7 p s 0(YlB low)C(Y33 p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Lemma YdWn {F}(s t:state 64 F)ds js low:block_transactions s t ds js ->code s=Yi ->YaJ low(globals s) ->YaJ low(globals t).
Proof.
intros Trace;induction Trace;intros C Floor;[exact Floor|].
apply IHTrace;[change(code u=Yi);rewrite(evaluate_code_invariant _ _ _ _ H0);exact C|].
exact(YdWm(dec_clock s)u low C Floor H0).
Qed.
End QahW.
Module QahX.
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
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QaO.
Import asm.
Import Qam QaK Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt QG Qlc QiZ QCF Quj QAR QaI.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qae Qb9 QnG QbY QaXW Qac QaX QbN QII QaK QaO QU Qam Qa4 QZ Qda Qiw QQw.
Theorem YdWo {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YuL u ->lower<=clock u ->exists bo array n top,Ya u(strlit "ntx")n/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ memaddrs u(bo+n2w 24)%w/\Yl u bo 24=panSem.Word array/\ w2n bo+88<=w2n array/\w2n array+w2n(YI0 n)<=w2n top/\Yn u top/\w2n top<=w2n Yy/\array=Yac bo(n2w 88).
Proof.
intros M B Stand Pair Site Time.
destruct(YeX _ _ _ _ start u block_array_path(proj1 M)Site)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
assert(PriorTime:lower<=clock s).
{ pose proof(YBG _ _ _ _ Ea)as A;pose proof(YBG _ _ _ _ Eb)as B1;pose proof(YBG _ _ _ _ Ec)as C1;pose proof(YBG _ _ _ _ Ed)as D1;lia. }
assert(Arenas:YZ s).
{ refine(Yld YiI start s Yaq lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin PriorTime).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(Yup,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yq9,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(G:globals b=globals a)by(apply(Ycpb a b bo(proj1(YI _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yac bo(n2w 88)));lia|exact Clear]).
set(array:=Yac bo(n2w 88))in*.
assert(Pb:YaH b array fp sp)by(unfold YaH;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Clear(YI _ _ _ _ Alloc Ms))).
destruct(Ymq[seq_second]Ycpc _ _ _ _ _ YuL b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(YcpS b vs Args)as(n&Ntx& ->);set(top:=Yac array(YI0 n)).
rewrite(proj1 Mb)in L;destruct(YAE _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa4.YbM(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(YcpR,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbT bound d _(loc "txs")_ array(YdQ bound _ _ 24 Gb)V Wrote)as(D&Value&_).
destruct(Ybr _ _ _ _ Wrote)as(Ld&Gd).
exists bo,array,n,top;split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yn;rewrite Gd;exact(proj1 Pm)|split;[exact(proj1(proj2 Om))|reflexivity]]]]]]].
Qed.
End QahX.
Module QahY.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qav QaW.
Import words.
Import Qdc QbB Qb9 Qbd QaW QgG Qai Qad QQ Qav QaI Qbs QiZ QCA Qgw Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QWy QZ Qaa Qag QaO QaK Qam Qbg.
Definition YdWp(receipt:bool):N:=if receipt then 72 else 40.
Definition YdWq receipt:=Store(YfP(strlit "bo")(YdWp receipt))(Var Local(YdVs receipt)).
Definition YdWr(p:prog 64):=match p with DecCall _ _ _ _(Seq w _) =>Some w|_=>None end.
Example vector_publication_syntax:forall receipt,map YdWr(Ye1(YdVu receipt)QG.entry_call)=[Some(YdWq receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,let mark:=YdVu receipt in let site:=DecCall(YdVs receipt)One(strlit "lst_new")YdVt tail in forallb(cut_entry YiI mark YwV)(functions guestAst)=true/\ YfA YiI mark YwV QG.entry_call=true/\ YfA YiI mark YwV site=false/\ forallb(YaD mark Qdc.writer_family)(functions guestAst)=true/\ excludes_site mark Qdc.writer_family Yup=true/\ forallb(YaD mark YRp)(functions guestAst)=true/\excludes_site mark YRp Yq9=true/\ mark Yaq=false/\mark(Seq Yq9 Ytm)=false/\mark site=true.
Proof. intros[]tail;vm_compute;repeat split;reflexivity. Qed.
Definition YdWs(p:prog 64):=match p with DecCall _ _ _ _(Seq _ q)=>Some q|_=>None end.
Definition YdWt receipt:=match Ye1(YdVu receipt)QG.entry_call with|p::_=>match YdWs p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map YdWs(Ye1(YdVu receipt)QG.entry_call)=[Some(YdWt receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque YdWt guestAst Yi Ybk Ye1.
Import QaS.
Theorem YdWu {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybk en ->lower<=clock en ->exists rest t bo l data hp,rest=YdWt receipt/\ reached QG.entry_call start rest t/\reached rest t Ybk en/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n data+128)(globals t) /\ Yl t bo(YdWp receipt)=panSem.Word l/\YeR t l data 0 16/\ w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp/\data=Yac l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(YdW0 receipt start en lower M Base Prior Saved Visit Time)as(tail&s&ret&l&data&hp&Seen&Run&Ptr&Root&Words&Header&Room&Heap&Path).
set(caller:=set_var(YdVs receipt)(ValWord l)(set_locals(locals s)ret))in*.
assert(Ts:lower<=clock s).
{ pose proof(Yas _ _ _ _ Path)as P;change(clock en<=clock ret)in P;pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(YdIy _ _ start s lower(vector_observer_checked receipt tail)M Base Prior Saved Seen Ts)as(bo&h&Bo&H&Old).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
assert(C:=YN _ _(proj1 M)_ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));rewrite(Yao _ _(proj1 block_output_name_checked) (Yh guestFn_lst_new,YdVy s)C eq_refl _ _ Run);exact Bo. }
assert(Mark:YdVu receipt(DecCall(YdVs receipt)One(strlit "lst_new")YdVt tail)=true)by(destruct receipt;reflexivity).
pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Mark)as Member.
pose proof(in_map YdWs _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map YdWr)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn[YdWr]in Eq;injection Eq as<-.
pose proof(YN _ _(proj1 M)_ _ Root)as Cc.
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_&_&_&_&Writers&_&Yes).
assert(No:excludes_site Y5Q Qdc.writer_family(YdWq receipt)=true)by(destruct receipt;reflexivity).
pose proof(YaR _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(YbT caller t(YfP(strlit "bo")(YdWp receipt))(Var Local(YdVs receipt))_ l(YdQ _ _ _ _ Bc)(YaS _ _ _)H4)as(_&Cell&Keep).
assert(Canonical:data=Yac l(n2w 24)).
{ destruct(YdJp(YdVy s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(cap&_&_&_&W&_).
destruct Words as(W0&_);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(Ybr _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:YaJ(w2n data+128)(globals ret)).
{ destruct(YdJo(YdVy s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(esz&cap&Esz&Cap&Next&Space&_&_&W&_).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as<-;injection Cap as<-.
destruct Words as(W0&_);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:YdWp receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0&W8&W16);unfold YeR,Yl in*.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite !Yq in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QahY.
Module QahZ.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG Qav.
Import words.
Import Qdc QbB Qb9 QgG Qai QQ Qav Qac QbN QaI Qbs QiZ.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QWy QZ Qam Qag QOn QaYF QaS QaQ QY QaB QdV Qaa QaO.
Local Opaque guestAst Yi Ybk.
Definition YdWv:=YavE "bal_init" Ytm.
Definition YdWw {F}(s:state 64 F)bo arr:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals s) /\ Yl s bo 32=panSem.Word arr.
Definition YdWx p:=forall F(s en:state 64 F)bo arr,mapped s ->YdWw s bo arr ->reached p s Ybk en ->exists t,reached p s YdWv t/\reached YdWv t Ybk en/\YdWw t bo arr.
Lemma YdWy:YdWx YdWv.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma YdWz off e q:32<off<88 ->YdWx q ->YdWx(Seq(Store(YfP(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M(Bo&Floor&Cell)Path.
destruct block_output_dominates_messages as(_&_&_&_&Ex&_&Yes).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(p&u&Edge&Tail)];[rewrite<-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(YaR _ _ Ex _ _ _ _(proj1 M) (eq_refl:excludes_site Y5Q Qdc.writer_family(Store(YfP(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(Ybr _ _ _ _ W))as G;pose proof(YtE s u(YfP(strlit "bo")off)e _(w2n bo+off)M(YdQ s _ _ _ Bo))as Keep;pose proof(YI _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h&H&Bounds);pose proof(w2n_lt h);lia).
assert(Ready:YdWw u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold Yl in*.
rewrite Keep;try assumption;rewrite Yq by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t&A&Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma YdX0 k key sh args q:YdVw(YPt k)=true ->YdWx q ->YdWx(DecCall key sh(YPt k)args q).
Proof.
intros A Next F s en bo arr M(Bo&Floor&Cell)Path.
destruct(block_list_cuts false)as(_&_&_&_&Ex&_).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Yes).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(p&u&Edge&Tail)];[rewrite<-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Ex _ _ _ _ _ _(proj1 M)H A)as No end.
pose proof(YaR _ _ Ex _ _ _ _(YfE _ _ _ _(proj1 M)Edge)No Tail);congruence.
- set(frame:=Yjx(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite Yq;[lia|destruct Floor as(h&_&Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>destruct(Yctb k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' &Cell');pose proof(YI _ _ _ _ W M)as Mu;pose proof(YCw _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)H ltac:(destruct k;reflexivity))as Allowed;pose proof(Yao _ _(proj1 block_output_name_checked) (pr,st) (proj1 M)Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:YdWw caller bo arr)by(split;[cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t&At&Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem YdX1:YdWx Y6X.
Proof.
repeat first[apply YdWy|apply YdWz;[cbn;lia|]|apply(YdX0 BlockAllocate);[reflexivity|]|apply(YdX0 BlockList);[reflexivity|]].
Qed.
Import QahY.
Definition YdX2:=match Y6X with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YdX3 {F}(start t en:state 64 F)lower bo arr:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Y6X t ->reached Y6X t Ybk en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->Yl t bo 32=panSem.Word arr ->exists ready,reached QG.entry_call start YdWv ready/\reached YdWv ready Ybk en/\ YdWw ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(YdIy _ _ start t lower(vector_observer_checked false YdX2)M B Prior Saved Root ltac:(pose proof(Yas _ _ _ _ Path);lia))as(b&hp&Name&Heap&Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mt) (eq_refl:keeps_key(strlit "bo")Yoq Y6X=true)Path))as Same.
rewrite Same,Name in Bo;injection Bo as<-.
assert(Ready:YdWw t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(YdX1 F t en b arr Mt Ready Path)as(z&At&Rest).
exists z;split;[eapply reached_trans;eassumption|exact Rest].
Qed.
End QahZ.
Module Qqw.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG Qav.
Import words.
Import Qdc QbB QgG QQ Qav Qac Qbs QiZ.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qag QaYF QaS QaQ QaB Qaa.
Local Opaque guestAst Yi Ybk.
Import QahZ QaA.
Definition YlK:=YavE "process_unchecked_system_transaction" YdWv.
Definition YdX4:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:YdWv=Seq YdX4(Seq Skip YlK) /\ forallb(YaD Y5Q builder_family)(functions guestAst)=true/\ excludes_site Y5Q builder_family YdX4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdX5 {F}(s:state 64 F)bo low frame:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaJ low(globals s) /\holds frame(memory s).
Lemma YdX6 {F} k key args(s t:state 64 F)bo low frame: (forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->YdX5 s bo low frame ->evaluate(panLang.Call(Some(Some(Global,key),None))(YPt k)args,s)=(None,t) ->YdX5 t bo low frame.
Proof.
intros Owned Nb Nh M(Bo&Floor&Cell)Exec;rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(YPt k)vs)as[[pc[ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as<-.
assert(C:QJ.entry_call s(YPt k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(Yctb k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp&Heap&Room) &Kept).
pose proof(YCw _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)C ltac:(destruct k;reflexivity))as Ok.
pose proof(Yao _ _(proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M)Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition YdX7(p:prog 64):=forall F(s t:state 64 F)bo low frame ret, (forall x,cells frame x ->w2n x+8<=low) ->mapped s ->YdX5 s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YdX5 t bo low frame.
Lemma YdX8 k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->YdX7 q ->YdX7(Seq(panLang.Call(Some(Some(Global,key),None))(YPt k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(YaG(panLang.Call(Some(Some(Global,key),None))(YPt k)args)q s t ret eq_refl R)as(u&W&Tail).
exact(More F u t bo low frame ret Owned(YI _ _ _ _ W M)(YdX6 k key args s u bo low frame Owned Nb Nh M L W)Tail).
Qed.
Lemma YdX9:YdX7(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M(B& (hp&H&Room) &W)E.
destruct(YaG(Assign Global(strlit "bal_index")(Const(n2w 0)))_ s t ret eq_refl E)as(u&Put&R).
rewrite evaluate_eqn in Put;cbn[evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as<-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _<-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn[set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YdXA:YdX7(Yh guestFn_bal_init).
Proof.
repeat first[apply YdX9|apply(YdX8 BlockHashTable);[discriminate|discriminate|]|apply(YdX8 BlockAllocate);[discriminate|discriminate|]].
Qed.
Theorem YdXB {F}(start z en:state 64 F)bo low frame: (forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached QG.entry_call start YdWv z ->reached YdWv z Ybk en ->YdX5 z bo low frame ->exists t,reached QG.entry_call start YlK t/\reached YlK t Ybk en/\ YdX5 t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax&Ex&No).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(YaR _ _ Ex _ _ _ _(proj1 Mz)No Tail);congruence. }
match goal with W:evaluate(YdX4,_)=(None,?st) |- _=>pose proof(YI _ _ _ _ W Mz)as Mt;assert(Rt:YdX5 st bo low frame)end.
{ match goal with W:evaluate(YdX4,_)=(None,_)|-_=>destruct(YbP _ _ _ _ _ W Logic.I)as(vs&pc&ls&rt&rv&mid&_&L&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdXA F(set_locals ls(dec_clock z))mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached QG.entry_call start(Seq Skip YlK)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(Ya3 _ _ _ _ Tail)as[(E&_)|(q&u&Step&Last)].
{ pose proof(f_equal Y5Q E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(YaR _ _ Ex _ _ _ _(proj1 Mt)(eq_refl:excludes_site Y5Q builder_family Skip=true)Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as<- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem YdXC {F}(start z en:state 64 F)bo arr:mapped start ->reached QG.entry_call start YdWv z ->reached YdWv z Ybk en ->YdWw z bo arr ->exists t,reached QG.entry_call start YlK t/\reached YlK t Ybk en/\ YdWw t bo arr.
Proof.
intros M R Path Ready;apply(YdXB start z en bo(w2n bo+88)(Yjx(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_& (h&_&S) &_);rewrite Yq;pose proof(w2n_lt h);lia.
Qed.
End Qqw.
Module QG2.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition YdXD(p:prog 64):bool:=match p with|Seq a b|If _ a b=>off a&&off b|While _ _=>false|Dec _ _ _ b=>off b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f&&off b|Call _ f _=>outside f|_=>true end.
Definition YdXE(p:prog 64):bool:=match p with|Seq a b=>off a||off b|While _ b=>off p|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f||off b|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then YdXD p else YdXE p.
Hypothesis closed:forallb(YaD mark outside)(functions guestAst)=true.
Local Opaque guestAst Yi evaluate.
Lemma YdXF {F} p(s:state 64 F)q t:code s=Yi ->YdXD p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[YdXD]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(YeI mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];cbn[YdXD]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(YeI mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma YdXG {F}(s:state 64 F)f args a x rt b y sh:QJ.entry_call s f args a x rt ->QJ.entry_call s f args b y sh ->a=b/\ x=y.
Proof. intros(v&V&L&_)(w&W&R&_);rewrite V in W;injection W as<-;rewrite L in R;now injection R. Qed.
Lemma YdXH {F} p(s:state 64 F)q t r u:code s=Yi ->YdXE p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r/\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[YdXE]in Safe;intros Q R;try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh|- _=>first[constr_eq E G;fail 1|destruct(YdXG _ _ _ _ _ _ _ _ _ E G)as[? ?];subst]end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:QJ.entry_call _ _ _ ?b _ _,No:off ?b=false|- _=>pose proof(YeI mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1:rewrite H in H6;injection H6 as<-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:QJ.entry_call _ _ _ ?b _ _,N:off ?b=false|- _=>assert(X:off b=true)by(eapply YeI;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End QG2.
Module QPJ.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ.
Import Qav QG2 QaW QG Qbd.
Definition YK1(p:prog 64):=match p with|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "beacon_roots_address") |_=>false end.
Definition Y1Q:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:forallb(YaD YK1 Y1Q)(functions guestAst)=true/\ Ye1(fun p=>negb(separated YK1 Y1Q p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End QPJ.
Module Qaha.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QaO.
Import asm.
Import Qam Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QG Qlc QiZ QCF Quj QAR QaI.
Import FrameIterationWork Qa3.
Import QCl Qai QnG QbY Qac QaX QaO Qam QZ Qqw QPJ QaYF QaQ QdV QeT Qag QgG QaZ Qaa Qdy.
Definition YdXI(p:prog 64):=forall F(s first:state 64 F)bo frame,mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->YdX5 s bo(w2n bo+88)frame ->caller_path YK1 YlK first p s ->YdX5 first bo(w2n bo+88)frame.
Lemma YdXJ {F} mark target(t:state 64 F)p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma YdXK:YdXI YlK.
Proof. intros F s first bo fr M Own Start Path;rewrite<-(YdXJ _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma YdXL a b:YK1(Seq a b)=false -> (forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->YdX5 s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->YdX5 t bo(w2n bo+88)frame) ->YdXI b ->YdXI(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply YI;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma YdXM off e:32<=off<88 ->forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->YdX5 s bo(w2n bo+88)frame ->evaluate(panLang.Store(YfP(strlit "bo")off)e,s)=(None,t) ->YdX5 t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own(Bo&Floor&Held)Run;pose proof(proj2(Ybr _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h&_&Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr(memory s) (memory t));[|exact Held].
intros x X;apply(YtE s t(YfP(strlit "bo")off)e(bo+n2w off)%w(w2n bo+32)M(YdQ s _ _ _ Bo));[rewrite Yq by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma YdXN k n sh args b:YdXI b ->YdXI(DecCall n sh(YPt k)args b).
Proof.
intros Next F s first bo fr M Own(Bo&Floor&Held)Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:QJ.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound|- _=>destruct(Yctb k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia)Held E)as(Floor' &Held');pose proof(YCw _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)Call ltac:(destruct k;reflexivity))as Allowed;pose proof(Yao _ _(proj1 block_output_name_checked) (p,en) (proj1 M)Allowed _ _ E)as G;apply(Next F bound first bo fr(YI _ en _ _ E M)Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma YdXO:forall F(s t:state 64 F)bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->YdX5 s bo(w2n bo+88)fr ->evaluate(YdX4,s)=(None,t) ->YdX5 t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&_&L&E&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdXA F(set_locals ls(dec_clock s))mid bo(w2n bo+88)fr rv ltac:(intros x X;pose proof(Own x X);lia)M Live E).
Qed.
Theorem YdXP:YdXI YuL.
Proof.
repeat first[apply YdXK|apply(YdXN BlockAllocate)|apply(YdXN BlockList)|apply YdXL;[reflexivity|first[apply YdXM;cbn;lia|exact YdXO|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as<-;exact Live]|]].
Qed.
Import QahX Qbw.
Definition YdXQ:=spine_route YK1 YuL.
Example array_to_beacon_checked:unique_route YdXQ YK1 YuL YlK/\ spine_check YdXQ YK1 YK1 YuL=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YdXR {F}(start first:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YlK first ->lower<=clock first ->exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w/\ Yl first bo 24=panSem.Word array/\w2n bo+88<=w2n array<=w2n Yy/\array=Yac bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route&Scan).
destruct(YeX _ _ _ _ start first Route(proj1 M)At)as(pub&Pub&Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(YdD _ _ _ _ _ Path)as R.
pose proof(Yas _ _ _ _ R)as Time.
destruct(YdWo start pub lower M B U P Pub ltac:(lia))as(bo&arr&n&hp&_&G&D&Slot&Gap&Fit&H&Hi&Exact).
set(fr:=Yjx(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:YdX5 pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(YdXP F pub first bo fr Mp Own Ready(YtS _ _ _ _ _ pub first Route Scan(proj1 Mp)Path))as(Bo&Floor&Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End Qaha.
Module QVZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QQw Qe0 QnG QII QJ SiteTracker QU QG QQ QN QT Qaw Qb6 Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbW Qb9 Qv2 QZ Qac Qan QaQ.
Local Definition pending_publication(p:prog 64):=match p with|Seq(Store _(Var Local k))_=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:Yq5 pending_publication YuL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdXS input ctxt s0 k rows tx rc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yj8 rows ->Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w/\ Yl rows bo 24=Word tx/\w2n YG<=w2n bo/\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkM _ _ _ _ _ unique_publication_parent(proj1 M)At eq_refl)as(u&Pub&Edge).
destruct(Ycpd start u M Base Sites Pub)as(bo&arr&w&top& (init&Seen&Heap) &A&_&Bo&Dom&Slot&Gap&_).
destruct(YdJ8 start init Yaq M Base eq_refl Seen)as(ptr&Hp&Low&_).
unfold Yn in Heap;rewrite Heap in Hp;injection Hp as<-.
assert(C:code u=Yi)by exact(YN _ _(proj1 M)_ _ Pub).
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;discriminate Look.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
destruct(YcpS u vs Args)as(n&N& ->).
destruct(Yo1 u _ _ _ _ _ _ _ _ _ C Yey(ex_intro _ _(conj Args(conj Look Tick)))Args)as(Sh&Ls).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>destruct(Yd8 en z(YI0 n)rv C ltac:(subst;reflexivity)E)as(old&Hp&Space&Cap& -> &Mem&G)end.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as<-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold Yl in*;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End QVZ.
Module Qahb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import QZ QcO QyP Qam QaK QaO QU Qda.
Open Scope N_scope.
Local Opaque evaluate.
Definition YdXT off high:exp 64:=Op asm.Add([Ybc(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then[panLang.Const(n2w 8)]else[])).
Definition YdXU off key high:prog 64:=Store(YdXT off high) (RField(if high:bool then 1 else 0)(Var Local key)).
Lemma YdXV {F}(s:state 64 F)bo arr idx off high:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->eval s(YdXT off high)=Some(ValWord(if high then(YmG arr idx+n2w 8)%w else YmG arr idx)).
Proof.
intros B D W I;pose proof(YOd s(YfP(strlit "bo")off)_ _(YdQ _ _ _ _ B)D W)as R.
change(eval s(Ybc(strlit "bo")off)=Some(ValWord arr))in R.
unfold YdXT;remember(Ybc(strlit "bo")off)as e in*.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YdXW {F}(s u t:state 64 F)bo arr idx off key ptr len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) -> (bo+n2w off)%w<>YmG arr idx ->evaluate(YdXU off key false,s)=(None,u) ->evaluate(YdXU off key true,u)=(None,t) ->let dst:=YmG arr idx in memory t dst=Word ptr/\memory t(dst+n2w 8)%w=Word len/\ forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(YbT _ _ _ _ _ _(YdXV s bo arr idx off false B D W I)V First)as(_&Ptr&Kept).
destruct(Ybr _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:Yl u bo off=Word arr)by(unfold Yl;rewrite Kept by exact Sep;exact W).
assert(Iu:Ya u(strlit "index")idx)by(unfold Ya;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(YbT _ _ _ _ _ _(YdXV u bo arr idx off true Bu Du Wu Iu)Vu Second)as(_&Len&Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End Qahb.
Module Qahc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qahb QV5 QgL QfN Qhu QyP QU QZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdXX {F}(s u t:state 64 F)bo arr h i off key ptr len frame:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) -> (bo+n2w off)%w<>YmG arr(n2w i) ->w2n arr+16*(i+1)<=w2n h ->Yni h ptr len ->len<>n2w 0 ->YoT s arr h i ->holds frame(memory s) ->YiR(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=Ynm arr i) ->evaluate(YdXU off key false,s)=(None,u) ->evaluate(YdXU off key true,u)=(None,t) ->YoT t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(YdXW s u t bo arr(n2w i)off key ptr len Bo D W Ix Value Away First Second)as(Ptr&Len&Other).
destruct(YAm arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(YdS8 s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(Y7K frame _(memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End Qahc.
Module QXt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qahb QV5 QgL QfN Qhu QyP QU QZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qahc Qaa.
Lemma YdXY arr h n a:cells(YdS7 arr h n)a ->w2n arr+16*n<=w2n h ->w2n arr<=w2n a/\w2n a+8<=w2n arr+16*n.
Proof.
intros(j&J& [->| ->])Fit.
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold Ynm;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma YdXZ src other h i k:w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h -> (w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->YiR(cells(YdS7 other h k))(fun a=>a=(src+n2w(16*i))%w \/a=Ynm src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(YdXY _ _ _ _ Cell Other)as Old.
assert(New:cells(YdS7 src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(YdXY _ _ _ _ New Fit);lia.
Qed.
Theorem YdXa {F}(s u t:state 64 F)bo arr other mark i k off key ptr len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->Yl s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) -> (bo+n2w off)%w<>YmG arr(n2w i) ->w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark -> (w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->Yni mark ptr len ->len<>n2w 0 ->YoT s arr mark i ->YoT s other mark k ->evaluate(YdXU off key false,s)=(None,u) ->evaluate(YdXU off key true,u)=(None,t) ->YoT t arr mark(i+1) /\YoT t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(YdXX s u t bo arr mark i off key ptr len(YdS7 other mark k)Bo Slot Array Ix Value Away Fit Range Nz Prefix Other(YdXZ arr other mark i k Fit Room Order)First Second).
Qed.
End QXt.
Module Qahd.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QXz QtC QgL QaTn QQ Qae Qan QcB Qaa Qad Qar QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma YdXb(n:N):1<=n<=heapEnd ->w2n(n2w n:word 64)=n/\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem YdXc {F}(s t:state 64 F)hp fp sp mark ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n YG<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yy ->evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yni mark ptr len/\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(Yci5 s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n YG)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr&n&Bound&Size& ->);destruct(YdXb n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply YcgI;lia|exact Nz]].
Qed.
Theorem YdXd {F}(s t:state 64 F)hp st pad front mark ret:mapped s ->Yn s hp ->Yb5 s st pad front ->w2n YG<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yy ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yni mark ptr len/\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(YdVJ s t hp st pad front ret M H ltac:(lia)S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n YG)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr&n&Dest&Size& ->);destruct(YdXb n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply YcgI;lia|exact Nz]].
Qed.
End Qahd.
Module Qahe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ.
Import extra.
Import QaM QJ.
Local Opaque evaluate.
Lemma YdXe {F} k sh f args p q tail(s t:state 64 F)ret vs pc ls rt val z mid after:let binding:=DecCall k sh f args(Seq p(Seq q tail))in let bound:=set_var k val(set_locals(locals s)z)in evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root binding s)Run)as(vals&pc' &ls' &rt' &val' &z' &last&A' &L' &_&Body' &At&_).
rewrite A in A';injection A' as<-;rewrite L in L';injection L' as<- <- <-;rewrite Body in Body';injection Body' as<- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End Qahe.
Module Qahf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QV5 QfN QyP QU QZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import QXt Qahd QtC Qmm QrS QJ QQ QN Qak QaB Qax QWg Qaa Qar Qad Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import Qahe QaO.
Theorem YdXf {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yl s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->w2n YG<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yy ->YQM s tx rc mark i ->evaluate(Y94,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached Y94 s YuZ v/\Ya v(strlit "index")(n2w i) /\evaluate(YuZ,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish/\ YoT v tx mark(i+1) /\YoT v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap[Tx Rc]Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&finish&Args&Look&Wrap&End& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(Yh guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YdXc en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr&len& -> &Range&Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in*.
destruct(proj2(Yci5 en z hp fp sp _ M A O Wrap))as(next&P&Ord&Grow&Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->YoT s arr mark i ->YoT u arr mark i).
{ intros arr Bound H;apply(holds_local(YdS7 arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(YdXY arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(Yci8 en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yl u bo 24=Word tx).
{ unfold Yl;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Y20 false)_ u finish ret eq_refl End)as(mid&First&Rest).
destruct(YaG(Y20 true)_ mid finish ret eq_refl Rest)as(v&Second&Tail).
assert(Away:(bo+n2w 24)%w<>YmG tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(YAm tx i 8)),!Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply YdXe;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold Ya;rewrite(proj1(Ybr _ _ _ _ Second)),(proj1(Ybr _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(YdXa u mid v bo tx rc mark i i 24(strlit "enc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_introl Order)Range Nz(Old tx ltac:(lia)Tx) (Old rc Fit Rc)First Second).
Qed.
End Qahf.
Module Qahg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QV5 QfN QU QZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import QXt Qmm QrS QJ QQ QN Qak QWg Qaa Qar Qad Qae Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import Qahf Qac QY.
Theorem YdXg {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yl s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->w2n YG<=w2n hp ->w2n mark<=w2n Yy -> (forall enc next,reached Yae s Y94 enc ->Yn enc next ->w2n next+17<=w2n mark) ->YQM s tx rc mark i ->evaluate(Yae,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached Yae s YuZ v/\Ya v(strlit "index")(n2w i) /\evaluate(YuZ,v)=(Some(panSem.Return ret),finish) /\ memory t=memory finish/\YoT v tx mark(i+1) /\YoT v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room[T R]Run.
destruct(YbER s t ret M Run)as(enc&Site&Whole&Loc&Gb&Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next&P&Ord&Grow&Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:Yl enc bo 24=Word tx)by(unfold Yl;rewrite Same;exact Slot).
assert(IndexE:Ya enc(strlit "index")(n2w i))by(unfold Ya;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp ->YoT s arr mark i ->YoT enc arr mark i).
{ intros arr Span Init;apply(holds_local(YdS7 arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(YdXY arr mark i a Owned ltac:(specialize(Room enc next Site(proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_&_&_&_&Ecell);exact Ecell. }
destruct(YdXf enc t ret bo tx rc mark next fp sp i Me P Ord(eq_trans Gb Bo)DomE SlotE IndexE BoLow Order ltac:(lia)ltac:(lia) (Room enc next Site(proj1 P))Cap(conj(Keep tx ltac:(lia)T)(Keep rc Fit R))Whole)as(v&finish&At&IndexV&Tail&End&Pair).
exists v,finish;exact(conj(reached_trans _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End Qahg.
Module Qxb.
Import Qdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qahb QV5 QfN QyP QU QZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import QXt Qahd QJ QQ QN Qak QaB Qax QWg Qaa Qad Qae Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QXz QcB ProtectedGlobal Qa4 Qa5 QaM.
Definition YyD:=match find_binding(strlit "rc")Yee with Some p=>p|_=>Skip end.
Definition Yu5:=match YyD with DecCall _ _ _ _(Seq _(Seq _ tl))=>tl|_=>Skip end.
Local Lemma YdXh {F}:@global_frame(strlit "bo")F(Yh guestFn_encode_receipt).
Proof. apply(YbU _ _(YbM _ 16));vm_compute;reflexivity. Qed.
Import Qahe.
Theorem YdXi {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:mapped s ->Yn s hp ->Yb5 s st pad front ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->Yl s bo 32=Word rc ->Ya s(strlit "index")(n2w i) ->w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->w2n YG<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yy ->YoT s tx mark(i+1) ->YoT s rc mark i ->evaluate(YyD,s)=(Some(panSem.Return ret),t) ->exists(v finish:state 64 F),reached YyD s Yu5 v/\evaluate(Yu5,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish/\ YQM v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&finish&Args&Look&Wrap&End& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YdXd en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr&len& -> &Range&Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in*.
pose proof(YdVK en z hp st pad front _ M A ltac:(lia)O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->YoT s arr mark k ->YoT u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(YdS7 arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(YdXY arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(YdXh en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yl u bo 32=Word rc).
{ unfold Yl;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(YdXU 32(strlit "rc")false)_ u finish ret eq_refl End)as(mid&First&Rest).
destruct(YaG(YdXU 32(strlit "rc")true)_ mid finish ret eq_refl Rest)as(v&Second&Tail).
assert(Away:(bo+n2w 32)%w<>YmG rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(YAm rc i 8)),!Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply YdXe;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(YdXa u mid v bo rc tx mark i(i+1)32(strlit "rc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_intror Order)Range Nz(Old rc i ltac:(lia)ltac:(lia)Rc) (Old tx(i+1)ltac:(lia)ltac:(lia)Tx)First Second)as(R&T);exact(conj T R).
Qed.
End Qxb.
Module QXP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import QrS QJ QT.
Import panLang.
Import panProps.
Import Ast.
Import Qxb QaM QnG QfX.
Example receipt_after_transaction_stores:prefix_target(YvV(strlit "rc"))[strlit "index"]YuZ=Some YyD.
Proof. vm_compute;reflexivity. Qed.
Theorem YdXj {F}(s t:state 64 F)ret:evaluate(YuZ,s)=(Some(panSem.Return ret),t) ->exists u last,caller_path(YvV(strlit "rc"))YyD u YuZ s/\ FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\ evaluate(YyD,u)=(Some(panSem.Return ret),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros Run;destruct(Yhh _ _ _ _ receipt_after_transaction_stores YuZ s s t ret(reached_root _ _)Run)as(u&last&Cut&At&Slots&End).
destruct(YsJ _ _ _ _ _ Cut _ _ End)as(finish&Body&Mg);rewrite Run in Body;injection Body as<-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End QXP.
Module QXK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QfN QU QZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qmm QrS QJ QQ QN Qak QWg Qar Qad Qae Qan QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import Qac QY.
Import Qahg QXP Qxb QaM QnG QrM SiteTracker QcB.
Definition YdXk {F}(s:state 64 F)tx rc(mark:word 64)i:=exists bo hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\ memaddrs s(bo+n2w 24)%w/\Yl s bo 24=Word tx/\w2n bo+88<=w2n tx/\ w2n tx+16*(i+1)<=w2n rc/\w2n rc+16*i<=w2n hp/\w2n YG<=w2n hp/\w2n mark<=w2n Yy/\ (forall enc next,reached Yae s Y94 enc ->Yn enc next ->w2n next+17<=w2n mark) /\ (forall u,reached Yae s YyD u ->exists heap st pad front,Yn u heap/\Yb5 u st pad front/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ memaddrs u(bo+n2w 32)%w/\Yl u bo 32=Word rc/\w2n front<=w2n bo/\w2n rc+16*(i+1)<=w2n heap/\ w2n YG<=w2n heap/\w2n heap+9<=w2n mark).
Definition YdXl {F}(s:state 64 F)tx rc mark i:= (forall v u,reached Yae s YuZ v ->caller_path(YvV(strlit "rc"))YyD u YuZ v ->YoT v tx mark(i+1) ->YoT v rc mark i ->YoT u tx mark(i+1) /\YoT u rc mark i) /\ (forall v finish ret,reached Yae s Yu5 v ->evaluate(Yu5,v)=(Some(panSem.Return ret),finish) ->YQM v tx rc mark(i+1) ->YQM finish tx rc mark(i+1)).
Theorem YdXm {F}(s t:state 64 F)ret tx rc mark i:mapped s ->Ya s(strlit "index")(n2w i) ->YdXk s tx rc mark i ->YdXl s tx rc mark i ->YQM s tx rc mark i ->evaluate(Yae,s)=(Some(panSem.Return ret),t) ->YQM t tx rc mark(i+1).
Proof.
intros M Index(bo&hp&fp&sp&A&O&Bo&Dom&Slot&BL&Order&Fit&Front&Cap&Room&Layout) [Middle Suffix]Initial Run.
destruct(YdXg s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)as(v&end1&At&Iv&Tail&Mt&Tx&Rc).
destruct(YdXj v end1 ret Tail)as(u&last&Cut&Lu&Receipt&Ml&_).
assert(AtU:reached Yae s YyD u)by(eapply reached_trans;[exact At|apply Y8;exact(YAH _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap&st&pad&front&H&Scr&Bu&Du&SlotU&Floor&FitU&FrontU&RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu&Ru).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold Ya;rewrite Lu;exact Iv).
destruct(YdXi u last ret bo tx rc mark heap st pad front i(path_mapped _ _ _ _ M AtU)H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)as(w&finish&Step&End&Mw&Pair).
pose proof(Suffix w finish ret(reached_trans _ _ _ _ _ _ AtU Step)End Pair)as Kept.
unfold YQM,YoT in*;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End QXK.
Module Qahh.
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
Import QaM Qwt Qbs Qan QmQ QcB Qmo QG Qlc QbB.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QY.
Import alignment.
Import Qan QmQ QcB Qb9 Qdc QQ Qbs.
Local Opaque guestAst Yi Ybk.
  Import Qv2 Qan QmQ QcB QY.
Theorem YdXn {F}(s u v:state 64 F)p q:mapped s ->base_addr s=n2w sourceBase ->YiI p=true ->reached QG.entry_call s p u ->reached p u q v ->Yb5 v YcZ YcY YG.
Proof.
intros M Base Mark Path Child;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(first&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdJ7 YgO _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdJ7 YnI _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdJ7 Yn3 _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge q v(QY.reached_trans _ _ _ _ _ _ T3 Child)).
Qed.
End Qahh.
Module QXu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah Qe0 QnG QJ SiteTracker QG QQ QN QT QY Qaw Qb6 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOn Qav Qb9 Qan QgG QaQ QbY Qak QP4 Qar QaXU Qxb Qdc Qahh QdC QaS Qbd QcB.
Local Definition YdXo(p:prog 64):=Yw7 p||match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(YaD YdXo Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:forallb(cut_entry YiI Yw7 YwV)(functions guestAst)=true/\ YfA YiI Yw7 YwV QG.entry_call=true/\ YfA YiI Yw7 YwV Yae=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdXp input ctxt s0 k rows en top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yj8 rows ->reached Yj8 rows Yae en ->Yn rows top ->w2n top<=w2n Yy -> (exists hp fp sp,YaH en hp fp sp/\YbD hp fp sp/\w2n top<=w2n hp) /\ forall u,reached Yae en YyD u ->exists hp,Yn u hp/\w2n top<=w2n hp<=w2n Yy/\ Yb5 u YcZ YcY YG.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Rows Within)as At.
assert(Floor:YaJ(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached Yj8 rows p u ->YdXo p=true ->exists hp,Yn u hp/\w2n top<=w2n hp<=w2n Yy).
{ intros p u Site Mark;exact(Yqf YdXo Yj8 rows u p(w2n top)outside_heap_writers(YN _ _(proj1 M)_ _ Rows)ltac:(pose proof receipt_array_cuts;tauto)Floor Site Mark). }
split.
- destruct(YcpJ start en M Base Sites At)as(hp&fp&sp&Ptr&Ord).
destruct(Heap _ _ Within eq_refl)as(h&H&Low&_).
pose proof(proj1 Ptr)as P;change(Yn en hp)in P;unfold Yn in H,P;rewrite P in H;injection H as<-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(reached_trans _ _ _ _ _ _ Within Visit)eq_refl)as(hp&H&B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed&Root&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&s&Mark&Seen&Path).
exact(YdXn start s u p YyD M Base Mark Seen(reached_trans _ _ _ _ _ _ Path Visit)).
Qed.
End QXu.
Module QX3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QnG QJ SiteTracker QU QG QN QT Qb6 Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOn QaO QaK Qam QZ Qan QbG Qbs Qaa QaQ QVZ QbY Qak.
Theorem YdXq input ctxt s0 k rows en tx rc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yj8 rows ->Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->reached Yj8 rows Yae en ->exists bo published,reached Yj8 rows Y6X published/\reached Y6X published Yae en/\ FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w/\ memaddrs published(bo+n2w 32)%w/\Yl published bo 24=Word tx/\Yl published bo 32=Word rc/\ w2n YG<=w2n bo/\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(YdXS input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo&Bo&Dom&Slot&Front&Gap).
pose proof receipt_array_cuts as(_&_&_&_&_&_&_&Shape).
rewrite Shape in To.
destruct(Ya3 _ _ _ _ To)as[(Bad&_)|(q&t&Edge&Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Put)].
{ destruct(Ya3 _ _ _ _ Way)as[(Bad&_)|(p&u&E&_)];[discriminate Bad|inversion E]. }
destruct(YbT rows t _(Var Local(strlit "rcs"))_ rc(YdQ rows _ _ 32 Bo)Rc Put)as(Address&Written&Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(Ybr _ _ _ _ Put)as(_&G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold Yl in*;rewrite Other by exact Diff;auto.
Qed.
End QX3.
Module QXA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QeS Qe0 QnG QJ SiteTracker QU QG QQ QN QT QY Qb6 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOn QZ Qan QgG Qag QaQ QbY Qak QXu QX3 QXK Qxb Qac QXs Qmm.
Definition YdXr {F}(rows en:state 64 F)tx rc:=forall bo published,reached Yj8 rows Y6X published ->reached Y6X published Yae en ->FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->Yl published bo 24=Word tx ->Yl published bo 32=Word rc ->Yl en bo 24=Word tx/\forall u,reached Yae en YyD u ->Yl u bo 32=Word rc.
Definition YdXs {F}(en:state 64 F)(mark:word 64):= (forall u hp,reached Yae en Y94 u ->Yn u hp ->w2n hp+17<=w2n mark) /\ (forall u hp,reached Yae en YyD u ->Yn u hp ->w2n hp+9<=w2n mark).
Theorem YdXt input ctxt s0 k rows en caller site tx rc mark top n i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yj8 rows ->reached Yj8 rows Yae en ->lreach Yj8 rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->i<n ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yn rows top ->w2n top<=w2n mark<=w2n Yy ->YdXr rows en tx rc ->YdXs en mark ->YdXk en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive[TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(YjI k0 Yj8 rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)QXs.receipt_tail_slots k0 A). }
unfold Ya in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(YdXq input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)as(bo&pub&Edge&To&Bo&D24&D32&T24&T32&Front&Left).
destruct(YdXp input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))as((hp&fp&sp&P&O&High) &Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T&R).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached Y6X pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq Y6X=true)At));exact Bo. }
assert(Domain:forall p z,reached Y6X pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h&H&B&Layout).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as A.
exists h,YcZ,YcY,YG.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End QXA.
Module Qahi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qas Qa9 QaYF QbX QaQ QaS QaM QaX Qae.
Import Qxb Qmm Qcw.
Definition YdXu(p:prog 64):=p=Y94 \/p=YyD.
Theorem YdXv {F}(s t:state 64 F)p hp ret:YdXu p ->code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t).
Proof.
intros[->| ->]C H Cap Run;lazymatch type of Run with evaluate(?q,_)=_=>refine(Yie q s t(w2n hp)ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End Qahi.
Module QUY.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya3 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfE _ _ _ _ C Edge)as Cu;cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaR mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply Yxi;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaR mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaR mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaR mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YdXw {F} p(s u v:state 64 F)goal:checked_binding_spine p=true ->code s=Yi ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAy;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End QUY.
Module Qahj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QcT QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QiB QaW QbX QaM QaX QY.
Fixpoint route_root_checks(ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with|[]=>true|_::rest=>let tag:=YLk rest mark in negb(tag root) &&excludes_site(Yiw tag(YjT tag))(fun _=>true)root&&route_root_checks rest mark root end.
Theorem YdXx {F} ds mark body goal root(start entry last:state 64 F):unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=Yi ->reached QG.entry_call start root entry ->reached root entry goal last ->exists s,reached root entry body s/\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[->_];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl&Parents) &Only&_&_)Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u&At&Steps).
destruct(Ygm _ _ _ Decl Parents root entry u b(YN _ _ C _ _ Base)OK Off At(YbRI _ _ _ _ Tail))as(a&s&V&Step& [Marked|(f&args&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(Yc7(YjT(YLk rest mark))_ _ _ _ C(reached_trans _ _ _ _ _ _ Base V)Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End Qahj.
Module Qahk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QbY Qdc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YdXy(p:prog 64):=match p with DecCall k _ f _(Seq(Store _(RField 0(Var Local n)))_)=>bool_decide(k=strlit "enc") &&bool_decide(f=strlit "encode_transaction") &&bool_decide(n=strlit "enc")|_=>false end.
End Qahk.
Module QUV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac QhI QbY Qab Qat QfS.
Import Qas Qb6 Qa9 QaYF QbX QnG QaQ Qak Qaf QaM QaX Qae.
Import QXA Qxb Qmm.
Import Qahi QUY QAc Qahk QfX.
Definition YdXz(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt") |_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then YdXy else YdXz.
Definition YdY0(tx:bool):=if tx then Y94 else YyD.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=YdY0 tx in forallb(YaD mark YzD)(functions guestAst)=true/\ checked_binding_spine mark YzD Yae=true/\mark site=true/\ prefix_target mark[]Yae=Some site.
Proof. intros[];vm_compute;repeat split;reflexivity. Qed.
Theorem YdY1 {F}tx(s t u:state 64 F)ret:code s=Yi ->reached Yae s(YdY0 tx)u ->evaluate(Yae,s)=(Some(panSem.Return ret),t) ->exists last,evaluate(YdY0 tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed&Scan&Name&Route).
destruct(Yhh _ _ _ _ Route Yae s s t ret(reached_root _ _)Run)as(enc&last&Way&Visit&Slots&Eval).
destruct(YsJ _ _ _ _ _ Way _ _ Eval)as(finish&Body&Mg);rewrite Run in Body;injection Body as<-.
pose proof(YdXw(encoder_mark tx)YzD Closed Yae s u enc(YdY0 tx)Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.
Import QXu.
Definition YdY2 {F}(last:state 64 F)(mark:word 64):=forall endp,Yn last endp ->w2n endp<=w2n Yy ->w2n endp+17<=w2n mark.
Theorem YdY3 input ctxt s0 k rows en last top mark ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yj8 rows ->reached Yj8 rows Yae en ->Yn rows top ->w2n top<=w2n Yy ->evaluate(Yae,en)=(Some(panSem.Return ret),last) ->YdY2 last mark ->YdXs en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rows En))as Me.
destruct(YdXp input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp&fp&sp&P&O&_) &Receipt).
assert(Bound:forall tx u next,reached Yae en(YdY0 tx)u ->Yn u next ->w2n next<=w2n Yy ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(YdY1 tx en last u ret(proj1 Me)Visit Run)as(z&Tail&Frame).
destruct(YdXv u z(YdY0 tx)next ret ltac:(destruct tx;[left|right];reflexivity) (YN _ _(proj1 Me)_ _ Visit)Heap Limit Tail)as(endp&Ptr&Grow&LimitEnd);rewrite<-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(YbER en last ret Me Run)as(enc&Site&_&_&_&Old).
destruct(encoder_spines true)as(Closed&Scan&Name&_).
pose proof(YdXw(encoder_mark true)YzD Closed Yae en u enc Y94 Scan(proj1 Me)Name Visit Site)as<-.
destruct(Old(n2w 0)hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low&_);unfold sourceBase in Low;lia))as(h&Q&Ord&_).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as<-.
exact(Bound true u next Visit Heap(proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h&P0& (_&Hi) &_);unfold Yn in P0;rewrite Heap in P0;injection P0 as<-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End QUV.
Module Qahl.
Import QbC Qaf Qda.
Import extra.
Import Qdi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ Qak QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP QlY.
Open Scope N_scope.
Import QaQ QaX.
Import QtU ProtectedGlobal.
Import QaC QbY QagQ Qf6.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem YdY4 {F}(s t:state 64 F)i:code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(YdC,s)=(None,t) ->exists d z en last val ret,reached YdC s Yln d/\ evaluate(Yln,d)=(Some(panSem.Return val),z) /\memory d=memory s/\ reached YdC s Yae en/\Ya en(strlit "index")(n2w i) /\memory en=memory z/\ evaluate(Yae,en)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last/\globals d=globals s.
Proof.
intros C Ix Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&D&Cont& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in*;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in*.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter&Sh&Rt).
assert(Rd:reached YdC s Yln d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached YdC s Y4I c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(Ypv _ _ _ _ Cont)as(c0&Sk&Tail);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(Ypv _ _ _ _ Tail)as(mid&RunCall&End).
assert(Site:reached YdC s YHy c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(YbP _ _ _ _ _ RunCall Logic.I)as(vals&p&binds&sh&ret&last&A&L&Body&_& ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold Ya in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yae,One)))by(vm_compute;reflexivity).
destruct(YdSa c _ _ _ _ _ _ _ _(YN _ _ C _ _ Rc)Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tick:clock c<>0)by(exact(YkD _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:QJ.entry_call c(strlit "process_transaction")[loc "tx";loc "i"]Yae ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick)))end.
assert(At:reached YdC s Yae en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:Ya en(strlit "index")(n2w i))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ypv _ _ _ _ End)as(tmp&Sk&Inc);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(Yc5 _ _ _ _ Inc)as(advance&_& ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.
Theorem YdY5 {F}(s t:state 64 F)i:code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(YdC,s)=(None,t) ->exists d z en last val ret,reached YdC s Yln d/\ evaluate(Yln,d)=(Some(panSem.Return val),z) /\memory d=memory s/\ reached YdC s Yae en/\Ya en(strlit "index")(n2w i) /\memory en=memory z/\ evaluate(Yae,en)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last.
Proof.
intros C Index Run.
destruct(YdY4 s t i C Index Run)as(d&z&en&last&val&ret&Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End Qahl.
Module Qahm.
Import Qae Qay Qao.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY Qdo QcQ QU QaP QN QT.
Open Scope N_scope.
Import QNr QII QJ QfN QWg QahW QUV QaS Qaf Qahl QlY Qak.
Theorem YdY6 {F} root(start s t:state 64 F)ds js tx rc mark limit:block_transactions s t ds js ->code start=Yi ->(forall low,YaJ low(globals t) ->low+32<=w2n mark) -> (forall head next i,reached root start Yeb head ->Yam tx_guard head=true ->evaluate(YdC,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->i<limit ->YdY2 next mark ->YQM head tx rc mark i ->YQM next tx rc mark(i+1)) ->forall i,i+N.of_nat(List.length ds)<=limit ->reached root start Yeb s ->Ya s(strlit "i")(n2w i) ->YQM s tx rc mark i ->YQM t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(YbrP root start s u At H H0))as Next.
pose proof(YhI(strlit "i")YdC 1 eq_refl(dec_clock s)(n2w i)Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:YdY2 u mark).
{ intros hp P0 Cap0.
assert(Floor:YaJ(w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _(YdWn _ _ _ _ _ Trace(YN _ _ C _ _ Next)Floor));lia. }
specialize(IHTrace End(i+1)ltac:(lia)Next Stride(Step _ _ _ At H H0 Ix ltac:(lia)Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem YdY7 {F} root(start s t:state 64 F)tx rc mark n:code start=Yi ->reached root start Yeb s ->evaluate(Yeb,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaJ low(globals t) ->low+32<=w2n mark) -> (forall head next i,reached root start Yeb head ->Yam tx_guard head=true ->evaluate(YdC,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->i<n ->YdY2 next mark ->YQM head tx rc mark i ->YQM next tx rc mark(i+1)) ->YQM t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(Yaz YA Yeb s)as(k&Work).
destruct(YaiC s t _ k(YN _ _ C _ _ At)Run Work)as(_&Full);destruct(Full eq_refl)as(ds&js&Trace&_).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(YcpP _ _ _ _ _ _ Trace Ix Num)as H.
change(YeS(n2w 0))with 9223372036854775808 in H.
unfold YeS in H;rewrite w2n_n2w in H.
change(dimword 64)with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite(N.mod_small n)in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(YdY6 root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia)At Ix)as FullPrefix.
rewrite<-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:memory t=memory s ->YQM s tx rc h i ->YQM t tx rc h i.
Proof. unfold YQM,YoT;intros E;rewrite E;trivial. Qed.
Theorem YdY8 {F} root(start s t:state 64 F)tx rc mark n:code start=Yi ->reached root start Yeb s ->evaluate(Yeb,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaJ low(globals t) ->low+32<=w2n mark) -> (forall head d z v i,reached root start Yeb head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdC(dec_clock head)Yln d ->evaluate(Yln,d)=(Some(panSem.Return v),z) ->YQM d tx rc mark i ->YQM z tx rc mark i) -> (forall head en last ret i,reached root start Yeb head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdC(dec_clock head)Yae en ->Ya en(strlit "index")(n2w i) ->evaluate(Yae,en)=(Some(panSem.Return ret),last) ->YdY2 last mark ->YQM en tx rc mark i ->YQM last tx rc mark(i+1)) ->YQM t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(YdY7 root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(YdY5(dec_clock head)next i(YN _ _ C _ _ Site)Index Iter)as(d&z&en&last&val&ret&Rd&D&Md&Rp&Id&Me&Body&Mt&G).
assert(R:YdY2 last mark)by(unfold YdY2,Yn in*;rewrite<-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D(descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt(Process head en last ret i Site Active Index Small Rp Id Body R(descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End Qahm.
Module Qahn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QagH QnG QdC Qdc Qav QJ Qae Qad QN QaS.
Open Scope N_scope.
Import QrM QaM QbY SiteTracker Qaq QahD.
Import Qaf.
Local Definition YdY9(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaD YdY9 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(YaD(YvV(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYA {F}(last caller:state 64 F)site args mark low:code last=Yi ->YaJ low(globals last) ->lreach Yfs last site caller ->YJ site(strlit "build_mpt_indexed")args ->Yn caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(YsW(YvV(strlit "txroot"))(strlit "build_mpt_indexed")Yfs QagH.tx_root_allocation last caller site args eq_refl P Here)as(mid&Pre&Path).
pose proof(Y8 _ _ _ _(YAH _ _ _ _ _ Pre))as Visit.
destruct(Yqf(YvV(strlit "txroot"))Yfs last mid QagH.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)as(hp&H&Bound&Cap).
pose proof(YN _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(YdSI mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u&Enter&Rest&_&_&Heap&Grow&Hi).
pose proof(Ydb _ _ _ _ Cm Enter)as Cu.
assert(Seen:YdY9 site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>destruct(Yqf YdY9 q u caller site(w2n(Yac hp(n2w 32)))outside_writers Cu eq_refl ltac:(exists(Yac hp(n2w 32));split;[exact Heap|lia]) (Y8 _ _ _ _ Rest)Seen)as(actual&A&Fit&_)end.
unfold Yn in A;rewrite Mark in A;injection A as<-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End Qahn.
Module Qaho.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY QaP QT.
Open Scope N_scope.
Import QJ QfN QWg.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:memory t=memory s ->YQM s tx rc h i ->YQM t tx rc h i.
Proof. unfold YQM,YoT;intros E;rewrite E;trivial. Qed.
End Qaho.
Module Qahp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV5 QaQ Qae Qaa Qhu QfN QJ SiteTracker QbY Qb6 QG QaS Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc Qe0 QT QaQ QaM QnG QahT QOn QWg QlY QaP.
Lemma active_transaction_iteration {F}(s:state 64 F):Yam tx_guard s=true ->reached Yeb s YdC(dec_clock s).
Proof.
intros Active;unfold Yam in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma YdYB arr mark(top:word 64)i:w2n arr+16*i<=w2n top ->owned_below(YdS7 arr mark i)top.
Proof.
intros Fit a(j&J& [->| ->]).
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold Ynm;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem YdYC input ctxt s0 k rows d z tx rc mark top i val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yj8 rows ->Yn rows top ->w2n top<=w2n Yy ->reached Yj8 rows Yln d ->w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->evaluate(Yln,d)=(Some(panSem.Return val),z) ->YQM d tx rc mark i ->YQM z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run[A B].
assert(Floor:YaJ(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->YoT d arr mark i ->YoT z arr mark i).
{ intros arr Room Before;apply(YdWj input ctxt s0 k Yj8 rows d z(w2n top)(YdS7 arr mark i)val D ltac:(pose proof receipt_array_cuts;tauto)Sites At Floor Site(YdYB arr mark top i Room)Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End Qahp.
Module Qahq.
Import Qahm Qahn QUV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ Qae QfN QY QJ Qaq SiteTracker QbY Qb6 QQ QG Qah Qak QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc QS9 Qaf QY Qe0 QT Qak QaQ QrM QaM QnG QagH QahE QWg QaP Qahp QahC QahD QeS QnE.
Definition YdYD {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start Yj8 rows ->lreach Yj8 rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yn rows top ->Yn caller mark ->w2n top<=w2n mark<=w2n Yy -> (forall head en last ret i,reached Yj8 rows Yeb head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdC(dec_clock head)Yae en ->Ya en(strlit "index")(n2w i) ->evaluate(Yae,en)=(Some(panSem.Return ret),last) ->YdY2 last mark ->YQM en tx rc mark i ->YQM last tx rc mark(i+1)) /\ (forall head last,reached Yj8 rows Yeb head ->Ya head(strlit "i")(n2w 0) ->evaluate(Yeb,head)=(None,last) ->reached Yj8 rows Yfs last ->lreach Yfs last site caller ->YQM last tx rc mark n ->YQM caller tx rc mark n).
Definition YdYE(args:list(exp 64)):=Some args=List.nth_error Y5k 0 \/Some args=List.nth_error Y5k 1.
Definition YdYF {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller -> ((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->select_args[Var Local key;Var Local(strlit "ntx");Var Local root] ->YJ site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->Yn caller mark ->w2n arr+16*n<=w2n mark ->YoT caller arr mark n.
Theorem YdYG select_args input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdYD select_args start ->YdYF select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in*.
destruct(YdVq input ctxt s0 k block site caller args D Sites At Path Here)as(source&rows&tx&rc&n&top&Pub&Rows&Trail&Tx&Rc&N&_&_&Size&Left&Right&Cap&Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ Rows)as C.
assert(C0:code caller=Yi)by exact(Ydb _ _ _ _ C Trail).
destruct(YdW4 rows caller site args top C0 Trail Here Heap Cap)as(mark' &H&Bounds).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Same:n=count).
{ unfold Ya in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process&Post).
destruct(YsW Yai6(strlit "build_mpt_indexed")Yj8(Seq Yeb Yfs)rows caller site args eq_refl Trail Here)as(head&Prefix&Rest).
pose proof(Y8 _ _ _ _(YAH _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial(seq_left_run Yeb Yfs head))as Loop.
destruct(YdSJ head caller Yeb Yfs site args ltac:(change(~In args[]);auto)Rest Here)as(last&Run&_&Tail).
pose proof(YcpT start head M(reached_trans _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:Ya head(strlit "ntx")(n2w n)).
{ unfold Ya in*;rewrite<-(YjI(strlit "ntx") (Seq Yeb Yfs)head site caller eq_refl Rest);exact N. }
assert(Final:YQM last tx rc mark n).
{ apply(YdY8 Yj8 rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(YdYA last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YN _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(reached_trans _ _ _ _ _ _ Site(active_transaction_iteration u Active))as R.
apply(YdYC input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap(reached_trans _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A&B).
destruct Choices as[(-> &_)|(-> &_)];unfold Ya in*;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as<-;assumption.
Qed.
Theorem YdYH input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdYD YdYE start ->YdW6 start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(YdYG YdYE input ctxt s0 k D Sites Updates block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End Qahq.
Module Qahr.
Import QUV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ Qae QY QJ Qaq SiteTracker QbY QQ QG Qak QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc QY Qe0 QT Qak QaQ QaM QnG QWg QaP Qahp Qahq QXK Qac.
Definition YdYI {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start Yj8 rows ->lreach Yj8 rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yn rows top ->Yn caller mark ->w2n top<=w2n mark<=w2n Yy -> (forall head en last ret i,reached Yj8 rows Yeb head ->Yam tx_guard head=true ->Ya head(strlit "i")(n2w i) ->i<n ->reached YdC(dec_clock head)Yae en ->Ya en(strlit "index")(n2w i) ->evaluate(Yae,en)=(Some(panSem.Return ret),last) ->YdY2 last mark ->YdXk en tx rc mark i/\YdXl en tx rc mark i) /\ (forall head last,reached Yj8 rows Yeb head ->Ya head(strlit "i")(n2w 0) ->evaluate(Yeb,head)=(None,last) ->reached Yj8 rows Yfs last ->lreach Yfs last site caller ->YQM last tx rc mark n ->YQM caller tx rc mark n).
Definition YdYJ {F}(start:state 64 F):=YdYI YdYE start.
Theorem YdYK {F} select_args(start:state 64 F):mapped start ->YdYI select_args start ->YdYD select_args start.
Proof.
intros M Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound.
destruct(Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound)as(Step&Post).
split;[|exact Post];intros head en last ret i H Active Index Small Body Ix Run Room Pair.
destruct(Step head en last ret i H Active Index Small Body Ix Run Room)as(Layout&Frame).
pose proof(reached_trans _ _ _ _ _ _ Rows H)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ AtHead(active_transaction_iteration head Active))as AtIter.
exact(YdXm en last ret tx rc mark i(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ AtIter Body))Ix Layout Frame Pair Run).
Qed.
Theorem YdYL {F}(start:state 64 F):mapped start ->YdYJ start ->YdYD YdYE start.
Proof. exact(YdYK YdYE start). Qed.
End Qahr.
Module Qahs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QcT QaW Qaq QvA QMe QaQ.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QcT Qav QaW QbX Qwi QvA QaL3 QMe QaL2 Q3G.
Theorem YdYM {F}(start:state 64 F):mapped start -> (forall st ls rt,reached QG.entry_call start indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt ->YcGU(set_locals ls(dec_clock st))) ->YcIm start ->forall st,reached QG.entry_call start setter_body st ->YcGU st.
Proof.
intros M Indexed Witness st Site.
destruct setter_call_origins as(Decl&Parents).
destruct(Ygm _ _ _ Decl Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&Seen&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaR _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];[|discriminate No].
lazymatch type of Seen with reached _ _ ?stmt _=>pose proof(Yc7 _ _ _ _ _(proj1 M)Seen(eq_refl:YcF9(strlit "mpt_set")stmt=true))as Member;pose proof(proj1(List.forallb_forall _ _) (proj1 all_setter_call_classes)stmt Member)as Class;apply Bool.orb_true_iff in Class as[Idx|Other]end.
- pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Idx)as In;rewrite(proj2 all_setter_call_classes)in In.
destruct In as[Eq|[]];injection Eq as K Args;subst.
exact(Indexed u ls rt Seen Enter).
- lazymatch type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>destruct args as[|x[|a[|b[|c[|d rest]]]]];try discriminate Other;destruct x;try discriminate Other;destruct v;try discriminate Other;destruct rest;try discriminate Other;cbn[YcIl]in Other;apply Bool.orb_true_iff in Other as[Oh|Oh];apply bool_decide_spec in Oh;destruct(Witness kind m a b c d u ltac:(auto)Seen)as(h&H&Own);exact(YcIZ u h _ a b c d ls rt(YN _ _(proj1 M)_ _ Seen)H Own Enter)end.
Qed.
End Qahs.
Module Qaht.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX QbW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR QcT QaW QaI Qlv QvA QaQ.
Import Parameters.
Import Qwi QoR QaN QgM.
Import QaX QAT Qlv QcT QaW QbX Qwi QvA QaL1 Quz QaL3 QaKz QaL4.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import Qaw Qah QaM QAr QcQ QaTk QaKz QQ QaL6 Qafp QTl QaUV Q3P QWU QaL4 QaL3 QfN.
Definition YdYN {F}(start s:state 64 F):Prop:=exists h arr n,Ya s(strlit "m")h/\typed_root_handle s h/\Ya s(strlit "slice_arr")arr/\Ya s(strlit "n")(n2w n) /\ n<=2^32/\w2n arr+16*n<=w2n h/\YoT s arr h n/\(0<n ->Y2w start arr).
Theorem YdYO input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall init,reached QG.entry_call start YcIW init ->YdYN start init) ->forall s,reached QG.entry_call start YtR s ->YdYN start s.
Proof.
intros D start Init s Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
remember(clock start-clock s)as fuel eqn:T;revert s Site T.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct indexed_loop_sites as((Dispatch&Parents) &Sites&Route).
destruct(Ygm _ _ _ Dispatch Parents QG.entry_call start s YtR(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as In;rewrite Sites in In;destruct In as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(init&Hit&q&en& [= <-] &Decl&_& <-).
destruct(Init init Hit)as(h&arr&count&H&Tree&A&N&Cap&Room&Values&Key).
inversion Decl;subst;exists h,arr,count;split;[|split;[exact Tree|split;[|split;[|exact(conj Cap(conj Room(conj Values Key)))]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
- inversion Edge;subst.
assert(Run:evaluate(YhA,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 YhA eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as C.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(h&arr&count&H&Tree&A&N&Cap&Room&Values&Key).
assert(Row:reached QG.entry_call start YhA(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
match goal with G:eval before _=Some(ValWord w),NZ:w<>n2w 0|- _=>destruct(lower_true before _ _ _ G NZ)as(ix&up&Ix&U&Lt)end.
change(FLOOKUP(locals before)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya before(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcIS start(dec_clock before)YhA M B eq_refl Row)as(key&K&Kr&_).
destruct(initialized_execution_index_rows input ctxt s0 k D(dec_clock before)s h arr count(w2n ix)Row H Tree A N Iw Lt Cap Room Values(ex_intro _ key(conj Kr(Key ltac:(lia)key K)))Run)as(Tu&Vu).
exists h,arr,count;split;[|split;[exact Tu|split;[|split;[|exact(conj Cap(conj Room(conj Vu Key)))]]]];unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybg key YhA eq_refl _ _ _ Run Logic.I);assumption end.
Qed.
Theorem YdYP input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall init,reached QG.entry_call start YcIW init ->YdYN start init) ->forall st ls rt,reached QG.entry_call start indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt ->YcGU(set_locals ls(dec_clock st)).
Proof.
intros D start Init st ls rt Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _ index_encoder_path(proj1 M)Site)as(row&Row&Path).
destruct(YkM _ _ _ _ _ index_loop_parents(proj1 M)Row eq_refl)as(head&At&Edge).
destruct(YdYO input ctxt s0 k D Init head At)as(h&arr&n&H&Tree&_).
exact(YcIf start head row st h ls rt M(Yaa _ _ _ D)At H(YcIz head h(YcKd head h(structural_typed_handle head h Tree)))Edge Path Enter).
Qed.
End Qaht.
Module Qahu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG SiteTracker QJ Qaf QT QN QU Qah Qab QafC Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo1 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QTl QS9 Qafj Qafe QafJ Qb6 QQ Qafk QaOL QMK Qbd Qd4 Qah QaW.
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Theorem YdYQ input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->Y7y start ->forall entry,reached QG.entry_call start builder entry ->YdQR start entry.
Proof.
intros D start Sites Exec entry At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQT start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdQU start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQy input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdR9 input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdQV start c xs ls(Ydb _ _ _ _(YN _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
exists mark,arr,n;split;[exact Fields|split;[|exact Cap]].
intros Pos key K;destruct(Order Pos)as[Before|Bound];[|exact(Bound key K)].
destruct index_row_after_init_checks as(Closed&Init&_).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:YfA Yeg YcW2 YcW3 builder=false)At)as(p&st&Mark&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcW1 input ctxt s0 k st builder entry D Reach Sub)as(actual&bs&Key&Bs&Earlier).
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord actual))in Key.
rewrite K in Key;injection Key as<-. destruct Table as(record&tab&B&_&_&First&Last&_).
rewrite Bs in B;injection B as<-;lia.
- rewrite Eq;exact(Exec u q c xs ls To Lex Here Enter A).
Qed.
End Qahu.
Module Qahv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qis QaTl QWU QaL1 Qex Qwp Qgh Qak QG QJ Qe0 Qaf SiteTracker QU QT QN Qah Qb6 Qaw QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaht Qahu Qafk QaX QbN QaTv.
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Local Example index_prefix:unique_route[binding_tail;binding_tail]YcIX builder YcIW.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdYR input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->Y7y start ->forall init,reached QG.entry_call start YcIW init ->YdYN start init.
Proof.
intros D start Sites Exec init At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _ index_prefix(proj1 M)At)as(entry&Visit&q&en& [= <-] &Mark&p&u& [= <-] &New&_& <-).
destruct(YdYQ input ctxt s0 k D Sites Exec entry Visit)as(mark&arr&n&Fields&Order&Fit).
pose proof Fields as(Hp&_);pose proof(YN _ _(proj1 M)_ _ Visit)as C.
pose proof(YfE _ _ _ _ C Mark)as Code.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_prefix C Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ installed_index_init Code New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo1 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of At with reached _ _ _ ?st=>set(u:=st)in*end.
destruct(YcIY start u M(Yaa _ _ _ D)At)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals u)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory u a=memory entry a)by(intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia).
destruct(YcgX entry u mark arr n Fields Keys Old)as(Arr&N&V).
destruct Fields as(_&_&_&Small&Space&_).
exists mark,arr,n;split;[exact H|split;[|exact(conj Arr(conj N(conj Small(conj Space(conj V Order)))))]].
apply(join_indexed_root_fields u mark(YcKc u mark Owned));exact(empty_index_root_fields u mark Owned).
Qed.
End Qahv.
Module Qahw.
Import Base.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qahs Qaht Qahv Qafk Qb6 QG QJ Q3G QQ Qah QN QT QvA Qwi.
Local Opaque guestAst evaluate Yi.
Theorem YdYS input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->Y7y start ->YcIm start ->forall st,reached QG.entry_call start setter_body st ->YcGU st.
Proof.
intros D start Sites Exec Witness st Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(YdYM start M(YdYP input ctxt s0 k D(YdYR input ctxt s0 k D Sites Exec))Witness st Site).
Qed.
End Qahw.
Module Qfy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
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
Import QaM Qwt QG Qlc QiZ QCF Quj QAR.
Local Opaque guestAst Yi evaluate.
Import QCu Qcs Qow Q8G QZ.
Import alignment.
Import Parameters.
Import Qai.
Import Qb0 QdP Qkz.
Import SourceSemantics.
Import Qgm Qbv.
Definition YdYT {F}(start:state 64 F):=forall lower,YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb6P s ->exists n,YBo 1 s=Some n.
Lemma YdYU {F}(s:state 64 F)n:YBo 1 s=Some n ->Yoy s.
Proof.
unfold YBo,YcCQ;intro H.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate H;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate H.
cbn[read_frames]in H;destruct(bool_decide(load_table(memory s)rec 16=n2w 0))eqn:K;try discriminate H.
apply bool_decide_spec in K;exists ev,rec;split;[exact E|split;[exact R|]].
unfold Yl;rewrite<-K;apply loaded_word.
Qed.
End Qfy.
Module Qahx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX Qa2 Qax Qa7 Qad Qre Qbe QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QvK QaS ProtectedGlobal.
Import Qdc Qlc Qav Qbt Qbs Qfd QkL QaHK QjN QaHJ Qre Qbe Qab.
Lemma YdYV {F}(s u:state 64 F)name n tail hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached(DecCall name One(strlit "alloc")[Const n]tail)s Yf4 u ->exists d,reached tail d Yf4 u/\memory d=memory s/\Ya d name hp/\ Yn d(Yac hp n) /\w2n hp+w2n n<=w2n(Yac hp n)<=w2n Yy/\code d=Yi.
Proof.
intros C Hp Hi Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?b ?st _ _=>exact(decoder_excluded b st u C(YeI _ _ Yc1i _ _ _ _ _ _ C En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&Lookup&_)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite C in Lookup.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lookup)as(m& [= <-] &Narg& ->).
lazymatch goal with B:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>destruct(Yd8 en fin n rv C Narg B)as(p&At&Room&Bound& -> &Mem&G);assert(Cf:code fin=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C))end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
eexists;split;[exact More|split;[exact Mem|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split;[unfold Yn;cbn[globals set_var set_locals];rewrite G,FLOOKUP_UPDATE;reflexivity|auto]]]].
Qed.
Lemma YdYW {F}(s u:state 64 F)name sh e tail:reached(Dec name sh e tail)s Yf4 u ->exists d,reached tail d Yf4 u/\Yj d=Yj s.
Proof.
intro Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst;eexists;split;[exact More|reflexivity].
Qed.
Lemma YdYX {F}(s u:state 64 F):code s=Yi ->reached(Seq Yf4 Ynw)s Yf4 u ->s=u.
Proof.
intros C Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- destruct(Ya3 _ _ _ _ More)as[(_& ->)|(q&z2&Edge2&Rest)];[reflexivity|];inversion Edge2;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of Rest with reached ?b ?st _ _=>exact(decoder_excluded b st u C(YeI _ _ Yc1i _ _ _ _ _ _ C En eq_refl)Rest)end end.
+exfalso;eapply decoder_excluded;[eapply YN;[exact C|eapply reached_child;[apply reached_root|exact Edge2]]|exact(eq_refl:excludes_site decode_mark Yno Ya1b=true)|exact Rest].
- exfalso;eapply decoder_excluded;[eapply YN;[exact C|eapply reached_child;[apply reached_root|exact Edge]]|exact(eq_refl:excludes_site decode_mark Yno Ynw=true)|exact More].
Qed.
Theorem YdYY {F}(s u:state 64 F)addr:code s=Yi ->YaJ(w2n addr+8)(globals s) ->reached YEb s Yf4 u ->memory u addr=memory s addr/\YaJ(w2n addr+8)(globals u).
Proof.
intros C(hp&H&Low&Hi)Path.
destruct(YdYV s u _ _ _ hp C H Hi Path)as(b&B&Mb&_&Hb&Lb&Cb).
destruct(YdYV b u _ _ _ _ Cb Hb(proj2 Lb)B)as(d&D&Md&Z&Hd&Ld&CodeAtCall).
destruct Lb as(Rb&CapB);destruct Ld as(Rd&CapD);change(w2n hp+256<=w2n(Yac hp(n2w 256)))in Rb;change(w2n(Yac hp(n2w 256))+32<=w2n(Yac(Yac hp(n2w 256))(n2w 32)))in Rd.
change(reached(Seq Ya1n(Dec(strlit "si")One(Const(n2w 0))(Dec(strlit "err_code")One(Const(n2w 0))(Seq Yf4 Ynw))))d Yf4 u)in D.
destruct(Ya3 _ _ _ _ D)as[(Bad&_)|(q&z&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- exfalso;eapply decoder_excluded;[exact CodeAtCall|exact(eq_refl:excludes_site decode_mark Yno Ya1n=true)|exact More].
- lazymatch goal with E:evaluate(Ya1n,d)=(None,?m) |- _=>destruct(YRw d m(Var Local(strlit "z32")) (Const(n2w 32))_ 32 CodeAtCall Z eq_refl ltac:(vm_compute;reflexivity)ltac:(eapply N.le_trans;[exact Rd|apply N.lt_le_incl,w2n_lt])E)as(_&Gz&Mem);assert(Cz:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ E)CodeAtCall))end.
destruct(YdYW _ _ _ _ _ _ More)as(x&X&Fx).
destruct(YdYW _ _ _ _ _ _ X)as(y&Y&Fy).
assert(Cy:code y=Yi)by(exact(eq_trans(f_equal(@code 64 F)Fy)(eq_trans(f_equal(@code 64 F)Fx)Cz))).
destruct(YdYX y u Cy Y).
pose proof(eq_trans(f_equal(@memory 64 F)Fy)(f_equal(@memory 64 F)Fx))as My.
pose proof(eq_trans(f_equal(@globals 64 F)Fy)(f_equal(@globals 64 F)Fx))as Gy.
change(memory y=memory z)in My;change(globals y=globals z)in Gy;split.
+rewrite My,Mem by(left;lia);rewrite Md,Mb;reflexivity.
+rewrite Gy,Gz;eexists;split;[exact Hd|lia].
Qed.
End Qahx.
Module Qahy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHJ Qfd Qbs QaHK Qahx.
Definition YdYZ(p:prog 64):=forall F root(start s u:state 64 F),code start=Yi ->reached root start p s ->reached p s Yf4 u ->reached root start(Seq Yf4 Ynw)u.
Lemma YdYa a b:excludes_site decode_mark Yno a=true ->YdYZ b ->YdYZ(Seq a b).
Proof.
intros X B F root start s u C At Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(decoder_excluded _ _ _(YN _ _ C _ _ At)X T)|].
eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdYb k sh e b:YdYZ b ->YdYZ(Dec k sh e b).
Proof.
intros B F root start s u C At Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|].
inversion E;subst;eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdYc k sh args b:YdYZ b ->YdYZ(DecCall k sh(strlit "alloc")args b).
Proof.
intros B F root start s u C At Path;pose proof(YN _ _ C _ _ At)as Cs.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&st&E&T)];[discriminate Bad|];inversion E;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;lazymatch type of T with reached ?body ?en _ _=>exact(decoder_excluded body en u Cs(YeI _ _ Yc1i _ _ _ _ _ _ Cs En eq_refl)T)end end.
- eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma YdYd:YdYZ(Seq Yf4 Ynw).
Proof. intros F root start s u C At Path;rewrite<-(YdYX s u(YN _ _ C _ _ At)Path);exact At. Qed.
Lemma YdYe:YdYZ(Yh guestFn_main).
Proof. repeat first[exact YdYd|apply YdYa;[reflexivity|]|apply YdYc|apply YdYb]. Qed.
Theorem YdYf {F}(start d c:state 64 F):code start=Yi ->reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached QG.entry_call start Ynw c.
Proof.
intros C At Run;destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(R:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
eapply reached_child;[eapply YdYe;[exact C|exact R|exact Tail]|apply seq_right_run;exact Run].
Qed.
End Qahy.
Module Qahz.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qqp Qdc QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qak Qd4 Qc1 Qeq QdD Qjp QuS.
Definition Ywn(p:prog 64):=List.existsb(fun k=>YcS3 k p)YvF.
Lemma YVj {F} a b(s u:state 64 F)p:Ywn p=true ->List.forallb(YaD Ywn YI1)(functions guestAst)=true ->code s=Yi ->Ywn(Seq a b)=false ->excludes_site Ywn YI1 a=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros Mark Early C Off Clean Path.
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdYg {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->Ywn p=true ->reached QG.entry_call start p u ->exists buf,FLOOKUP(globals u)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals u).
Proof.
intros M Base Mark Path.
assert(Early:List.forallb(YaD Ywn YI1)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[rewrite<-Bad in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YVj YgO _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YVj YnI _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YVj Yn3 _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YVj mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YVj YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTu(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YkB(YlB(w2n buf+64))u).
{ refine(Yom YGr e(w2n buf+64)Ce _ Ywn ltac:(vm_compute;reflexivity)Marks Writes Floor p u T5 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qahz.
Module Qai0.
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
Import QaM Qwt Qav Qbs Qan QmQ Qmo QG Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav.
Import alignment.
Import Qu3 Qan QmQ QaS Qqp Qfd Qahz.
Example fork_sponge_checks:forallb(YaD Ywn YL6)(functions guestAst)=true/\ forallb(YaD Ywn writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdYh {F} a b(s dest:state 64 F)p:code s=Yi ->Ywn(Seq a b)=false ->excludes_site Ywn YL6 a=true ->Ywn p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 fork_sponge_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YdYi {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ywn p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdYh YgO _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdYh YnI _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdYh Yn3 _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybxj entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Yom YGs c(w2n YG)Cc _ Ywn(proj2 fork_sponge_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End Qai0.
Module Qai1.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 Qahz QaKy.
Theorem YdYj {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->Ywn p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaD Ywn YI1)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YVj YgO _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YVj YnI _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YVj Yn3 _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YVj mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YVj YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcIP d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable Ywn ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qai1.
Module Qai2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz.
Import alignment.
Import Qai1 Qii.
Theorem YdYk {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall hdr,YyM start hdr ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
destruct(YdYj start u _ M B Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intro hdr;right;intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End Qai2.
Module Qai3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz Qai0 Qc1 Qan.
Import alignment.
Import Qjp QkH.
Definition YdYl k:=keeps_key YaF YsS(Seq(Ymm k 24)(YcS4 k)).
Example target_allocation_nibble_checks:forallb YdYl YvF=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYm {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists ptr nib,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)YaF=Some(ValWord nib) /\aligned 3 ptr/\w2n nib+64<=w2n ptr/\w2n YG<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
destruct(YdYg start u _ M B Chosen Reach)as(nib&Nib&nbase&NH&NLo&_).
destruct(YdYi start u _ M B Chosen Reach)as(sbase&SH&SLo&_).
unfold Yn in H;rewrite H in NH,SH;injection NH as<-;injection SH as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,nib;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split].
- pose proof((proj1(forallb_forall _ _))target_allocation_nibble_checks key Member)as Q.
rewrite(Yao _ _(proj1 nibble_key_checked) (_,u) (proj1 Mu)Q _ _ Body);exact Nib.
- exact(conj Al(conj NLo SLo)).
Qed.
End Qai3.
Module Qai4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbs Qva QJ Qaf QT QN QY QaCj QvK QaCk Qav QG Qak Qbj Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal QtT QgW.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YdYn {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YCD u/\evaluate(YCD,u)=(Some(panSem.Return ret),v) /\ reached QG.entry_call start YEb last/\Yj last=Yj v/\reached YEb last sys s/\code last=Yi.
Proof.
intros C Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybdp _ _ 13 YpZ main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcSM 13 YpZ main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y91 YEb)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya3 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _ Closed Y91 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y91,x)=(None,_) |- _=>destruct(Ydh x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YCD,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(reached_child _ _ _ _ _ _ From Edge)|split;[exact Frame|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]]].
Qed.
End Qai4.
Module Qai5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs QgN QaI9 QeV QgW QvK.
Definition YdYo(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->YKa p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached Ynw c p u.
Lemma YdYp a b:YKa(Seq a b)=false ->excludes_site YKa YY7 a=true ->YdYo b ->YdYo(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdYq k sh e b:YdYo b ->YdYo(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdYr k sh args b:YKa(DecCall k sh(strlit "alloc")args b)=false ->YdYo b ->YdYo(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _(proj1 header_excludes_system)_ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _(proj1 header_excludes_system)q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YdYs:YdYo(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem YdYt:YdYo YEb.
Proof. repeat first[exact YdYs|apply YdYp;[reflexivity|reflexivity|]|apply YdYr;[reflexivity|]|apply YdYq]. Qed.
End Qai5.
Module Qai6.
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
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHp QaHo QaGu QaVp.
End Qai6.
Module Qai7.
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
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qc6 QaS Qfs Qg2 QtU Qpy QiP.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QcB.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGu QaHH.
Definition YdYu {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaJ(w2n scratch+64)(globals s).
Theorem YdYv {F}(s t:state 64 F)ret:mapped s ->YdYu s ->evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->YdYu t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc1T(Seq(Ymm(strlit "ssz_len_chunk")32)(Seq(Ymm(strlit "ssz_offs")64)Yc1U)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc1T,s))as[r a]eqn:Guard in E.
pose proof(YdJ _(Yb3 2)Yc1T eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YI _ _ _ _ Guard M)as Ma;destruct(YaG(Ymm(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(YaG(Ymm(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c&Second&Tail).
destruct(Ytu a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
set(scratch:=Yac hp(n2w 32))in*;pose proof(YI _ _ _ _ First Ma)as Mb.
destruct(Ytu b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2&Hi2&_&G2).
pose proof(YI _ _ _ _ Second Mb)as Mc.
assert(Floor:YaJ(w2n scratch+64)(globals c))by(exists(Yac scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yao _ _ Yc1W(Yc1U,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(Yqo _(Yts _)YPq(YbJn _)Yc1U eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qai7.
Module Qai8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QmQ Qmo QG Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QmQ Qak Qqp Qfd Qai7 Qd4 Qahz QaHJ.
Theorem YdYw {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->Ywn p=true ->reached QG.entry_call s p u ->YdYu u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaD Ywn YI1)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YVj YgO _ entry u p Mark Early C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YVj YnI _ a u p Mark Early Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YVj Yn3 _ b u p Mark Early Cb eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YVj Yc1a Yc1b c u p Mark Early Cc eq_refl eq_refl T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&Pre&Post&PostSafe&Ex&NoInit&Marks&Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(Yn3,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(YnI,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(YgO,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybxj entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:YdYu c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(64<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbP _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(YdYv(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yaf _ _ Post Yc1b d p u Cz PostSafe T4));exact Sc|].
refine(Yom Yc1b d(w2n scratch+64)Cz _ Ywn ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Yc1b d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End Qai8.
Module Qai9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz.
Import alignment.
Import Qai8 QaHJ.
Definition target_ssz_check k:=keeps_key(strlit "ssz_offs")Yc1e(Seq(Ymm k 24)(YcS4 k)).
Example target_ssz_checks:forallb target_ssz_check YvF=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdYx {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord scratch) /\w2n scratch+64<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
destruct(YdYw start u _ M B Zero Chosen Reach)as(scratch&Word&hs&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct workspace_path_checks as(_&_&ClosedSSZ&_).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yao _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qai9.
Module QaiA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaGq QfC Qa01 QaHA QaH6 QaHB QLW QaHC QaHN Qgt QaVl.
Definition YdYy input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists entry last ret,memory entry addr=cell/\reached QG.entry_call start Yc1t entry/\ evaluate(Yc1t,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\ Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\ FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn entry si/\ YaBx entry base input 0(Yy6 input) /\ w2n scratch+32<=w2n base/\w2n base+Yy6 input+8<=w2n si/\w2n si<=w2n Yy/\Yy6 input<=134217712.
Theorem YdYz input(start s t:state 64 HostMemory)base scratch addr ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->YdYy input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Low Below Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YckU input base addr en z val C Hp Fit Below Al Oracle Host Dom Call)as Keep end.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaMt input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact Keep|];split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End QaiA.
Module QaiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qsg Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE Qa38 QaHF QaF7 QjN QkL Qsg QaHG QaHK QaHL QaHH Qah Qaw QtQ Qog Qty Qbs QaHO QUd QaiA QaVo.
Theorem YdZ0 input(start s t:state 64 HostMemory)base scratch addr ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YdYy input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Gap Below Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaG Y8r YRI s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YRI a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc1P(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
rewrite<-(Yckm s a scratch addr(proj1 Ms)Sc Gap Pre).
exact(YdYz input start a t base scratch addr ret M Ra ltac:(unfold Yn;rewrite(Yc1O s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc1O s a _(proj1 Ms)Pre);exact Sc)ltac:(lia)Below Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YdZ1 input(start s t:state 64 HostMemory)base scratch addr:mapped start ->reached QG.entry_call start Yf4 s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yf4,s)=(None,t) ->YdYy input start t base scratch addr(memory s addr).
Proof.
intros M Site Hp Sc Gap Below Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Ybrl L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(YdZ0 input start en u base scratch addr rv M At Hp Sc Gap Below Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
Theorem YdZ2 input ctxt s0 k s t base scratch addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->YdYy input(set_clock k s0)t base scratch addr(memory s addr).
Proof.
intros D At Run Hp Sc Gap Below;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(Yc1q start s Yf4 M Base eq_refl At)as(hp&Ptr&_&Fit&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1p HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybs6 _ _ _ D))).
exact(YdZ1 input start s t base scratch addr M At Hp Sc Gap Below Fit(Yc1z _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajf _ _ _ _ At)(YamC guestAst _ s0 D))Run).
Qed.
End QaiB.
Module QaiC.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaM QgI Qac Qad Qae Qaa Qgt Qgr QtK.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHP QUd QfC QaHk QaHl Qad Qac QaiA.
Definition YdZ3 input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in let np:=(base+n2w 18)%w in exists b z n ret,memory b addr=cell/\reached QG.entry_call start YZl b/\ evaluate(YZl,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\ Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\ FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn b pl/\ w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yy/\ YaBx b np input 18(w2n n).
Theorem YdZ4 input(start final:state 64 HostMemory)base scratch addr cell:mapped start ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->YdYy input start final base scratch addr cell ->YUG input=62/\YdZ3 input start final base scratch addr cell.
Proof.
intros M AddrLo AddrHi(en&last&ret&Incoming&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(Yy6 input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yq;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc1x input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc3o start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc3q start alloc done1 scratch(base+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yq;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaBx b(base+n2w 18)%w input(Y6s input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yq;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc3r input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3 ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[rewrite Cells3,Cells2,Cells1 by(try lia;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Yq in Eq by lia;lia);exact Incoming|];split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yn;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
End QaiC.
Module QaiD.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 Qahz.
Theorem YdZ5 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->Ywn p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaD Ywn YI1)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YVj YgO _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YVj YnI _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YVj Yn3 _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YVj mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YVj YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFl d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable Ywn ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QaiD.
Module QaiE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz.
Import alignment.
Import QaiD Qd4.
Theorem YdZ6 {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
destruct(YdZ5 start u _ M B Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End QaiE.
Module QaiF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ Qaf QT QN QvK QG QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbb QtV Qag ProtectedGlobal QtT QgW QuS QaRl Q8s QUd.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import Qai2 Qii QaS QaRm Qai3 Qan Qc1.
Theorem YdZ7 {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->List.In key YvF ->exists p last nib, (forall hdr,YyM start hdr p) /\ FLOOKUP(globals last)YaF=Some(ValWord nib) /\ w2n nib+64<=w2n p/\ w2n YG<=w2n p/\ YaJ(w2n p+24)(globals last) /\ reached YEb last sys s/\ FLOOKUP(globals s)key=Some(ValWord p) /\ forall q probe,reached QG.entry_call start q probe ->memory probe p=memory last p ->YUm probe p.
Proof.
intros M Base Site K;destruct(YccF start s(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(YccB start u v key ret K M Base At Run)as(p&hi&Ptr&Al&Fit&Bytes&Flag).
destruct(YdYm start u v key ret K M Base At Run)as(q&nib&Q&Nib&_&Lo&Sp).
rewrite Ptr in Q;injection Q as<-.
destruct(YcS7 start u v key ret K M Base At Run)as(q&Q&_&Room).
rewrite Ptr in Q;injection Q as<-.
pose proof(f_equal(@globals 64 F)Frame:globals last=globals v)as G.
destruct(YdYk start u v key ret K M Base At Run)as(q&Q&Ordered).
rewrite Ptr in Q;injection Q as<-.
exists p,last,nib;split;[exact Ordered|];rewrite G;split;[exact Nib|split;[exact Lo|split;[exact Sp|split;[exact Room|]]]];split;[exact From|split].
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals last=globals v);exact Ptr. }
intros q probe Visit Kept;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YccC v probe p hi Al Fit(YN _ _(proj1 M)_ _ Visit));[| | |exact Bytes|exact Flag].
- rewrite D,(YbH _ _ _ _ At),(YbH _ _ _ _ Visit);reflexivity.
- rewrite B,(QUd.reached_byte_order _ _ _ _ At),(QUd.reached_byte_order _ _ _ _ Visit);reflexivity.
- rewrite Kept;exact(f_equal(fun z:state 64 F=>memory z p)Frame).
Qed.
Corollary Y6U {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists last nib, (forall hdr,YyM start hdr ptr) /\ FLOOKUP(globals last)YaF=Some(ValWord nib) /\ w2n nib+64<=w2n ptr/\ w2n YG<=w2n ptr/\ YaJ(w2n ptr+24)(globals last) /\ reached YEb last sys s/\ forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory last ptr ->YUm probe ptr.
Proof.
intros M Base Site Target;destruct(YcSL start s ptr(proj1 M)Site Target)as(k&Member&Global).
destruct(YdZ7 start s k M Base Site Member)as(p&last&nib&Ordered&Nib&Lo&Sp&Room&Path&Ptr&Read).
rewrite Global in Ptr;injection Ptr as<-;exists last,nib;auto 10.
Qed.
End QaiF.
Module QaiG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QtV Qag ProtectedGlobal QtT QgW QuS.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import Qii QaRm Qan Qai4.
Import SourceSemantics.
Import QaiE Qd4 QaiF.
Theorem YdZ8 {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->w2n YG<=w2n ptr/\(forall hdr,YyM start hdr ptr) /\ (forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr).
Proof.
intros M Base Site Target;destruct(Y6U start s ptr M Base Site Target)as(last&nib&Ordered&_&_&Sp&_).
split;[exact Sp|split;[exact Ordered|]].
destruct(YcSL start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdYn start s(proj1 M)Site)as(u&v&rv&post&At&Run&Visit&Frame&From&Cl).
destruct(YdZ6 start u v key rv K M Base At Run)as(q&Q&Order).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as<-;exact Order.
Qed.
End QaiG.
Module QaiH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QmQ Qmo QG Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QmQ Qak Qqp Qfd QaHJ QaHr Qd4 Qahz QaHs.
Theorem YdZ9 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->Ywn p=true ->reached QG.entry_call s p u ->Yc4G u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaD Ywn YI1)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YVj YgO _ entry u p Mark Early C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YVj YnI _ a u p Mark Early Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YVj Yn3 _ b u p Mark Early Cb eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YVj Yc1a Yc1b c u p Mark Early Cc eq_refl eq_refl T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&_&_&_&Ex&NoInit&Marks&Pure);destruct length_path_checks as(Pre&Post&PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(Yn3,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(YnI,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(YgO,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybxj entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc4G c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbP _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(Yc4J(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yaf _ _ Post Yc1b d p u Cz PostSafe T4));exact Sc|].
refine(Yom Yc1b d(w2n scratch+32)Cz _ Ywn ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Yc1b d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaiH.
Module QaiI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz.
Import alignment.
Import QaiH QaHs QaHJ.
Definition target_ssz_check k:=keeps_key(strlit "ssz_len_chunk")Yc1e(Seq(Ymm k 24)(YcS4 k)).
Example target_ssz_checks:forallb target_ssz_check YvF=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdZA {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
destruct(YdZ9 start u _ M B Zero Chosen Reach)as(scratch&Word&hs&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct length_path_checks as(_&ClosedSSZ&_).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yao _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End QaiI.
Module QaiJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ Qaf QT QN QY QvK QG Qaw QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbb QtV Qag ProtectedGlobal QtT QgW QuS QaRl Q8s QUd.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QaS QaRm Qac Qah Qai4 Qai5 Qahx Qai9 QaHI QaHJ QjN.
Import SourceSemantics.
Import QaiI QaHs QaHr Qae QaiB QaiC QUd.
Theorem YdZB input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists d c base scratch,reached QG.entry_call start Yf4 d/\evaluate(Yf4,d)=(None,c) /\ reached Ynw c sys s/\Yn d base/\w2n scratch+64<=w2n ptr/\w2n ptr+8<=w2n base/\ (exists buf,FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) /\w2n buf+32<=w2n ptr) /\YdZ3 input start c base scratch ptr(memory d ptr) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory d ptr ->YUm probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(YcSL start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdYn start s(proj1 M)Site)as(u&v&rv&last&At&Run&Visit&Frame&From&Cl).
pose proof(f_equal(@globals 64 _)Frame:globals last=globals v)as G.
pose proof(path_mapped _ _ _ _ M Visit)as Ml.
destruct(YdYt _ YEb last last s sys Ml(reached_root _ _)From eq_refl)as(d&c&To&Dec&Rest).
pose proof(reached_trans _ _ _ _ _ _ Visit To)as Rd.
destruct(YccB start u v key rv K M Base At Run)as(p&hi&Ptr&Al&Fit&Bytes&Flag).
assert(P:p=ptr).
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),G,Ptr in Global;now injection Global. }
subst p;destruct(YcS7 start u v key rv K M Base At Run)as(q&Q&_&Floor);rewrite Ptr in Q;injection Q as<-.
destruct(YdYx start u v key rv K M Base(Yc1Z _ _ D)At Run)as(q&scratch&Q&S&Low);rewrite Ptr in Q;injection Q as<-.
assert(Fl:YaJ(w2n ptr+8)(globals last))by(rewrite G;destruct Floor as(hp&H&L&F);exists hp;split;[exact H|lia]).
destruct(YdYY last d ptr Cl Fl To)as(Md&hp&Hp&Bnd&_).
destruct workspace_path_checks as(_&_&Closed&_).
assert(Sd:FLOOKUP(globals d)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite(proj2(Yaf _ _ Closed YEb last Yf4 d Cl ltac:(vm_compute;reflexivity)To)),G;exact S).
pose proof(YdZ2 input ctxt s0 k d c hp scratch ptr D Rd Dec Hp Sd ltac:(lia)Bnd)as WB.
destruct(YdZ4 input start c hp scratch ptr(memory d ptr)M ltac:(lia)Bnd WB)as(_&View).
destruct(YdZA start u v key rv K M Base(Yc4I _ _ D)At Run)as(q&buf&Q&Buf&Bounds);rewrite Ptr in Q;injection Q as<-.
destruct length_path_checks as(_&KeepBuf&_).
assert(Dbuf:FLOOKUP(globals d)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(proj2(Yaf _ _ KeepBuf YEb last Yf4 d Cl ltac:(vm_compute;reflexivity)To)),G;exact Buf).
assert(Cbuf:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(Yao _ _ KeepBuf(Yf4,d) (proj1(path_mapped _ _ _ _ M Rd))eq_refl _ _ Dec);exact Dbuf).
exists d,c,hp,scratch;split;[exact Rd|split;[exact Dec|split;[exact Rest|split;[exact Hp|split;[exact Low|split;[exact Bnd|split;[exists buf;auto|split;[exact View|]]]]]]]].
intros q probe Reach Keep;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YccC v probe ptr hi Al Fit(YN _ _(proj1 M)_ _ Reach));[| | |exact Bytes|exact Flag].
- rewrite Dom,(YbH _ _ _ _ At),(YbH _ _ _ _ Reach);reflexivity.
- rewrite Endian,(QUd.reached_byte_order _ _ _ _ At),(QUd.reached_byte_order _ _ _ _ Reach);reflexivity.
- rewrite Keep,Md;exact(f_equal(fun z:state 64 _=>memory z ptr)Frame).
Qed.
End QaiJ.
Module QaiK.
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
Import QU QiB QaM QaX QaN Qa2 Qa7 Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QdV Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qly QaZ Qaa QU.
Import asm.
Import QaC QxR QdV.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Qaa QdV Q3a Q2t Q5i QaGY QaGZ Q1U Qly QgI QaGa.
Definition YdZC keys(p:prog 64):=forall F(s t:state 64 F)pl scratch addr,mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->YbzC s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t addr=memory s addr.
Lemma payload_protects_upper keys off e:0<off<136 ->YdZC keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybr _ _ _ _ Put))|].
eapply(YtE s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybj _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->YdZC keys(panLang.Store(YbzE off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybr _ _ _ _ Put))|].
destruct(Yvb _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(YbzE off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbzE;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yac0 _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->YdZC keys p.
Proof. intros H F s t pl scratch addr M _ _ _ _ _ E;pose proof(YdJ _(Yb3 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs addr)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaN.framed k x=true) ->YdZC keys x ->YdZC keys y ->YdZC keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch addr M P Sc Before Fit W E;destruct(Ya5 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch addr M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaN.Ybg k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbzC u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch addr(YI _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->YdZC(k::keys)body ->YdZC keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch addr M P Sc Below Fit W E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yyk s op args v Ev)as(w& ->).
assert(Wb:YbzC(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch addr M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Theorem YdZD:YdZC[]YbzG.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|apply payload_protects_upper;lia|apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|apply payload_readonly;vm_compute;reflexivity].
Qed.
End QaiK.
Module QaiL.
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
Import QU QiB Qda QaM QaX Qa2 Qax Qa7 Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QeM QaO QdV Qlg Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ Qaa QU.
Import asm.
Import QxR QdV.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa QdV Q3a Q2t Q5i QaGY QaGZ Q1U QgI QaGb.
Definition YdZE(p:prog 64):=forall F(s t:state 64 F)pl addr ret,mapped s ->Ya s(strlit "pl")pl ->w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Lemma payload_return_base:YdZE(panLang.Return(loc "pl")).
Proof. intros F s t pl addr ret M P Below Fit E;pose proof(Yvs _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as<-;apply YOg in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl addr:mapped s ->Ya s(strlit "pl")pl ->w2n addr<=w2n pl ->0<off<136 ->w2n pl+136<dimword 64 ->evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl/\memory t addr=memory s addr.
Proof.
intros M P Below O Fit Put;split;[unfold Ya;rewrite(proj1(Ybr _ _ _ _ Put));exact P|].
apply(YtE s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybj _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->YdZE p ->YdZE(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl addr ret M P Below Fit E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&End).
destruct(payload_upper_step off e s u pl addr M P Below Off Fit Put)as(Pu&W).
destruct(Tail F u t pl addr ret(YI _ _ _ _ Put M)Pu Below Fit End);split;congruence.
Qed.
Example installed_payload_upper:YdZE YbzJ.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Lemma YdZF:YdZE YbzK.
Proof.
intros F s t pl addr ret M P Below Fit E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Rest);destruct(Yc4 _ _ _ _ _ _ Rest)as(v&Put2&Bind).
destruct(payload_upper_step 32 _ s u pl addr M P Below ltac:(lia)Fit Put)as(Pu&Wu);pose proof(YI _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl addr Mu Pu Below ltac:(lia)Fit Put2)as(Pv&Wv);pose proof(YI _ _ _ _ Put2 Mu)as Mv.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbzB st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YbzJ,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YI _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl addr ret Mb Pb Below Fit Tail)as(Eq&W).
split;[exact Eq|change(memory last addr=memory s addr);rewrite W;change(memory z addr=memory s addr);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End QaiL.
Module QaiM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX Qg2 QtU QcA Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q4g Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaiK QaiL QaGc.
Theorem YdZG {F}(start s t:state 64 F)pl scratch hp addr ret:mapped start ->reached QG.entry_call start Ybz7 s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr<=w2n pl ->Yn s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->evaluate(Ybz7,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yhh _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YdZD F s pre pl scratch addr Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G&W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YbyZ,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Ybz5 start st z val hp M Mb Visit Hb ltac:(lia)Call addr ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pb]);destruct(YdZF F bound last2 pl addr ret(path_mapped _ _ _ _ M Rc)P ltac:(lia)Small Body)as(Out&End)end.
destruct(YsJ _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z addr=memory s addr);rewrite Keep;change(memory b addr=memory s addr);rewrite<-Mem;exact W].
Qed.
End QaiM.
Module QaiN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qax Qa7 Qad Qam Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaK QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV QfV Qbf Qa6l.
Import Q3a Q2t Q5i Q1U QgI QaGc QaGZ QaGY Qgr QUd QaW7.
Import GasLimit.
Import QaiM.
Theorem YdZH {F}(start s t:state 64 F)raw pl scratch addr ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n pl ->w2n pl<=w2n Yy ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t addr=memory s addr.
Proof.
intros M Site P Hp Sc Below Gap Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbyP tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaG YbyP tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(YdJ _(Yt3 3)YbyP eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YI _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn a h)in Ptr;unfold Yn in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yac pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaN.Ybg(strlit "p")YbyP eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(Yc4 _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybj b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&Other).
destruct(Ybr _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start Ybz7 u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Su).
assert(Ru:Ya u(strlit "p")raw)by(unfold Ya;rewrite L;exact Raw).
assert(Old:memory u addr=memory s addr).
{ rewrite Other by(intro Eq;subst;lia);change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun m=>m addr)(f_equal fst Data:memory a=memory s)). }
destruct(YdZG start u end_ pl scratch(Yac pl(n2w 136))addr ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)ltac:(lia)ltac:(unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv&W).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yey in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|exact(eq_trans W Old)].
Qed.
End QaiN.
Module QaiO.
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
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLT QaLU QaGj QLW Qac Qa4 ProtectedGlobal.
Import GasLimit.
Import QaLV QaH3 Qgr QaiN.
Theorem YdZI {F}(start s t:state 64 F)si pl scratch raw n addr ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Site Si H Sc Low Old Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJo _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y4X pl)+32=w2n pl)by(apply YcJn;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(YdZH start entry z raw pl scratch addr val M Visit eq_refl H Sc ltac:(lia)ltac:(lia)Hi Call)as(_&Written).
destruct(YcJl start entry z pl(Y4X pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybj inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybr _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6)YcJg eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybzf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Frame:memory last addr=memory u addr).
{ apply(Yc0q F start u last si addr scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|left;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last addr=memory s addr);rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End QaiO.
Module QaiP.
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
Import QN QT QU Qaa QaM Qda Qbg QJ QQ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI QaHM Qac Qad Qae QaGk Qaa Qgr QtK.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qad QaW6 QaGj QaM QcA QaGl QgI QaHM Qac.
Local Opaque guestAst evaluate_decls.
Import QaiO QaiC.
Theorem YdZJ input start final base scratch addr cell:mapped start ->YdZ3 input start final base scratch addr cell ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->memory final addr=cell.
Proof.
intros M(s&t&len&ret&Incoming&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)Low Old BaseHi.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yac si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Yc1r _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yyk _ _ _ _ V0)as(lo& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yyk _ _ _ _ V1)as(vh& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yyk _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YclJ start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(Yhh _ _ _ _ Ybzn _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybzm b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybzd=Some[ValWord raw;ValWord n]).
{ cbn[Ybzd extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yn c pl)by(unfold Yn;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yy)with 2952790016 in BaseHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(YdZI start c t2 si pl scratch raw n addr ret M Rc Sic Hc ScC Low ltac:(lia)Sep Cap Size Args Ec)as W.
rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2),W,Keep by lia;exact Incoming.
Qed.
End QaiP.
Module QaiQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG Qaw QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU ProtectedGlobal QtT QgW Q8s.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QaRm Qah Qai4 QjN.
Import SourceSemantics.
Import Qae QaiJ QaiP QaHL.
Theorem YdZK input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists d c base scratch,Yn d base/\w2n ptr+8<=w2n base/\FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr/\reached QG.entry_call start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached Ynw c sys s/\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory c ptr ->YUm probe ptr).
Proof.
intros D start Site Target.
destruct(YdZB input ctxt s0 k s ptr D Site Target)as(d&c&hp&scratch&Rd&Dec&Rest&H&Low&Before& (buf&Buf&Bound) &View&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Yc1q start d Yf4 M(Yaa _ _ _ D)eq_refl Rd)as(h&Ptr&_&Fit&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YdZJ input start c hp scratch ptr(memory d ptr)M View ltac:(lia)Before Fit)as Frame.
exists d,c,hp,buf;split;[exact H|split;[exact Before|split;[exact Buf|split;[exact Bound|]]]];split;[exact Rd|split;[exact Dec|split;[exact Rest|]]];intros q probe At Word;apply(Test q probe At);exact(eq_trans Word Frame).
Qed.
End QaiQ.
Module QaiR.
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
Import QN QT QU QaM Qbg QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QaHS QQ QtU QaHU Qg2 QaB Qar.
Import Parameters.
Import QaB ProtectedGlobal.
Import alignment.
Import QaHR QaHS QaVy QmQ Qag.
Local Opaque guestAst evaluate functions.
Import QaVz QkH QaW0 Qbd QaNS.
Theorem YdZL {F}(s u:state 64 F)p si pl high st pad out:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->reached QaHR.attempt_validation s p u ->Yeg p=true ->exists v,reached QaHS.headers_after v p u/\mapped v/\Yqp v high st pad out/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp&fp&sp&P&O) & (other&Ptr&Floor&Cap) &St&Pad&Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YclG s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YclE en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
split;[etransitivity;[exact(Yao _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yao _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yao _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
intros a Lst Lpad High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QaiR.
Module QaiS.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QQ QaZ Qaa QZ QJ QaNL.
Import alignment.
Import QaNS QaNT Qbs Qav Qbd QaVS Qhz.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:code s=Yi ->Yeg p=true ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(pc&b&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Import QaWK.
Theorem YdZM {F}(s u:state 64 F)si n m low high st pad out p:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Yl s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yl s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->low<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcR8(strlit "nodedb"))s p u ->Yeg p=true ->exists z,reached YcRM z p u/\mapped z/\Yqp z high st pad out/\ (forall a,low<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\ (forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Bound Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc&ls&rt&ret&t&Site&Run&Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcRL s t si 40 n low high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q&ls2&rt2&rv&last&Call&End&Tail).
destruct(YcRL b last si 56 m low high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)as(Mz&Wz&Kept&Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End QaiS.
Module QaiT.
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
Import QaM QgI Qac QaB Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN QaHn Qah Qaw QaHs Qag QaZ QaUv QaUw QaI9 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUx QaHq QaV0 QcB Qan Qar QaV5 QkH Qag QaB QaVR QaVL QaVS QaVT Qbd Qd4 QaHQ QaZ1 Qgn QaVw Qmf.
Theorem YdZN input ctxt s0 k d c p u addr base buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->Yeg p=true ->Yn d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr -> (forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->exists si pl fin key b,memory b addr=memory c addr/\w2n addr+16<=w2n si/\Yis start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwV(memory b)pl/\YciV b pl fin/\YZ b/\Yb5 b YcZ YcY YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycio input ctxt s0 k d c D At Dec)as(base0&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
unfold Yn in Hbase,Hp;rewrite Hbase in Hp;injection Hp as<-.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
pose proof Hbase as Hp;unfold Yn in Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yciv c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YcjB _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
rewrite Buf in Sc;injection Sc as<-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(YclC start d Yf4 M Base(YHD _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yn in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwX input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwY(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YciW c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFo start d Yf4 M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Yf4,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaf _ _(proj1 mpt_scratch_checks)Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+destruct(Ychl input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ychl input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
Qed.
End QaiT.
Module QaiU.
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
Import QN QT QU Qaa QaM QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN Qah Qaw QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVL Qbd QaW0 QaWJ QaWL Qa6 QaNS QaZ2 QY Qahy QaiG QaiQ QfE QgW QaW QaiR QaiS QaiT Q8s Qii.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example decoded_path_to_initialized_tail:YfA Yeg YKa YP4 Ynw=true/\Ye1 Yeg Ynw=[Yev].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdZO input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists u si pl(fin bs:word 64),reached QG.entry_call start Yev u/\reached Yev u sys s/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\ memory u si=Word pl/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\ YaJ(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs/\(forall hdr,YyM start hdr ptr) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory u ptr ->YUm probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YdZ8 start s ptr M(Qaw.Yaa _ _ _ D)Site Target)as(Sp&Ordered&HashOrder).
destruct(YdZK input ctxt s0 k s ptr D Site Target)as(d&c&base&buf&Hp&Before&Buf&Below&At&Run&AfterDecode&Test).
pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed&_&Bad).
destruct decoded_path_to_initialized_tail as(Safe&Unique).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 Mc)Safe Bad AfterDecode)as(q&u&Mk&Suffix&From).
pose proof(Yc7 Yeg Ynw c u q(proj1 Mc)Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(YdZN input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)as(si&pl&fin&key&b&Old&PtrSi&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YdZL v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia)ltac:(lia)B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(YdZM db u si n m(w2n ptr)_ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycwb z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(YdYf start d c(proj1 M)At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(reached_trans _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End QaiU.
Module QaiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qg1 QhI Qii QfN Qan QaXJ QaVL QaXL QgP Qd4 QaZ1 QaZ3 QaiU Q8s.
Theorem YdZP input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists h hdr si pl key bs arr n,w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\(forall hdr,YyM start hdr ptr) /\(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory h ptr ->YUm probe ptr) /\reached QG.entry_call start Yy7 h/\ reached Yy7 h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcO h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YcwV(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoT h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdZO input ctxt s0 k sys ptr D Root Target)as(st&si0&pl0&cap0&bs0&Reach&From&Si0&Pl0&_&Sp&PtrSi&_&_&_&_&_&Ordered&Test).
destruct(YcU8 input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycoe input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycwc input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycoq st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
unfold Ya in Si0;rewrite Si in Si0;injection Si0 as<-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(YqT st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycom st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QaiV.
Module QaiW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QgW QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qdf QcN Qhp Qep Qbs Qac Qak QeV QhI Qan QaI Qi6 Qcw QaZH QaZI QaiV Q8s.
Theorem YdZQ input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcO out hp/\reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YUm probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZP input ctxt s0 k sys ptr D Root Target)as(h&hp&si&pl&key&bs&arr&n&Sp&PtrSi&Ordered&Test&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(Ycx7 input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yn in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaR _ _(proj1 header_excludes_system)YgG(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YgG,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(At:reached QG.entry_call start YgG entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(Yas _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(Ycx4 input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])Sp ltac:(lia) (Ordered hp)Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(YcpA entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|split;[exact(Ycp9 input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(YgG,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs.
+intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End QaiW.
Module QaiX.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QcN Qhp Qac QhI Qan Qar Qjg Qjh QhL QaB QgP QaiW Q8s.
Theorem YdZR input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out(si pl bs hp:word 64),YZ out/\YaJ(w2n hp)(globals out) /\YcO out hp/\reached QG.entry_call start Yn2 out/\reached Yn2 out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YUm probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZQ input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(out&si&pl&bs&hdr&Floor&Tab&At&End&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip YqJ)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycoo panLang.Skip YqJ out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcrG start out sys hdr lower M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(YcrJ start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yaf _ _(proj1 block_pointer_after_init)Yn2 last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End QaiX.
Module QaiY.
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
Import QT QN Qae Qad QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QmQ Qav Qqp Qdc QaS Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbs QG Qd4 Qfd Qmf QeI Qahz.
Definition YdZS(f:funname):=bool_decide(f=strlit "u256_ws_init") ||YI1 f.
Example workspace_excludes_system_target:List.forallb(YaD Ywn YdZS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdZT {F} b(s u:state 64 F)p:code s=Yi ->Ywn p=true ->reached(Seq YbfS b)s p u ->exists t,evaluate(YbfS,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _ workspace_excludes_system_target YbfS _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem YdZU {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->Ywn p=true ->reached QG.entry_call start p u ->exists ws,Yn(YcC start)ws/\FLOOKUP(globals u)Yiu=Some(ValWord ws) /\YaJ(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;assert(Early:List.forallb(YaD Ywn YI1)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YVj YgO _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YVj YnI _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YVj Yn3 _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YVj mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YVj YD5 _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Me.
change(reached(Seq YbfS after_workspace)e p u)in T5.
destruct(YdZT _ e u p(proj1 Me)Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y2M,a)=(None,e))by(unfold Y2M;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbfW _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yiu=Some(ValWord(n2w 0))).
{ rewrite(YbfX Y2M _ _(proj1 Ma)eq_refl Before),(YbfX YgO entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(YbfU e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YI _ _ _ _ Init Me)as Mf.
refine(Yom after_workspace f(w2n ws+640)(proj1 Mf)_ Ywn ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yac ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaiY.
Module QaiZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz.
Import alignment.
Import QeI QaiY Qd4.
Theorem YdZV {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,Yn(YcC start)out ->w2n out+640<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
destruct(YdZU start u _ M B Zero Chosen Reach)as(idx&Installed&_&h&NH&Bound&_).
unfold Yn in H;rewrite H in NH;injection NH as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;unfold Yn in Installed,Fetch;rewrite Installed in Fetch;injection Fetch as<-;exact Bound.
Qed.
End QaiZ.
Module Qaia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG QQ Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QtV Qag ProtectedGlobal QtT QgW QuS.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QaRm Qai4.
Import SourceSemantics.
Import Qae QaiZ QeI Qd4 QaiF.
Theorem YdZW {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr -> (forall out,Yn(YcC start)out ->w2n out+640<=w2n ptr).
Proof.
intros M Base Zero Site Target;destruct(YcSL start s ptr(proj1 M)Site Target)as(key&K&Global).
destruct(YdYn start s(proj1 M)Site)as(u&v&rv&post&At&Run&Visit&Frame&From&Cl).
destruct(YdZV start u v key rv K M Base Zero At Run)as(q&Q&Order).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as<-;exact Order.
Qed.
End Qaia.
Module Qaib.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdi QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QcN Qbs Qac Qak QeV QhI Qan QaB QgP Qjn QiO QaA Qmf QaZL QaYE QaiX Qaia Q8s.
Theorem YdZX input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcO out hp/\reached QG.entry_call start Ypi out/\reached Ypi out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YUm probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZR input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (hp&fp&sp&P&O) & (floor&Heap&Low&High) &T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&B&Test).
rewrite(proj1 P)in Heap;injection Heap as<-.
pose proof(YdZW start sys ptr M(Yaa _ _ _ D) (YHD _ _ D)Root Target)as Digit.
destruct(YcxD start s Yn2 M(Yaa _ _ _ D) (YHD _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start s M(Yaa _ _ _ D)Visit)as Sc.
change(reached(Seq YKf Ypi)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)YKf _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YKf,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Normal)]]. }
assert(Writes:YcrR en ws)by(exact(YctT start en ws M At W)).
destruct(YcrS en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(YcrT en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(YyA,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qaib.
Module Qaic.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbw QgW QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QcN Qac QhI Qan QaI QaB Qi7 Qiz QiC Qbl QcA QeT Qbw Qag Qc6 Qdd QgP Qaib Q8s.
Theorem YdZY input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcO out hp/\reached QG.entry_call start YAn out/\reached YAn out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YUm probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZX input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (floor&Ptr&Low&High) &Table&Site&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctX start s lower M(Yaa _ _ _ D)Prior Saved Site ltac:(pose proof(Yas _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YctV _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdD _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y6W)Ypi s YAn t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
rewrite(YnB _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(YavD _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylo "execute_block")Ypi,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycpl s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(YqT s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qaic.
Module Qaid.
Import Qab Qda Qai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QgW QbN QaX QG.
Import SourceSemantics.
Import Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qbs Qak QhI Qan QaB QbY QeV Qb9 QaM.
Import extra.
Import Qaic Q8s.
Theorem YdZZ input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcO out hp/\reached QG.entry_call start Yaq out/\reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys/\ w2n YG<=w2n ptr/\w2n ptr+16<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YUm probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdZY input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr&Floor&T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YpB YavI)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yjs entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(p1&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya3 _ _ _ _ R1)as[(Bad&_)|(p2&u2&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?out _ _=>exists out,si,pl,bs,hdr end;split;[exact Floor|split;[exact T|split;[eapply reached_child;[eapply reached_child;[exact At|exact E1]|exact E2]|split;[exact R2|]]]].
split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bs|exact Test]]]]]].
- pose proof(YaR _ _(proj1 header_excludes_system)YavI _ _ sys(YfE _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qaid.
Module Qaie.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QgW QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU QcN Qbs Qac QhI Qan QaI Qar QbY QeV QaYH Qb9 Qcc Qai QCl Quj QaZP.
Import alignment.
Import Qaid Q8s.
Theorem YdZa input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t(hdr bo hp fp sp bs:word 64),reached QG.entry_call start Ytm t/\reached Ytm t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbD hp fp sp/\YcO t hdr/\w2n ptr+16<=w2n bs/\w2n bs<=w2n hdr/\w2n YG<=w2n ptr/\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory t ptr ->YUm probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(YdZZ input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)as(s&si&pl&bs&hdr&Floor&T&At&R2&Front&PtrSi&Gap&PlHi&Below&Bs&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[exact(Yaa _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Yup(Seq Yq9 Ytm))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya3 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yup _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yq9 _ _ sys(YfE _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Yup,_)=(None,_),B:evaluate(Yq9,_)=(None,_) |- _=>destruct(Yctm _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);destruct(YcxP _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
eexists t,hdr,bo,_,fp,sp,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|].
split;[exact R4|split;[exact Bo|split;[exact Low|split;[exact Room|split;[exact Pa|split;[exact Oa|split;[exact Tab|split;[lia|split;[exact Below|split;[exact Front|]]]]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qaie.
Module QHj.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QG2 QaW QbN.
Section UniqueExecution.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Hypothesis closed:forallb(YaD mark outside)(functions guestAst)=true.
Context {F:Type}.
Inductive focused(p:prog 64)(s:state 64 F):prog 64->state 64 F->Prop:= |focus_here:focused p s p s|focus_next q t r u:mark p=false ->YdXE mark outside p=true ->child_run p s q t ->off q=false ->focused q t r u ->focused p s r u.
Lemma YdZb p s a x q t:focused p s a x ->mark a=false ->YdXE mark outside a=true ->child_run a x q t ->off q=false ->focused p s q t.
Proof. intro Path;induction Path;intros;[eapply focus_next;eauto;constructor|eapply focus_next;eauto]. Qed.
Lemma YUw root start p s:code start=Yi -> (forall q u,reached root start q u ->separated mark outside q=true) ->reached root start p s ->off p=false ->focused root start p s.
Proof.
intros C Check At;induction At as[|a x q t Before IH Edge];intros Live;[constructor|].
pose proof(YN _ _ C _ _ Before)as Cx.
assert(P:off a=false)by(destruct(off a)eqn:A;[assert(Dead:off q=true)by(exact(Yy5 mark outside closed _ _ _ _ Cx Edge A));congruence|reflexivity]).
pose proof(Check _ _ Before)as Safe;unfold separated in Safe;destruct(mark a)eqn:Mark.
- assert(Dead:off q=true)by(exact(YdXF mark outside closed _ _ _ _ Cx Safe Edge));congruence.
- exact(YdZb _ _ _ _ _ _(IH P)Mark Safe Edge Live).
Qed.
Lemma YdZc p s q t:focused p s q t ->mark q=true ->code s=Yi ->forall r u,focused p s r u ->mark r=true ->q=r/\t=u.
Proof.
intro A;induction A as[p s|p s a x q t M Choice Edge Live More IH];intros End C r u B Other;inversion B;subst;try solve[congruence|auto].
match goal with E:child_run p s ?b ?y,L:off ?b=false|- _=>destruct(YdXH mark outside closed p s a x b y C Choice Edge E Live L)as[Eq St];subst end.
eapply IH;[exact End|exact(YfE _ _ _ _ C Edge)|eassumption|exact Other].
Qed.
Theorem YdZd root(start:state 64 F)p s t:code start=Yi ->Ye1(fun a=>negb(separated mark outside a))root=[] ->mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros C Static Mark A B.
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(separated mark outside a)eqn:Q;[reflexivity|].
assert(Bad:negb(separated mark outside a)=true)by(now rewrite Q).
pose proof(Yc7(fun z=>negb(separated mark outside z))_ _ _ _ C V Bad)as In;rewrite Static in In;contradiction. }
assert(Live:off p=false)by(destruct p;cbn[off excludes_site];rewrite Mark;reflexivity).
exact(proj2(YdZc _ _ _ _(YUw _ _ _ _ C All A Live)Mark C _ _(YUw _ _ _ _ C All B Live)Mark)).
Qed.
End UniqueExecution.
End QHj.
Module QkP.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import QG2 QHj QG Qb8 QPJ.
Theorem YeT {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YaM s ->reached QG.entry_call start YaM t ->s=t.
Proof. intros C A B;destruct beacon_unique_check as[Closed Static];exact(YdZd _ _ Closed QG.entry_call start YaM s t C Static eq_refl A B). Qed.
End QkP.
Module Q5j.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qbs Qac QhI QaI QbY QeV QhY Qb8 QjC QgC Qaie Q8s.
Theorem YU1 input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b,reached QG.entry_call start YaM b/\reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\ (forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory b ptr ->YUm probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(YdZa input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&bs&At&From&Bo&Low&Room&P&O&Tab&Before&Below&Front&Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YK3 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(YcxO _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctu start b lower M(Yaa _ _ _ D)Prior Saved Full ltac:(pose proof(Yas _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)YPr _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPr,_)=(None,_) |- _=>destruct(YcxS _ _ _ Mb A(proj1(proj2(proj2 Kept)))H)as(Builder&lo&Limit&Pt&Bt&Kt)end.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfE _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
lazymatch type of End with reached _ ?t _ _=>exists t end;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|split;[exact End|]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kt,Keep;try reflexivity;lia.
Qed.
End Q5j.
Module Q2o.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI QbY Qb8 Q8s QkP Q5j Qab.
Theorem YdZe input ctxt s0 k first lower ptr b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->Ya first(strlit "target")ptr ->lower<=clock first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory first ptr ->YUm probe ptr.
Proof.
intros D start At Hit Frame Target Cut Prior Saved.
destruct(YU1 input ctxt s0 k first lower ptr D(reached_trans _ _ _ _ _ _ At Hit)Target Cut Prior Saved)as(other&Other&Rest&Word).
assert(other=b)by(exact(YeT start other b(evaluate_decls_functions _ guestAst s0 D)Other At));subst other.
intros q probe Reach Eq;apply(Word q probe Reach);rewrite Eq;exact(f_equal(fun st:state 64 _=>memory st ptr)Frame).
Qed.
End Q2o.
