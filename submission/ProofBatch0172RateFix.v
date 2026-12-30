From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0171 ProofBatch0145 ProofBatch0094 ProofBatch0103 ProofBatch0130 ProofBatch0172Heap ProofBatch0172EndRate ProofBatch0172Rate10.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.

Local Opaque Qts.walk Q1e.lwalk QIB.grow QaWw.tier Qb7c.spine HeapPath.spine Q6k.YbFr QbIH.surcharge QbVR.prefix_quote QbVP.deep_quote Qb1b.pool QDW.awalk QdUZ.mwalk.

Import ListNotations.
Module ShortWalk.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav Qbc QbN.
Import Q5e QcE Qf2 QaY.
Import QcJ QPi QdB.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbo9 Qpi.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Base.
Import QaH QdG Qa5 Qay.
Import QhB QQ.
Import Qb3 Q3T Q5e QrJ QaOU Qbbt QbQ0.
Import Qdn QbbJ QbbK Q94 Qbo9 Q23 QaP.
Import QFk QiJ Qh4 Q8C.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QbVA.
Import QdVx QdVy.
Lemma drop_step {F}(s t:state 64 F)r j:evaluate(Yad6,s)=(r,t) ->YmW r=true ->source_work YI Yad6 s=Some j ->j<=15.
Proof.
intros E Rep W;unfold Yad6 in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Yc7j)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as <- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(Ybxy,s))as[[res|]u]eqn:R in E;[|contradiction(YdRv _ _ _ R)].
injection E as <- <-;pose proof(YdRv _ _ _ R)as X;destruct res;try discriminate Rep;contradiction.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as <-;apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Lemma put_step {F}(s t:state 64 F)r j:evaluate(YcER,s)=(r,t) ->YmW r=true ->source_work YI YcER s=Some j ->j<=15.
Proof.
intros E Rep W;unfold YcER in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Yc7j)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as <- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- unfold Yhmh in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E.
destruct(eval s(Ybxz(loc "i")))as[v|]in E;[destruct(_<=?_)in E|];injection E as <- <-;discriminate Rep.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as <-;apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Definition fast_remove_fee(n:N):N:=YayH+60+19*(n+1).
Lemma fast_remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(fast_remove_fee YHd).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YkL(strlit "l")8)(Dec(strlit "p")One(YkL(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0))
(Seq(While remove_guard Yad6)(panLang.Return(Const(n2w 0)))))))(fast_remove_fee YHd)).
by_dec(YayH+50+19*(YHd+1));[unfold fast_remove_fee;fee|].
intros v V _;pose proof(Ycrr s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data & cap & (_ & Nn & _) & _).
pose proof(Yaeb s l 8 _ v L Nn V)as ->.
by_dec(YayH+40+19*(YHd+1));[fee|intros v2 _ _].
by_dec(YayH+30+19*(YHd+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as <-.
by_seq(YayH+20+19*(YHd+1))5;[lia| |intros;by_quote].
lazymatch goal with |-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YaMK _ _ _ _ _(YhYZ(walk_inv n l)remove_guard Yad6 YayH 15 eq_refl _ n y I)).
{ change (YI(While remove_guard Yad6)) with 4;lia. }
intros u m w(i & Eq & Ih & Nh & Eh)Mu G Nz;split;[exact(YgSr(dec_clock u)Mu Eh)|].
split;[exact(drop_step(dec_clock u))|].
intros z r Run Rep;pose proof(YdRw(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as -> by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as -> by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
Definition fast_upsert_fee:N:=150+(19*(YHd+1)+push_fee).
Lemma fast_upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)fast_upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YkL(strlit "l")8)(Dec(strlit "p")One(YkL(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0))
(Seq YRo Ybmn))))fast_upsert_fee);unfold fast_upsert_fee.
by_dec(140+(19*(YHd+1)+push_fee));[fee|].
intros v V _;pose proof(Ycrr s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data & cap & (D0 & Nn & _) & _).
pose proof(Yaeb s l 8 _ v L Nn V)as ->.
by_dec(130+(19*(YHd+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(19*(YHd+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as <-.
lazymatch goal with |-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l /\Ya y(strlit "p")data /\walk_inv n l y n).
{ unfold y,Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YbgM s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw & Py & I).
by_seq(60+19*(YHd+1))(40+push_fee);[lia| |].
- unfold YRo;refine(YaMK _ _ _ _ _(YhYZ(fun u m=>walk_inv n l u m /\Ya u(strlit "p")data)remove_guard YcER 50 15 eq_refl _ n y(conj I Py))).
{ change (YI(While remove_guard YcER)) with 4;lia. }
intros u m w((i & Eq & Ih & Nh & Eh) & Ph)Mu G Nz;split;[by_quote|].
split;[exact(put_step(dec_clock u))|].
intros z r Run Rep;pose proof(YfgZ(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as -> by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+ exfalso;assert(i=n)as -> by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+ exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i & _ & _ & _ & Ey).
pose proof(YIJ YRo eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybl(strlit "l")YRo eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybl(strlit "esz")YRo eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YbgM y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Ybmn;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YVC q "lst_push" _ body ls rt (Yh guestFn_lst_push) Mq En ltac:(vm_cast_no_check(eq_refl(Some(Yh guestFn_lst_push)))))as ->.
split;[apply YatU;vm_cast_no_check(eq_refl true)|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l /\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs & A & Lk & _);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YbgM q _ l n eq_refl Lq2)).
Qed.

Import Qar QG Qab QT4 Qim QnP QNM QakB Qs5 QgM QXE QaZW Qafv QpL QhO QbcO.
Import Qb7v QceO Qbbt QbQ0 extra.
Local Opaque evaluate Yi guestAst source_work.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition fast_remove_body_fee:N:=300+(get20+(get32+(fast_remove_fee YHd+del32))).
Theorem fast_remove_quick(s:state 64 F)rows heap R out acc addr key idx:
Yfd X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
calm s(Yh guestFn_remove_storage_write)fast_remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold fast_remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(fast_remove_fee YHd+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr & Val);clear En B.
lazymatch goal with |-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yl s1=Yl s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(fast_remove_fee YHd+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(YcR8 _ _ _ _ Eu)as(-> & G);clear Eu.
destruct Val as[->|(w & -> & Own)];[cbn[eval]in G;rewrite Ms in G;cbv in G;discriminate G|clear G].
by_dec(220+(get32+(fast_remove_fee YHd+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r & Hr).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows & _) & _) & (_ & _ & _ & Formed & _)).
destruct(Rows rec r Hr)as(Gr & Mr & (B32 & Row & _ & Owned) & _).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as <-.
change(Val(Word(Yv r)))with(ValWord(Yv r)).
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yv r)32)by exact(YaDS s1 s2 _ _ eq_refl eq_refl(YczI s1 heap r 32 M1 Row B32)).
assert(O2:Ywi s2(Yv r)(fun l=>R l 24))by(change(Ywi s1(Yv r)(fun l=>R l 24));refine(YaCd s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:Ycrs s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
clearbody s2;unfold YcyK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yv r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(fast_remove_fee YHd+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2 & Val2);clear En2 Bd2.
lazymatch goal with |-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YD1).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yrf by exact Nk;reflexivity).
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(YrS X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(fast_remove_fee YHd+del32));[lia|by_quote|].
intros u Eu _ _;destruct(YcR8 _ _ _ _ Eu)as(-> & G);clear Eu.
destruct Val2 as[->|(w & -> & Own2)];[cbn[eval]in G;rewrite Ss in G;cbv in G;discriminate G|clear G].
by_seq(40+fast_remove_fee YHd)(130+del32);[lia| |].
- unfold Yb8R;by_drop(fast_remove_fee YHd);[fee|].
intros body3 ls3 rt3 En3;pose proof(YVC s3 "bal_list_remove_idx" _ body3 ls3 rt3 (Yh guestFn_bal_list_remove_idx) M3 En3 ltac:(vm_cast_no_check(eq_refl(Some(Yh guestFn_bal_list_remove_idx)))))as ->.
split;[apply YatU;vm_cast_no_check(eq_refl true)|].
destruct En3 as(vs & Args3 & Look & _).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as <-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look;
[injection Look as <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data & used & slots & Form).
refine(fast_remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YbgM s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold Yb8R in Cl.
destruct(call_none _ _ _ _ Cl)as(b2 & ls3 & rt3 & v3 & z3 & Entry & Body & ->);clear Cl.
pose proof Entry as(vs2 & Args3 & Look2 & _).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as <-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in * end.
assert(Ie3:Yfd X s0 en3 heap rows R out)by(apply(YrS X s0 s3);[reflexivity|exact I3]).
pose proof(Yd6z X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4 & _) & _) & _).
destruct(Rows4 rec r Hr)as(_ & _ & (_ & Row4 & _) & _).
set(w2:=set_locals(locals s3)z3)in *.
assert(R4:ripe w2(Yv r)32)by exact(YaDS z3 w2 _ _ eq_refl eq_refl(YczI z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yv r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yv r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold Yb8S.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(YVC w2 "htab_del" _ b5 ls5 rt5 (Yh guestFn_htab_del) Mu En5 ltac:(vm_cast_no_check(eq_refl(Some(Yh guestFn_htab_del)))))as ->.
split;[apply YatU;vm_cast_no_check(eq_refl true)|].
refine(drop32(set_locals ls5(dec_clock w2))(Yv r)_(YaDS w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs & A5 & Lk & _);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _;reflexivity.
Qed.
End Remove.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Definition fast_add_fee:N:=ensure_fee+(get32+(500+fast_upsert_fee)).
Theorem fast_add_quick s rows heap R out acc addr key idx:
Yfd X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
calm s(Yh guestFn_add_storage_write)fast_add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold fast_add_fee.
by_bind ensure_fee(400+(get32+fast_upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(YbGe s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end. }
split;[apply YatU;vm_cast_no_check(eq_refl true)|].
lazymatch goal with |-calm ?w _ _=>exact(QceO.ensure_calm X w acc addr M Acc eq_refl(YaDS s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(YbGe s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end. }
clear En;lazymatch goal with |-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+fast_upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(YcGw en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry & fin & _ & Run & Fe & _ & Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less & _).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r & Hr) & Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows & _) & _) & (_ & _ & _ & Formed & _)).
destruct(Rows rec r Hr)as(Gr & Mr & (B32 & Row & _ & Owned) & _).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as <-.
change(Val(Word(Yv r)))with(ValWord(Yv r)).
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yv r)32)by exact(YaDS s1 s2 _ _ eq_refl eq_refl(YczI s1 heap r 32 M1 Row B32)).
assert(O2:Ywi s2(Yv r)(fun l=>R l 24))by(change(Ywi s1(Yv r)(fun l=>R l 24));refine(YaCd s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:Ycrs s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yv r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+fast_upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2 & Val2);clear En2 Bd2.
lazymatch goal with |-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YD1).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yrf by exact Nk;reflexivity).
clearbody s3;by_dec(230+fast_upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as <-.
lazymatch goal with |-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yrf by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YD1).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+fast_upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(YcKI _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24 /\Yl u=Yl s4 /\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w & -> & Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>lazymatch type of Eu with context[bool_decide ?P]=>let B0:=fresh in assert(B0:bool_decide P=true)by(vm_cast_no_check(eq_refl true));rewrite B0 in Eu;cbn in Eu end end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less & _);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_ : bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as <-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YD1]]. }
destruct Got as(lw & Rl & Fu & Lu);clear Eu Ru.
unfold add_list;by_bind fast_upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YVC u "lst_upsert_idx" _ b5 l5 r5 (Yh guestFn_lst_upsert_idx) Mu E5 ltac:(vm_cast_no_check(eq_refl(Some(Yh guestFn_lst_upsert_idx)))))as ->.
split;[apply YatU;vm_cast_no_check(eq_refl true)|].
destruct(L2 lw Rl)as(data & used & slots & Form).
pose proof E5 as(vs & A5 & Lk & _);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _.
lazymatch goal with |-calm ?w _ _=>refine(fast_upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YbgM s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma fast_remove_at_entry start z y:mapped start ->reached QG.entry_call start YbX z ->reached YbX z(Yh guestFn_remove_storage_write)y ->
Yayl y ->calm y(Yh guestFn_remove_storage_write)fast_remove_body_fee.
Proof.
intros M0 Rz Ry(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct(YcyJ start z y(proj1 M0)Rz Ry)as(_ & addr & slot & idx & _ & _ & _ & A & S & I & _).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS & _).
pose proof RS as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _)) & _).
destruct AI as(Acc & _ & AS).
exact(fast_remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(YdTi y hp dir _ _ M AS)(YaSZ y hp dir src R X AS)A S I).
Qed.
Lemma fast_add_at_entry start z y:mapped start ->reached QG.entry_call start YbX z ->reached YbX z(Yh guestFn_add_storage_write)y ->
Yayl y ->calm y(Yh guestFn_add_storage_write)fast_add_fee.
Proof.
intros M0 Rz Ry(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct(YaS4 start z y(proj1 M0)Rz Ry)as(_ & addr & slot & idx & nv & _ & _ & _ & A & S & I & _).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS & _).
pose proof RS as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _)) & _).
destruct AI as(Acc & _ & AS).
intros M' Hh;exact(fast_add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(YdTi y hp dir _ _ M AS)(YaSZ y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.

End ShortWalk.
Module ReadFix.
Import ListNotations alignment asm QU Qdz Qdt QfX Qd3 QmR SourceSemantics Qiz QXz QqF QaP.
Import QRB Qb3 Qay QaH Q6m QtJ Base Classical words lemmas string finite_map extra option.
Import mlstring panLang panSem panProps Ast QN QT.
Open Scope N_scope.
Import Qay QaH Qdn Qb6 Qdt Qb3 QJ Qbu Qc2 Qa8 Qam QbbB QaM QU.
Import QzL Qiz QRB Qd3 QtJ Qi2 Qnj Qtx Qqg QCR QDC QazU QwZ QCU.
Import QuR QmQ list finite_map SourceSemantics Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QpJ Q6k Q65.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qws Q5l QuR QcSs HeapWS Qco2.
(* Keep the flat account decoder distinct from the paid witness decoder.
   The former is also used for the copy behind the optional-account guard. *)
Definition seed:=(strlit "decode_account_from_leaf",QcoK.leaf_cost)::QaEP.decoder_rows.
Definition root_map:=List.fold_left(YbaL seed) QcSs.Yjra (YVY seed).
Lemma seed_ok {F} root(start:state 64 F):List.Forall(Ycg root start)seed.
Proof.
constructor;[|apply QaEP.decoder_given].
refine(Qt9.YhB root start "decode_account_from_leaf" _ _ _(Yfu _ _ _ _(@QcoK.account_price F))).
vm_cast_no_check(eq_refl(Some QcoK.leaf_body)).
Qed.
Lemma map_ok {F} root(start:state 64 F):Ykr root start(YaZ root_map).
Proof.
exact(YaEQ root start seed _ _(YaEQ root start seed _ _(YacT root start seed(seed_ok root start)))).
Qed.
Definition root_fee:=Eval vm_compute in HeapPairing.value(YNm root_map(Yh guestFn_ws_storage_root_of)).
Definition copy_fee:=Eval vm_compute in HeapPairing.value(YNm root_map Qbyi.got_rest).
Definition tail_fee:=Eval vm_compute in HeapPairing.value HeapRead.rest_quote.
Definition same_fee:=Eval vm_compute in HeapPairing.value(YaZ YwN(strlit "memeq")).
Lemma root_ok:YNm root_map(Yh guestFn_ws_storage_root_of)=Some root_fee.
Proof. vm_cast_no_check(eq_refl(Some root_fee)). Qed.
Lemma copy_ok:YNm root_map Qbyi.got_rest=Some copy_fee.
Proof. vm_cast_no_check(eq_refl(Some copy_fee)). Qed.
Lemma tail_ok:HeapRead.rest_quote=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Lemma same_ok:YaZ YwN(strlit "memeq")=Some same_fee.
Proof. vm_cast_no_check(eq_refl(Some same_fee)). Qed.
(* Flat insertion work is independent of witness funding. *)
Definition insert_raw:=Eval vm_compute in HeapPairing.value(HeapRows.stride_quote(Yh guestFn_add_storage_write)).
Lemma insert_ok:HeapRows.stride_quote(Yh guestFn_add_storage_write)=Some insert_raw.
Proof. vm_cast_no_check(eq_refl(Some insert_raw)). Qed.
Definition floor_rate:=Eval vm_compute in
 N.max 10000000000000(N.max ((insert_raw-ShortWalk.fast_add_fee+7)/8)((copy_fee+tail_fee+301+55)/56)).
Definition read_fee:=Eval vm_compute in YI YaxI+(root_fee+(YI Y1R+(same_fee+100))).
Definition funded f:=if bool_decide(f=HeapRead.read_name)then Some read_fee else None.
Local Abbreviation pre_quote:=(paid_quote floor_rate(YNm YwN)(YaZ YwN)funded no_mark 60(Yh guestFn_get_pre_tx_storage)).
Definition pre_fee:=Eval vm_compute in HeapPairing.value pre_quote.
Lemma pre_checked:pre_quote=Some pre_fee.
Proof. vm_cast_no_check(eq_refl(Some pre_fee)). Qed.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN root_map QcSs.Yb2t.
Section Prices.
Context {F:Type} (root:prog 64)(start:state 64 F).
Hypothesis Dec:Ycg root start Y25.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Lemma tail_paid:Ych witness_rate root start Y1R tail_fee.
Proof.
exact(QnC.paid_quote_ok _ _ _ _ _ _ _(QcSs.Ygho root start)Env tail_ok).
Qed.
Lemma read_paid:Ych floor_rate root start YaxI read_fee.
Proof.
change read_fee with(YI YaxI+(root_fee+(YI Y1R+(same_fee+100)))).
refine(Qdd2.read_paid root start floor_rate root_fee same_fee tail_fee _
 (YaJn root start root_map(map_ok root start)_ _ root_ok)
 (HeapRead.entry_env root start Dec _ _ _ _ _ Qyy.YaCr same_ok) _ _ (N.le_refl _)).
- intros s R M H;refine(YPG witness_rate floor_rate s Y1R _ _ _ M H(tail_paid s R M H));
  [apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
- apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Lemma pre_paid:Ych floor_rate root start(Yh guestFn_get_pre_tx_storage)pre_fee.
Proof.
refine(HeapRead.quoted root start floor_rate Dec funded _ _ _ pre_checked).
intros f ps b rt n L Q;unfold funded in Q;destruct(bool_decide _)eqn:E;[|discriminate Q].
apply bool_decide_spec in E;subst f;injection Q as <-.
exact(HeapRead.code_paid root start floor_rate _ _ _ read_code read_paid _ _ _ L).
Qed.
End Prices.
Definition components:=Eval vm_compute in
 (YaZ QcSs.Yb2t(strlit "ws_account_leaf"),YaZ QcSs.Yb2t(strlit "decode_account_from_leaf"),
  YNm QcSs.Yb2t Qbyi.got_rest,YaZ QcSs.Yb2t(strlit "ws_get_account_optional"),
  YaZ root_map(strlit "ws_account_leaf"),YaZ root_map(strlit "decode_account_from_leaf"),
  copy_fee,YaZ root_map(strlit "ws_get_account_optional"),root_fee,tail_fee).
End ReadFix.

Module ScanFix.
Import ListNotations Qbkz Qbmo QbkC QbRa Qbyb QmR QXz Q6m option QbbB Qiz QRB QtJ.
Import Qi2 Qtx QCR QDC QwZ QCU QuR QRM Qbqp Q6k QDk QbEW Qbqo Qnj.
Import Qqg QazU Q65 Q6l Q8C List Qbap QbVI Qbs2 Qb7v QceO QcoI Base lemmas.
Import extra string mlstring asm panLang QgF Qct QZZ QaZ Qadi words alignment SourceSemantics Qcw.
Import Qb0 Qas Qem Q49 Qc2 Qdb QlA QYs QdF QfT Qi5 QA5 Qt2 Ql8.
Import QaQ QcQ Qap Qft finite_map alist Qa4 QaL Qbu QCA QaB Ql7 Qtr Q92.
Import Qa8 Qaav Qvq Q6j QI5 Qn2 QqZ QtG QsT QOa QuY Qnw Qde Q9u.
Import QT6 QSx Qxb Qbk QaU QfG QEd Qig Qr6 QTP QUG QQa QRA Qad9.
Import QaDF Qajl QLL QaO Qar Qaz9 QasG QaZq QaYi Qayc Qk1 Basic Ast HostMemory.
Import QG QdC QGn QMc Q91 panSem panProps Qa0 QU QT Qb6 QQ QN Qdt.
Import Qb3 Qmq QHs Qdz Qoy QdG QaH QS9 QVA QTR QfX QpK list QhZ.
Import Qu1 QHX Qml QqF QUn QBx Qpc QXV QxP Qd3 QpJ QvI QeS QJ.
Import Qaa QhQ Qay QbP QaP Qa5 QzL Qat QzC Qah QiJ QbO Qax Classical.
Import Qdn QEW QDr QG1 QvA QaM QhO Qh4 Qab QmQ Qqf QC8 Qac Qam.
Import Qaf QbdZ QbQI QbkD Qbhe Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QKm Qgl.
Import Qgi QhM QbEN Qb0H QaGn QQJ QOT Qbvo Qbbw QaOU Qb0I QbQ9 Qbbt Qb7w.
Import QcAB.
Open Scope N_scope.
Import QcAC HeapWS Qco2 HeapRead HeapRows Qdhv QhU ProtectedGlobal.
Local Definition sys_body:=Yh guestFn_process_unchecked_system_transaction.
Local Opaque evaluate Yi guestAst source_work.
Import QKs.
Definition index_body:=Yh guestFn_idx_start_storage.
Definition add_body:=Yh guestFn_add_storage_write.
Definition remove_body:=Yh guestFn_remove_storage_write.
Definition get_flat:=Eval vm_compute in HeapPairing.value(YaZ YwN(strlit "htab_get")).
Definition flat p:=HeapPairing.value(YNm YwN p).
(* Before the miss path the heap pointer is unchanged. The 32-byte
   record is bought only after get_pre_tx_storage returns. *)
Definition miss_expression:=
 match index_body with
 | Dec _ _ _ (Seq a (Seq b (Seq c (DecCall key sh f args (Seq d q))))) =>
   YI index_body+(1+(flat a+(1+(flat b+(1+(flat c+
    (YI(DecCall key sh f args(Seq d q))+(get_flat+(1+(flat d+(YI(Yq2 true)+
        (ReadFix.pre_fee+flat(Qvd.Yhh true)))))))))))))
 | _=>0 end.
Definition index_raw:=Eval vm_compute in miss_expression.
Lemma miss_price:miss_expression=index_raw.
Proof. vm_cast_no_check(eq_refl index_raw). Qed.
Definition add_raw:=ReadFix.insert_raw.
Definition lean_builder_rate:=Eval vm_compute in N.max ReadFix.floor_rate((index_raw-Ya46+31)/32).
Definition lean_extra:=Eval vm_compute in lean_builder_rate-witness_rate.
Lemma rate_sum:witness_rate+lean_extra=lean_builder_rate.
Proof. vm_cast_no_check(eq_refl lean_builder_rate). Qed.
Definition index_fee:=Ya46.
Definition insert_fee:=ShortWalk.fast_add_fee.
Local Opaque YwN YaZ YNm evaluate Yi guestAst source_work.
Section Reserve.
Context {F:Type}(root:prog 64)(start:state 64 F).
Local Abbreviation R:=(witness_rate+lean_extra).
Local Abbreviation heapKey:=(strlit "heap_ptr").
Definition reserve p b:=forall(s t:state 64 F)r k,reached root start p s ->mapped s ->has_heap s ->
 evaluate(p,s)=(r,t) ->settles r=true ->source_work YI p s=Some k ->room t<>room s ->
 k+R*room t+R*32<=b+R*room s.
Lemma reserve_dec key sh e q n:reserve q n ->reserve(Dec key sh e q)(YI(Dec key sh e q)+n).
Proof.
intros Q s t r k Re M H E S W Ne;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;discriminate S].
destruct(bool_decide _)eqn:Bs;[|injection E as <- <-;discriminate S].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
pose proof(Q(set_var key v s)z o j(reached_child _ _ _ _ _ _ Re(QJ.dec_run _ _ _ _ _ _ V Shp))M H B S J Ne)as P.
change(room(set_var key v s))with(room s)in P.
lazymatch goal with |-_+_*room ?w+_<=_=>change(room w)with(room z)end;lia.
Qed.
Lemma reserve_seq p q b:
 globals_check heapKey(routine_keeps_global heapKey 8)p=true ->
 Ycj root start p(flat p) ->reserve q b ->reserve(Seq p q)(1+(flat p+b)).
Proof.
intros Keep Bound Q s t r k Re M H E S W Ne.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Edge.
destruct(evaluate(p,s))as[o u]eqn:L;rewrite <-?Ybn in W.
destruct(YaQ YI p s)as[j J];rewrite J in W.
destruct(@QcAC.same F s u(globals_check_sound heapKey _(Yvk heapKey 8)p Keep s u _(proj1 M)L))as[A B].
destruct o as[o|];[injection E as <- <-;exfalso;exact(Ne A)|].
destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
pose proof(Bound s None u j Edge M L ltac:(discriminate) J)as X.
pose proof(Q u t r h(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L))(YP _ _ _ _ L M)
 (B H)E S Hw ltac:(rewrite A;exact Ne))as X2.
rewrite A in X2;injection W as <-;change(1+(j+h)+R*room t+R*32<=1+(flat p+b)+R*room s);lia.
Qed.
Lemma reserve_get key sh args q b:
 Ycj root start(Yh guestFn_htab_get)(get_flat) ->
 reserve q b ->reserve(DecCall key sh(strlit "htab_get")args q)
 (YI(DecCall key sh(strlit "htab_get")args q)+(get_flat+b)).
Proof.
intros P Q s t r k Re M H E S W Ne.
set(f:=strlit "htab_get")in *.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as <- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as <- <-;discriminate S);cbn beta iota in W.
assert(O:routine_keeps_global heapKey 8 f=true)by(vm_cast_no_check(eq_refl true)).
pose proof L as L0;rewrite(proj1 M)in L0.
destruct(@QcAC.same F s z(Yvk heapKey 8 f O vs body ls rt L0(set_locals ls(dec_clock s))z _(proj1 M)B))as[A Y].
assert(Eb:body=Yh guestFn_htab_get)by(exact(YVC s "htab_get" _ body ls rt _ M En ltac:(vm_cast_no_check(eq_refl(Some(Yh guestFn_htab_get)))))).
assert(P0:Ycj root start body(get_flat))by(rewrite Eb;exact P).
pose proof(P0 _ _ _ _ Edge M B ltac:(discriminate) J)as X.
destruct(andb _ _)eqn:Sh;[|injection E as <- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as <- <-;
pose proof(Q entry y o2 h(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))
 (YP _ _ _ _ B M)(Y H) Qe S Hw ltac:(change(room y<>room z);rewrite A;exact Ne))as X2;
change(room entry)with(room z)in X2 end.
rewrite A in X2;injection W as <-.
lazymatch goal with |-_+_*room ?w+_<=_=>change(room w)with(room y)end;lia.
Qed.
Lemma reserve_bind key sh f args q a:
 returned root start witness_rate lean_extra f args a ->
 Ycj root start q(flat q) ->@Q8C.takes F q 32 ->
 reserve(DecCall key sh f args q)(YI(DecCall key sh f args q)+(a+flat q)).
Proof.
intros P Q Take s t r k Re M H E S W _.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as <- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as <- <-;discriminate S);cbn beta iota in W.
destruct(P s body ls rt z _ j Edge M H En B J)as(X & Y).
destruct(andb _ _)eqn:Sh;[|injection E as <- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as <- <-;
pose proof(Q entry o2 y h(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))
 (YP _ _ _ _ B M)Qe ltac:(intros ->;discriminate S) Hw)as X2;
pose proof(proj1(Take entry y o2(YP _ _ _ _ B M)Y Qe S))as Gap;
change(room entry)with(room z)in Gap end.
pose proof(N.mul_le_mono_l _ _ R Gap)as Down;rewrite N.mul_add_distr_l in Down.
injection W as <-;lazymatch goal with |-_+_*room ?w+_<=_=>change(room w)with(room y)end;lia.
Qed.
Hypothesis Dec:Ycg root start Y25.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Lemma flat_ok p:YNm YwN p=Some(flat p) ->Ycj root start p(flat p).
Proof. exact(YaJn root start YwN(HeapRead.entry_env root start Dec)p(flat p)). Qed.
Lemma miss:reserve index_body index_raw.
Proof.
rewrite <-miss_price;unfold miss_expression,index_body.
apply reserve_dec.
do 3 (apply reserve_seq;[vm_cast_no_check(eq_refl true)|apply flat_ok;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|]).
apply reserve_get.
{ refine(HeapRead.entry_env root start Dec (strlit "htab_get")
 [(strlit "t",panLang.One);(strlit "key",panLang.One)] _ (Comb[panLang.One;panLang.One]) _ _ _).
 - match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
 - vm_cast_no_check(eq_refl(Some get_flat)). }
apply reserve_seq;[vm_cast_no_check(eq_refl true)|apply flat_ok;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|].
apply reserve_bind.
- apply YgVJ;intros ps body rt D.
  change(FLOOKUP Yi(strlit "get_pre_tx_storage")=Some(ps,(body,rt)))in D.
  assert(E:body=Yh guestFn_get_pre_tx_storage).
  { pose proof Qws.pre_code as L;unfold Y2V in L;rewrite D in L;injection L as ->;reflexivity. }
  subst body.
  intros s t r k Re M H E S W.
  destruct(ReadFix.pre_paid root start Dec Env s Re M H r t k E ltac:(intros ->;discriminate S)W)as[X G].
  unfold owed in X;rewrite(Yaeo r S)in X.
  pose proof(proj1(Yip (Yh guestFn_get_pre_tx_storage) s t r ltac:(vm_cast_no_check(eq_refl true)) M H E(Yaeo r S)))as L.
  assert(Le:ReadFix.floor_rate<=R)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
  split;[nia|exact(G(Yaeo r S))].
- apply flat_ok;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
- change(@Q8C.takes F(Qvd.Yhh true)(w2n(n2w 32:word 64)+0));apply Qbs2.Ycfr;vm_cast_no_check(eq_refl true).
Qed.
Lemma index_settled:
 (forall s,reached root start index_body s ->calm s index_body Ya46) ->
 settled root start witness_rate lean_extra index_body index_fee.
Proof.
intros P s t r k Re M H E S W.
split;[|exact(proj2(Yip index_body s t r ltac:(vm_cast_no_check(eq_refl true)) M H E(Yaeo r S)))].
unfold index_fee.
destruct(N.eq_dec(room t)(room s))as[Eq|Ne].
- pose proof(P s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- pose proof(miss s t r k Re M H E S W Ne).
  assert(L:index_raw<=Ya46+R*32)by(apply N.leb_le;vm_cast_no_check(eq_refl true));lia.
Qed.
End Reserve.
Lemma add_plain {F} root(start:state 64 F):Ych 0 root start add_body add_raw.
Proof.
pose proof ReadFix.insert_ok as Q;change(stride_quote add_body=Some add_raw)in Q.
unfold stride_quote in Q;destruct(floor_ok add_body)eqn:Fl;[|discriminate Q].
destruct(Yah5 trial_text changed 300 add_body[])as[o|]eqn:B;[|discriminate Q];cbn[option_map]in Q.
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(Yeg4 F)as(Nm & All).
assert(Le:k<=rc o)by exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 add_body s[]o
 (known_ok F(fst changed)(snd changed)Nm All)(YbQ7 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)
 M(knows_none F s)B r t k E Nt W)).
injection Q as Eq;rewrite <-Eq;exact Le.
Qed.
Lemma add_settled {F} root(start:state 64 F):
 (forall s,reached root start add_body s ->YEs(globals s)) ->
 (forall s,reached root start add_body s ->calm s add_body ShortWalk.fast_add_fee) ->
 settled root start witness_rate lean_extra add_body insert_fee.
Proof.
intros Al P.
pose proof(RateScan.Yf2Q root start 0 (witness_rate+lean_extra) add_body add_raw insert_fee 8
 (add_plain root start) ltac:(vm_cast_no_check(eq_refl true)) ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))
 (fun s t r At M H E S=>Yhxd s t r M H(Al s At)E S) P)as Cost.
unfold settled in Cost|-*;rewrite N.add_0_l in Cost;exact Cost.
Qed.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some index_fee else if bool_decide(f=strlit "add_storage_write")then Some insert_fee
else if bool_decide(f=strlit "remove_storage_write")then Some ShortWalk.fast_remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=index_fee) \/(f=strlit "add_storage_write" /\n=insert_fee) \/(f=strlit "remove_storage_write" /\n=ShortWalk.fast_remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque row_quote QcSs.Yb2t YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Theorem Ylsw:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YfcL(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_cast_no_check(eq_refl(Some Qqf.decoder_body))).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Dz:Ycg YbX z Y25).
  { intros ps p sh L u r t k0 Ru;exact(Dec ps p sh L u r t k0(Yn _ _ _ _ _ _ Rz Ru)). }
  assert(Ez:QnC.Yfq witness_rate YbX z(QnC.Ydb ws_layers)).
  { intros f ps p rt m L Qm;exact(YoE _ _ _ _ _ _ _ Rz(Env f ps p rt m L Qm)). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_idx_start_storage)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(index_settled YbX z Dz Ez _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_add_storage_write)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(add_settled YbX z (fun y Ry=>Yg1g y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(ShortWalk.fast_add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_remove_storage_write)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(RateScan.remove_settled YbX z _ _ _ _);intros y Ry;exact(ShortWalk.fast_remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.
End ScanFix.

Module ScanTxFix.
Import Base string mlstring panLang Basic HostMemory SourceSemantics Qqf QJV QgF Qct QZZ QaZ Qadi.
Import Qcw Qb0 Qas Q49 QlA QYs QdC QfT Qi5 QA5 Qt2 QaQ QcQ Qap.
Import Qft Qa4 QaL Qac Qaf Ql7 Qtr Q92 QG Qaav Qk1 QI5 QOa Qde.
Import QT6 Qxb Qbk QaU QfG QEd Qig QQa Qad9 QaO Qar Qayc lemmas finite_map.
Import panSem asm Ast panProps Qa0 Qmq QHs Qoy extra QVA QTR list QhZ Qu1.
Import QHX Qml QUn QBx Qpc QXV QxP QvI QeS QhQ QbP Qa5 Qat QzC.
Import Qah QbO Qax Classical QEW QG1 QvA QhO Qab words alignment Qdz QfX QmR.
Import QXz QqF QaP Q6m option QN QT Qay QaH Qb6 Qdt Qb3 Qaa QJ.
Import Qbu Qc2 Qa8 Qam QbbB QaM QU Qiz QRB Qd3 QtJ Qi2 Qtx QCR.
Import QDC QwZ QCU QuR Qgi Qgl QmQ QiJ QRM Qbqp QpJ QDk Qws QbEW.
Import QQJ QOT Qbqo Qnj Qqg QazU Qh4 QzL Q65 Q8C List Qdn Qbap QbVI.
Import QcoI Qbbt Qbbw QaOU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb7w QdYR HeapWS Qco2 HeapRead HeapRows Qdhv ScanFix.
Local Opaque row_quote QcSs.Yb2t YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem Yicr:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YfeS Ydh Yf7)(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_cast_no_check(eq_refl(Some Qqf.decoder_body))).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Dz:Ycg YbX z Y25).
  { intros ps p sh L u r t k0 Ru;exact(Dec ps p sh L u r t k0(Yn _ _ _ _ _ _ Rz Ru)). }
  assert(Ez:QnC.Yfq witness_rate YbX z(QnC.Ydb ws_layers)).
  { intros f ps p rt m L Qm;exact(YoE _ _ _ _ _ _ _ Rz(Env f ps p rt m L Qm)). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_idx_start_storage)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(index_settled YbX z Dz Ez _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_add_storage_write)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(add_settled YbX z (fun y Ry=>Yg1g y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(ShortWalk.fast_add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_remove_storage_write)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(RateScan.remove_settled YbX z _ _ _ _);intros y Ry;exact(ShortWalk.fast_remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
End ScanTxFix.

Module AccountFix.
Import alignment asm QU Qdz Qdt Qd3 QmR SourceSemantics Qiz QXz QqF QaP QRB Qb3.
Import Qay QaH QtJ Base Classical words lemmas string finite_map extra option mlstring panLang panSem.
Import panProps Ast QN QT.
Open Scope N_scope.
Import Qay QaH Qdn Qb6 Qdt Qb3 QJ Qbu Qc2 Qa8 Qam QbbB QaM QU.
Import QzL Qiz QRB Qd3 QtJ Qi2 Qnj Qtx Qqg QCR QDC QmQ list finite_map.
Import SourceSemantics QiJ Qh4 QRM.
Open Scope N_scope.
Import QpJ Q65.
Open Scope N_scope.
Import Q8C QaOU Qbqo QaWu Qnj Qqg QceP QhO QcRp.
Definition account_rate:N:=ScanFix.lean_builder_rate.
Local Abbreviation scan_quote:=(fun p:prog 64=>if floor_ok p then option_map rc(Yah5 trial_text QdfT.accounted 60 p[])else None).
Local Abbreviation scan_cost:=(squote account_rate scan_quote scan_open YdYo 60 Ydw).
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Lemma scan_cost_ok:squote account_rate scan_quote scan_open YdYo 60 Ydw=Some scan_fee.
Proof. vm_cast_no_check(eq_refl(Some scan_fee)). Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->Ych 0 root start p n.
Proof.
cbv beta;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(QdfT.accounted_good F)as(Nm & All).
exact(proj1(cost_sound(known(fst QdfT.accounted)(snd QdfT.accounted))_ 60 p s[]o(known_ok F(fst QdfT.accounted)(snd QdfT.accounted)Nm All)(YbQ7 F trial_text 60(fst QdfT.accounted)(snd QdfT.accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque squote account_rate scan_fee Ydw.
Theorem account_settled:settled root start 0 account_rate Ydw scan_fee.
Proof.
refine(Ye9F root start 0 account_rate scan_quote scan_open scan_quote_ok YdYo _ 60 Ydw scan_fee scan_cost_ok).
intros f ps body rt n D Fl;unfold YdYo;destruct(bool_decide _)eqn:Q;[|discriminate].
apply bool_decide_spec in Q;subst f;pose proof Yh5z as J;rewrite D in J;injection J as ->. intros[= <-].
apply YFS;[vm_cast_no_check(eq_refl true)|exact(Yfu _ _ _ _ QcAD.YfET)].
Qed.
End Account.
End AccountFix.

Module CountFix.
Import Base Classical words lemmas finite_map string mlstring panLang panSem asm Ast panProps Qa0 QU.
Import QT Qb6 Qay QQ QN Qdt Qdn Qb3 Qmq QHs Qdz Qoy QaH.
Open Scope N_scope.
Import extra SourceSemantics QVA QTR QfX list QhZ Qu1 QHX Qml QqF QUn QBx QXV.
Import QxP Qd3 QpJ QvI QeS QJ QhQ Qay QbP QaP Qa5 QzL Qat QzC.
Import Qah QiJ QbO Qax Classical Qdn QEW QDr QG1 QvA QaM QaI QhO QJS.
Import QagJ Qh4 Qab QaT9.
Open Scope N_scope.
Import QaWu HostMemory QmQ.
Open Scope N_scope.
Import Qac Q5l QbkJ QcRp AccountFix.
Local Opaque evaluate Yi guestAst.
Definition counted_price m tail:N:=YI Yro+(YI Yamd+(YI Y2A+(YI YazB+
(1+((account_row_price+YI account_loop+(YI account_loop+scan_fee)*m)+tail))))).
Theorem builder_counted {F}(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 16 acc ->Yaj s acc 24 m ->
(forall z,reached Yro s YbX z ->
 (forall fh,reached Yro s account_loop fh ->Yl fh=Yl s ->
 evaluate(account_loop,fh)=(None,z) ->mapped z ->has_heap z ->Yga account_rate z YbX tail)) ->
Yga account_rate s Yro(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root Yro s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI Yro)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Yamd))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold Yamd in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Yfdr y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yaj z acc 24 m)by exact Cell.
replace(YI Y2A)with(YI(Dec(strlit "cap")One(Yccx(strlit "aw"))YazB))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YYq z _ acc m c Az Cz Vc)as ->.
rewrite Yd7A in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Yacf account_rate u _ _ _(Yeka account_rate account_row_price Yro s u(strlit "i")(strlit "cap")Ydw scan_fee m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(YFS account_rate _ _ _ _ Yd69(Yfu _ _ _ _(account_row_work F)))(fun x r y w Rx Mx Hx E Nm W=>proj1(account_settled Yro s x y r w Rx Mx Hx E ltac:(destruct Nm as[->| ->];reflexivity)W))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)) u (reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl Eq _ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbX)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End CountFix.

Module BuildRoute.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QkM QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG Qayc.
Import QbJ Qcg QiW Qat4 Qbfh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbkD.
Local Opaque Yro excludes_site YeX.
Lemma Yhij {F}(inc st:state 64 F):code inc=Yi ->reached Ybk inc Yro st ->
exists b,reached Ybk inc YbG b /\Yl b=Yl inc /\Yl st=Yl b /\reached YbG b Yro st.
Proof.
intros Ci Path;destruct top_site_marks as(N1 & N2 & _).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(Yro=Ybk)in E;rewrite <-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
destruct top_incorporation_split as(q & Sq & Xq).
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(Yhih _ _ _ Cb Et)Xq Later). }
destruct(YTf _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(Yro=YbG)in E;rewrite <-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=Yro).
{ unfold lookup_code in L2;rewrite Cb,Yfex in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(Ylzr(set_locals ls2(dec_clock b))st Cb In4);split;[reflexivity|].
eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]].
Qed.
Theorem Ybom {F}(sys st:state 64 F):code sys=Yi ->reached Yar sys Yro st ->
exists inc b,reached Yar sys Ybk inc /\reached Ybk inc YbG b /\Yl b=Yl inc /\Yl st=Yl b /\reached YbG b Yro st.
Proof.
intros C R;destruct top_merge_cut as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybk)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(Yhij inc st(YN _ _ C _ _ Seen)Path)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
Theorem Ydb1 {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys Yro st ->
exists inc b,reached sys_body sys YeX inc /\reached Ybk inc YbG b /\Yl b=Yl inc /\Yl st=Yl b /\reached YbG b Yro st.
Proof.
intros C R;destruct top_sys_cut as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeX)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q & Eq & Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(Yhih _ _ _ Ci Et)Xq Later). }
destruct(Yhij inc st Ci In1b)as(b & A);exists inc,b;exact(conj Seen A).
Qed.

End BuildRoute.
Module FreshBase.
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
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QeM Qdv Qbt Qat Qrv Qae QlA.
Import alignment.

Import QbJ QfC Qcm Qf1 QcI Qct Qdg Qlb QbO QdK QaS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QkM QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG Qayc.
Import QbJ Qcg QiW Qat4 Qbfh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 

Import Qab Qn0 QbyQ Qh4 QcSd QiJ QcB QdC QbkD QaS Qaw Qae Qlb Qct Qcu QbO Qax.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst Yro.

Lemma initial_gap {F} (start sys st:state 64 F) flag:
 mapped start ->base_addr start=n2w 2701131776 ->Ygw start ->
 reached QG.entry_call start(YRh flag)sys ->
 reached(YRh flag)sys Yro st ->
 room st+22000<=room sys.
Proof.
intros M B Sites Root At.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
pose proof(path_mapped _ _ _ _ M Root)as Ms.

assert(A:Y7 sys).
{ refine(YkX Yd2t start sys(YRh flag)0
   tx_init_external tx_init_after_entry
   eq_refl eq_refl _ _ _ M B U P _ Root(N.le_0_l _)).
  - vm_cast_no_check(eq_refl true).
  - destruct tag;reflexivity.
  - intros tag tail;destruct tag;reflexivity.
  - destruct flag;reflexivity. }

rewrite checked_transaction_fresh_prefix in At.
destruct(seq_head _ _ _ _ _ At)as[(E & _)|[Bad|(mid & Run & Later)]].
- pose proof top_marked as X;rewrite E in X;discriminate X.
- exfalso;exact(no_top sys st Qc1.fresh_tx_call
    (proj1 Ms)ltac:(vm_cast_no_check(eq_refl true))Bad).
- pose proof(fresh_room sys mid Ms A Run)as Gap.
  change(room mid+22000<=room sys)in Gap.
  destruct A as(h & fp & sp & (H & _) & _ & Max & _).
  assert(Init:has_heap sys)by
   (exists 0,h;split;[exact H|split;[apply N.le_0_l|exact Max]]).
  destruct(Yip Qc1.fresh_tx_call sys mid None
    ltac:(vm_cast_no_check(eq_refl true)) Ms Init Run eq_refl)
    as(_ & low & Heap).
  destruct(YaZy low mid Heap)as(hp & Old & Eq).
  assert(Fl:floor_ok(YdF flag)=true)by
   (destruct flag;vm_cast_no_check(eq_refl true)).
  unfold floor_ok in Fl.
  apply Bool.andb_true_iff in Fl as[F0 No].
  apply Bool.andb_true_iff in F0 as[Marks Pure].
  pose proof(Yhih _ _ _ (proj1 Ms)Run)as C.
  assert(Kept:YaG(w2n hp)(globals st)).
  { refine(Ym0 (YdF flag) mid (w2n hp) C _ Yay1
      ltac:(vm_cast_no_check(eq_refl true))
      Marks Pure Old _ _ Later top_marked).
    intros q y args Visit Here.
    destruct permanent_sponge_checks as(Closed & _).
    pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
    destruct q;cbn[YJ]in Here;try contradiction;
     destruct Here as[-> _];discriminate Off. }
  pose proof(Ya8R _ st Kept);lia.
Qed.

End FreshBase.
Module StorageSpace.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Open Scope N_scope.
Import QMQ Qh6 Qa4 Qad Qc9 QaI Qdk Qra Qe0 QcnJ QD0 Q91.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaGn Qeu QXn QbW QF9 Qbf QiJ QeS Qh4 QD0 QEb Qar QaG Qae.
Local Opaque evaluate Yi guestAst source_work.

Definition fits lo hi l:=
 List.ForallOrdPairs beside l /\
 forall x,List.In x l ->0<snd x /\lo<=fst x /\fst x+snd x<=hi.

Lemma plus_size l k:total(l++k)=total l+total k.
Proof.
unfold total;induction l;cbn;[reflexivity|rewrite IHl;lia].
Qed.

Lemma bound lo hi l:fits lo hi l ->total l<=hi-lo.
Proof.
destruct l as[|x l];[intros;apply N.le_0_l|].
intros(P & I);destruct(I x(or_introl eq_refl))as(_ & L & U).
exact(YfQo _ _ lo hi(le_n _)ltac:(lia)P I).
Qed.

Lemma join lo hi l k:fits lo hi l ->fits lo hi k ->
 (forall x y,List.In x l ->List.In y k ->beside x y) ->
 fits lo hi(l++k).
Proof.
intros(P & I)(Q & J)A;split;[exact(Yj5H _ _ _ P Q A)|].
intros x X;destruct(List.in_app_or _ _ _ X);auto.
Qed.

Lemma apart r q:Yat(YV q)r ->
 forall x y,List.In x(blocks r) ->List.In y(blocks q) ->
 beside x y.
Proof.
intros A x y I J;destruct(YfvQ r x I)as(b & n & B & ->).
destruct(YfvQ q y J)as(e & k & E & ->).
destruct(A e k b n E B)as[L|L];[right|left];exact L.
Qed.

Lemma table_fit (s:S) h r(tx hp:word 64):
 Ybb s h r ->w2n tx<=w2n(Yv r) ->
 (forall p n,YV r p n ->w2n p+n<=w2n hp) ->
 fits(N.max(w2n tx)2701131776)(w2n hp)(blocks r).
Proof.
intros R A Top;destruct(Yc4f _ _ _ R)as(P & I & _);
 split;[exact P|].
intros x J;destruct(I x J)as(E & B & _).
destruct(YfvQ r x J)as(p & n & V & ->).
pose proof(YqX s h r p n R V).
specialize(Top p n V);cbn[fst snd]in *;lia.
Qed.

Lemma in_heap(s:S)hp r:Ybb s hp r ->
 forall p n,YV r p n ->w2n p+n<=w2n hp.
Proof.
intros(B & _ & W & R)p n V.
exact(proj2(proj2(Ycu s hp _ _ _ _ R B W p n V))).
Qed.

Lemma space24(s:S)h r a:
 Ybb s h r ->table_stride r=24 ->
 Yj s(Yv r)24=panSem.Word a ->
 88+128*w2n a<=total(blocks r).
Proof.
intros R W A.
destruct(Yc4f _ _ _ R)as(_ & _ & x & X & _ & H & _).
rewrite A in X;injection X as <-.
unfold blocks;cbv zeta;cbn[total fold_right snd];rewrite W;lia.
Qed.

Lemma space32(s:S)h r:Ybb s h r ->Yas r=32 ->
 exists c,Yaj s(Yv r)24 c /\144*w2n c<=total(blocks r).
Proof.
intros R W.
destruct(Yc4f _ _ _ R)as(_ & _ & c & C & D & H & S1 & _).
exists c;split;[exact(conj D C)|].
rewrite W in S1.
pose proof(N.mul_le_mono_l _ _ (YcT(table_arrays_at r)+1)S1).
unfold blocks;cbv zeta;cbn[total fold_right snd];lia.
Qed.

Lemma different(s:S)tx fresh a u:
 List.Forall2(YaP s tx)tx_rows fresh ->
 List.NoDup(List.map Yv fresh) ->
 Yj s tx 16=panSem.Word a ->Yj s tx 32=panSem.Word u ->a<>u.
Proof.
intros F N A U;unfold tx_rows in F.
inversion F as[|r0 y0 rs0 ys0 R0 T1];subst.
inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst.
inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst.
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst.
pose proof(proj2(proj1 R1))as X.
pose proof(proj2(proj1 R3))as Y.
change(Yj s tx 16=panSem.Word(Yv y1))in X.
change(Yj s tx 32=panSem.Word(Yv y3))in Y.
cbn[List.map]in N;inversion N as[|? ? _ N1];subst.
inversion N1 as[|? ? No _];subst.
intro E;apply No;right;left;congruence.
Qed.

Definition budget (sys z:S) a m c :=
 room z+128*a+128*(m+1)+144*c<=room sys /\
 128*(m+1)+144*c<=251658240.

Definition tail low (sys z:S) a:=
 exists tx out m,
 FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
 Yaj z tx 32 out /\Yaj z out 24 m /\
 budget sys z a(w2n m)0 /\
 forall st,reached YbX z YgD st ->low<=clock st ->
 exists ptr c,Ya st(strlit "inner")ptr /\Yaj st ptr 24 c /\
 budget sys z a(w2n m)(w2n c).

Definition joint low (sys b z:S):=forall tx acc a,
 FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) ->
 Yaj b tx 16 acc ->Yaj b acc 24 a ->tail low sys z(w2n a).

Lemma down k low sys b z:low<=k ->
 joint low(YhN k sys)(YhN k b)(YhN k z) ->
 joint 0 sys b z.
Proof.
intros L H tx acc a T A C.
destruct(H tx acc a T A C)as(t & u & m & G & U & D & J & All).
exists t,u,m.
split;[exact G|split;[exact U|split;[exact D|split;[exact J|]]]].
intros st At _.
exact(All(YhN k st)(You k _ _ _ _ At)
 (N.le_trans _ _ _ L(N.le_add_l k(clock st)))).
Qed.

Lemma pack (initial sys b z:S) bs tx msg fence first
 owns0 owns h0 outer sources low:
 mapped initial ->reached QG.entry_call initial YbX z ->
 (forall h,Yo sys h ->w2n h<=w2n tx) ->YbT b tx ->
 YZ b bs tx msg fence first owns0 ->
 YnK b z tx ->Yj z tx 32=Yj b tx 32 ->
 YZ z bs tx msg fence first owns ->
 (forall p k,Ydu sources p k ->owns p k) ->
 Yia z tx h0 outer sources ->
 (forall q,List.In q sources ->w2n tx+72<=w2n(Yv q)) ->
 (forall st,reached YbX z YgD st ->low<=clock st ->
  (exists X,YhU st h0 sources X) /\Ykj z st tx) ->
 joint low sys b z.
Proof.
intros M Root Limit Order B Keep E Tabs Cover Dir Floor All
 tx' acc a T A C.
destruct B as
 (h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _
  & Ts & _ & F & _ & (Ready & _) & _).
rewrite Ts in T;injection T as <-.
destruct(Yz6 _ _ _ F(Build_record_table 16 20 24 32)
 ltac:(right;left;reflexivity))
 as(r & Ir & Ar & Kr & Wr).
change(Yaj b tx 16(Yv r))in Ar.
pose proof(proj2 A)as Eq.
rewrite(proj2 Ar)in Eq;injection Eq as <-.
destruct(Ready r(List.in_or_app _ _ _
 (or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(R & _).
pose proof(space24 b h r a R Wr(proj2 C))as CA.
destruct(Y83 b z _ _ _ _ _ _ Tabs Keep h r H R(proj2 Ar)Kr)
 as(h1 & R1 & S1).

pose proof Tabs as
 (hp & old & fresh & warm & Hp & _ & Cap & _ & _ & _ & _
  & _ & _ & G & _ & Fresh & _ & (Rdy & Sep) & ND & Ends).

destruct(Yz6 _ _ _ Fresh(Build_record_table 16 20 24 32)
 ltac:(right;left;reflexivity))
 as(v & Iv & V & _).
destruct(Yz6 _ _ _ Fresh(Build_record_table 32 20 24 8)
 ltac:(unfold tx_rows;cbn[List.In];tauto))
 as(u & Iu & U & _ & Wu).

change(Yaj z tx 16(Yv v))in V.
change(Yaj z tx 32(Yv u))in U.

pose proof(List.in_or_app (old++fresh) warm v
 (or_introl(List.in_or_app old fresh v(or_intror Iv))))as Jv.
pose proof(List.in_or_app (old++fresh) warm u
 (or_introl(List.in_or_app old fresh u(or_intror Iu))))as Ju.

destruct(Rdy v Jv)as(Rv & Av).
destruct(Rdy u Ju)as(Ru & Au).

assert(v=r)as -> by
 (apply(Ya6 z hp h1 v r Rv R1);pose proof(proj2 V);congruence).

destruct(YcaY z hp u Ru)as(m & D & Dom & _).
pose proof(space24 z hp u m Ru Wu D)as CM.

assert(Apart:Yat(YV u)r).
{ apply(Sep r u Jv Ju);rewrite !List.map_app in ND.
  exact(different z tx fresh _ _ Fresh
   (proj2(YNg _ _(proj1(YNg _ _ ND))))S1(proj2 U)). }

assert(Lr:w2n tx+72<=w2n(Yv r))by
 exact(Order(Build_record_table 16 20 24 32)_
  ltac:(right;left;reflexivity)(proj2 Ar)).
assert(Lu:w2n tx+72<=w2n(Yv u)).
{ apply(Order(Build_record_table 32 20 24 8));
  [unfold tx_rows;cbn[List.In];tauto|].
  change(Yj b tx 32=panSem.Word(Yv u)).
  rewrite <-E;exact(proj2 U). }

set(lo:=N.max(w2n tx)2701131776).

pose proof(join lo (w2n hp) _ _
 (table_fit z hp r tx hp Rv ltac:(lia)(in_heap z hp r Rv))
 (table_fit z hp u tx hp Ru ltac:(lia)(in_heap z hp u Ru))
 (apart r u Apart))as Pair.

assert(Pay:forall c,144*c+total(blocks r++blocks u)<=w2n hp-lo ->
 budget sys z(w2n a)(w2n m)c).
{ intros c Sum;rewrite plus_size in Sum.
  unfold budget;unfold lo in Sum.
  change(w2n Yy)with 2952790016 in Cap.
  assert(Span:room z+(w2n hp-w2n tx)<=room sys).
  { clear -Hp Cap Limit Lr CA CM Sum.
    unfold room,YwO,Yo in *;rewrite Hp;cbn[ValWord].
    change(w2n Yy)with 2952790016.
    rewrite(proj2(N.leb_le _ _)Cap).
    destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))
      as[[[h']| |]|]eqn:G0;
      try specialize(Limit h' eq_refl);
      try destruct(w2n h'<=?2952790016)eqn:Hi;lia. }
  split;lia. }

exists tx,(Yv u),m.
split;[exact G|split;[exact U|split;[exact(conj Dom D)|split]]].
- apply Pay;exact(bound _ _ _ Pair).
- intros st At Late.
  destruct(All st At Late)as((X & Rows) & Snap).
destruct(Yc8j YbX initial z st storage_outer_scan_scope(proj1 M)Root At)
as(y & en & done_ & index0 & ptr0 & _ & _ & Item & _ & Ptr & _).
destruct(Ygds en done_ _ _ ptr0 Item)as(ptr & ->).
destruct(Yg3x initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q & I & Ad & Wd).
pose proof(proj1(Rows q I Wd))as Rq.

destruct(space32 st h0 q Rq Wd)as(c & Cell & CQ).
rewrite <-Ad in Ptr.
exists(Yv q),c;split;[exact Ptr|split;[exact Cell|]].

assert(O:forall p n,YV q p n ->owns p n).
{ intros p n J;apply Cover;exists q;exact(conj I(conj Wd J)). }

assert(Aq:Yat(YV q)r)by
 (intros p n t k J;exact(Av p n t k(O p n J))).
assert(Bq:Yat(YV q)u)by
 (intros p n t k J;exact(Au p n t k(O p n J))).

pose proof(Floor q I)as Lq.

assert(J:fits lo(w2n hp)((blocks r++blocks u)++blocks q)).
{ refine(join _ _ _ _ Pair
   (table_fit st h0 q tx hp Rq ltac:(lia)
    (fun p n K=>proj2(proj2(Ends p n(O p n K))))) _).
  intros bx by_ K;destruct(List.in_app_or _ _ _ K)as[K1|K2].
  - exact(apart r q Aq bx by_ K1).
  - exact(apart u q Bq bx by_ K2). }

pose proof(bound _ _ _ J)as Sum.
rewrite plus_size in Sum;apply Pay;lia.
Qed.

End StorageSpace.
Module KeepTables.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.










Import QVY.






Import Qig Qah Qaf Qaa QF9.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qn2 Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.
Import QM8 QqJ.
Import QBG.
Import QdM.

Import QBr.

Import QZ.
Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW Qcg QbJ.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import Quz QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.
Import QKM Qlq.
Import QKL QSF QTL.
Import Qyn Qgp QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY Qi4.
Import Qy0.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QJ Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QfG QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q QQA Qdj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QWs QavE Qazv Qb5K Qcdi QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g QbAS QcmM.
Import Qag2 QaXh.

 
Import QpJ Qbaa QcPH Qdcy.
Theorem Yk1M input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>Ydz(Ydr arr)item p k \/Q p k in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
YFj item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydw,first_head)=(None,mid) ->
reached YbG b YbX mid ->
let High:=Ydz(Ydr arr)item in

Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len /\YRq arr buf tx packet msg c len) ->Yat Q item ->
(forall p k,seed p k ->forall c len,Q c len ->YS c len p k) ->
(forall c len,Q c len ->Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)) ->
QXn.YnK b mid tx /\Yj mid tx 32=Yj b tx 32 /\
exists h0 outer sources,(forall q,List.In q sources ->w2n tx+72<=w2n(Yv q)) /\Yia mid tx h0 outer sources /\
YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) /\
forall inner,reached YbX mid YgD inner ->lower<=clock inner ->
(exists X,YhU inner h0 sources X) /\Ykj mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(Ye8k input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)
as(Transport & StableB & SnapOuter & SepMid & Hold & Link & Carry & Tx & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
destruct Use as(Above & SeedOf & Use);
pose proof(proj1 Use)as SrcUse;destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,Ydu sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k(r & J & W & Part);pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YbG b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof(Yd7 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)).
{ intros c len J;exact(Transport c len(YcIh bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydu sources)in *.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p /\w2n p+k<=w2n h0).
{ intros p k(r & J & W & Part);destruct(Rows r J W)as((Base0 & Key0 & Wide0 & Cont) & _).
pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(Ycu tailfin h0(Yv r) (Yas r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YQ4 mid bs tx msg fence first owns Q Src _ _).
- exact(Ya80 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yd8 mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdE mid dir(YpO Both)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
apply(YDw mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YaTL b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1 & Hi1).
exact(Ya2N b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
split;[exact Hold|split;[exact(proj1(proj2(proj2 SnapOuter)))|]].
exists h0,outer,sources;split;[exact Floor|].
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcA start))YaD=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YEF pl bo lo a).
{ intros a[E|(Top & Sp & Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YEF pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top & Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as <-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfx owns lo bs arr buf a).
{ intros a J;refine(Ya57 bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YF)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybz=Some(ValWord buf)).
{ rewrite(proj2(Yam _ _(proj1 builder_key_checks)YbG b _ _ CodeB ltac:(vm_cast_no_check(eq_refl true))Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Yba start w).
{ intros w Now;rewrite Name in Now;injection Now as <-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r & Ir & Wd & Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_ & _ & (_ & Slot) & _ & _ & (top & Rd) & _).
pose proof Now as(_ & _ & (_ & Slot') & _ & _ & (top' & Rd') & _).
apply(Ya6 mid top' top actual item(YaO mid top' actual Rd')
(YaO mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_ & _ & _ & _ & _ & _ & _ & _ & TxF & FenceM & _).
refine(YcYF mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0 & Hi0 & Buf0 & Gap).
destruct J as[J|J].
+ pose proof(Gap p k(or_intror J))as G;unfold YS in *;tauto.
+ pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+ exact(proj2(Each p k J)).
+ pose proof(proj1(SrcSpan p k J));apply YcIf;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1 & _ & _ & RowsI & _) & _) & _ & Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.

End KeepTables.
Module TxDir.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.






Import QaT QaI.


Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QtB QrX Qvu QpJ QhO QcnE.
 
Import QdTe Qeu.
Theorem YfxW packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar sys ->reached Yar sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbO sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
YbvE packet sys out en b bs pl rows n bo arr) ->
YdZ start en bs arr ->
reached YbG b YbX z ->
StorageSpace.joint lower sys b z.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YF)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YR1 start en(proj1 M)R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(YaA0 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbR b hp ws item)by(change(YbR(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaH _ _ _ _ ToEn);pose proof(YaH _ _ _ _ Build);pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YaEL start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key Yayu ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YVd _ _ _ Code Route key J).
exact(YVd _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(YaC8 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir & DirFrame).
destruct(YaLC start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)Ybz=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)Ybz=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YaKI sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YS c l p k)by(intros c l[]).
pose proof(YaRe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yah bs tx)by(unfold Yah;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:Yq5 tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(YakM tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YS bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YS;lia. }
unfold YS in Gap;lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YaKJ sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite <-Frame;exact Htop. }
destruct(YatC sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(Yack sys b
(YBD sys en b AcOrigin(YFa en b Frame))Origin Pair0)as Pair.
destruct(YaDY sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->YdE b dir(Yin c l))by(intros c l[]).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YF)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaA en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(Yqb en b w0 i0 Live(f_equal(@Yx _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:YaA b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgB pl bo a ->Yfx region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YF)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYv sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(KeepTables.Yk1M input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(KeepA & OuterKept & h0 & outer & sources & LowRows & Dir0 & Rt & All).
exact(StorageSpace.pack start sys b z bs tx msg fence first _ _ h0 outer sources lower
 M (Yn _ _ _ _ _ _ R (Yn _ _ _ _ _ _ Build Site))
 Limit Name (proj1 Input) KeepA OuterKept Rt (fun _ _ J=>or_intror J) Dir0 LowRows All).
Qed.

End TxDir.
Module TxSites.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import Qdd0 QcAE.
Import Q5l Qcg QbJ Qac QhO QagJ QiJ QD0.
Theorem delta_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaPs start lower ->
forall sys,reached QG.entry_call start Yar sys ->forall inc b fh z,reached Yar sys Ybk inc ->
 reached Ybk inc YbG b ->Yl b=Yl inc ->
 reached YbG b account_loop fh ->Yl fh=Yl b ->
 evaluate(account_loop,fh)=(None,z) ->reached YbG b YbX z ->lower+1<=clock z ->StorageSpace.joint (lower+1) sys b z.
Proof.
intros D start U P Scans sys Root inc b fh z Route Build Frame Visit Entry Loop Tail Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3;pose proof(YaH _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YIq input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:YdZ start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(YaAq start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YadI out start sys o inc inc bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
refine(TxDir.YfxW out input ctxt s0 k sys inc b fh z bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before Tail).
{ intros o Init To;exact(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work)). }
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem packed:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
(forall st,reached Yar sys Yro st ->room st+22000<=room sys) /\
forall inc b fh z,reached Yar sys Ybk inc ->
 reached Ybk inc YbG b ->Yl b=Yl inc ->
 reached YbG b account_loop fh ->Yl fh=Yl b ->
 evaluate(account_loop,fh)=(None,z) ->reached YbG b YbX z ->StorageSpace.joint 0 sys b z).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
split.
- intros st At;exact(FreshBase.initial_gap (set_clock(k+1)s0)(YhN 1 sys)(YhN 1 st)false M B Sites
   (You 1 _ _ _ _ Root)(You 1 _ _ _ _ At)).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail;apply(StorageSpace.down 1 1 sys b z ltac:(lia)).
  exact(delta_from_scans input ctxt s0(k+1)0 D U1 P1 Scans (YhN 1 sys)(You 1 _ _ _ _ Root)
    (YhN 1 inc)(YhN 1 b)(YhN 1 fh)(YhN 1 z)
    (You 1 _ _ _ _ Route)(You 1 _ _ _ _ Build)Frame
    (You 1 _ _ _ _ Visit)Entry(YaXf 1 _ _ _ _ Loop ltac:(discriminate))
    (You 1 _ _ _ _ Tail)(N.le_add_l _ _)).
Qed.
End Facts.

End TxSites.
Module OuterFix.
Import Base string mlstring panLang Basic HostMemory SourceSemantics QgF Qct QZZ QaZ Qcw Qb0 Qas.
Import QlA QYs QdC QfT Qi5 QA5 QaQ Qap Qft Qa4 QaL Qac Qaf Qtr.
Import Q92 QG Qde QT6 Qxb Qbk QaU QfG Qig QQa Qad9 QaO Qar lemmas.
Import finite_map panSem asm Ast panProps Qa0 Qmq QHs Qoy extra QVA QTR list QhZ.
Import Qu1 QHX QUn QBx QvI QeS QhQ QbP Qa5 Qat QzC Qah QbO Qax.
Import Classical QEW QG1 QvA QhO QaT9 QaGn QcAE QaRt QbkJ words alignment Qdz QmR.
Import QXz QqF QaP option QN QT QQ Qay QaH Qb6 Qdt Qb3 QJ Qbu.
Import Qa8 QaM QU Qiz QRB Qd3 QtJ Qi2 Qtx QCR QDC QmQ QiJ QRM.
Import QpJ Qa0F Qbqo Qnj Qqg Qh4 QzL Q65 Q8C List Qbap Qbbt QaOU.
Open Scope N_scope.
Import Qb7w RateTerminal.
Definition scan_limit:=ScanFix.lean_price.
Import QdfS.

Import QamW QaI.
Local Opaque evaluate Yi guestAst source_work.

Definition low_scan_byte:N:=420000000000.
Definition YcaX:N:=980000000000000.
Definition charge a:=2185711910178500+37661494271448*a.
Definition rest a d:=YcaX+low_scan_byte*d-charge a.
Definition YerS c:=economical_price+row_cost scan_limit c.

Lemma row_all c:
 YI outer_loop+(scan_limit+row_cost scan_limit c)
 <=122000000+121000000*c.
Proof.
assert(R:row_cost scan_limit c<=
 QaRt.row_fixed+(YI YatY+scan_limit)*c).
{ unfold row_cost,QaRt.row_fixed,YaOI.
  match goal with |- context[N.max ?a ?b]=>
    assert(N.max a b<=a+b)by lia;
    set(x:=N.max a b)in * end.
  generalize dependent x;intros x Hx.
  rewrite N.mul_0_r,N.add_0_r;lia. }
assert(F:YI outer_loop+(scan_limit+QaRt.row_fixed)<=122000000)
 by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
assert(G:YI YatY+scan_limit<=121000000)
 by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
pose proof(N.mul_le_mono_r _ _ c G);lia.
Qed.

Lemma product k c x y:
 128*k+144*c<=x ->128*k+144*c<=y ->
 73728*(k*c)<=x*y.
Proof.
intros H J.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];
  [replace b with(a+(b-a))by lia;generalize(b-a)|
   replace a with(b+(a-b))by lia;generalize(a-b)];
  intro h;ring_simplify;nia. }
replace(73728*(k*c))with(4*(128*k*(144*c)))by ring.
exact(N.le_trans _ _ _(Sq _ _)(N.mul_le_mono _ _ _ _ H J)).
Qed.

Lemma credit_bound a d k c:
 22000<=d ->
 128*a+128*k+144*c<=d ->
 128*k+144*c<=251658240 ->
 1500000000000000+122000000*k+121000000*(k*c)<=rest a d.
Proof.
intros L D B;unfold rest,YcaX,low_scan_byte,charge.
destruct(N.le_gt_cases d 1000000)as[Small|Big].
- pose proof(product k c 1000000 (d-128*a)
   ltac:(lia)ltac:(lia))as P;lia.
- pose proof(product k c 251658240 (d-128*a)
   B ltac:(lia))as P;lia.
Qed.

Lemma low_affine a d m c:
 22000<=d ->
 128*a+128*(m+1)+144*c<=d ->
 128*(m+1)+144*c<=251658240 ->
 Ybz2(YerS c)(scan_limit+row_cost scan_limit c)m<=rest a d.
Proof.
intros L D B.
assert(T:Ybz2 economical_price 0 0<=1500000000000000)
 by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
eapply N.le_trans;[|exact(credit_bound a d (m+1)c L D B)].
pose proof(N.mul_le_mono_r _ _ (m+1)(row_all c))as R.
replace((122000000+121000000*c)*(m+1))
 with(122000000*(m+1)+121000000*((m+1)*c))in R by ring.
rewrite N.mul_add_distr_l,N.mul_1_r in R.
unfold YerS,Ybz2 in *;rewrite N.mul_0_r in T;lia.
Qed.

Theorem tail_from_low C(sys z:state 64 HostMemory.HostMemory)a d:
 mapped z ->has_heap z ->StorageSpace.tail 0 sys z a ->
 22000<=d ->room sys<=room z+d ->
 Ych C YbX z Yi1 economical_price ->
 normal_paid C YbX z Yi1 scan_limit ->
 Yga C z YbX(rest a d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & (D0 & B0) & All)
 L D Pay Back.

set(h:=N.min 251658240(d-128*a)).
set(c:=(h-128*(w2n m+1))/144).

assert(J:128*(w2n m+1)+144*c<=h).
{ pose proof(N.Div0.mul_div_le(h-128*(w2n m+1))144).
  unfold c;unfold h in *;lia. }

assert(K:forall st,reached YbX z YgD st ->
 exists ptr x,Ya st(strlit "inner")ptr /\
 Yaj st ptr 24 x /\w2n x<=c).
{ intros st At.
  destruct(All st At(N.le_0_l _))as(ptr & x & P & X & U & V).
  exists ptr,x;split;[exact P|split;[exact X|]].
  unfold c,h;apply N.div_le_lower_bound;lia. }

refine(Yacf C z _ _ _
 (Yhg2 C z (YerS c)(scan_limit+row_cost scan_limit c)
  tx out m M H
  (Yb9Q C economical_price YbX z scan_limit c Pay Back K)
  (YgRz C economical_price YbX z scan_limit c Pay Back K)
  Ts Slot Cell)_).
apply low_affine;unfold h in J;lia.
Qed.
End OuterFix.
Module SystemBuilderFix.
Import QmR QXz option Qiz QRB QtJ Qi2 Qtx QCR QDC QUg QRM Qbqo Qnj.
Import Qqg Q65 Q8C List Qbap Base lemmas extra string mlstring asm panLang QgF Qct.
Import QZZ QaZ words alignment SourceSemantics Qcw Qb0 Qas QlA QYs QfT Qi5 QA5 QaQ.
Import Qap Qft finite_map alist Qa4 QaL Qbu Qtr Q92 Qa8 Qvq Qde QT6 Qxb.
Import Qbk QaU Qig QQa Qad9 QaO Qar Basic Ast HostMemory QG QdC panSem panProps.
Import Qa0 QU QT Qb6 QN Qdt Qb3 Qmq QHs Qdz Qoy QaH QVA QTR.
Import list QhZ Qu1 QHX QqF QUn QBx Qd3 QpJ QvI QeS QJ Qaa QhQ.
Import Qay QbP QaP Qa5 QzL Qat QzC Qah QiJ QbO Qax Classical QEW QG1.
Import QvA QaM QhO QagJ Qh4 QaT9 QmQ Qac Qaf QbQI Q5l QbkD Qa2v Qws.
Import QaNc Qbfh Qgl Qgi QhM QbEN Qa0F QOT Qbvo QaOU Qb0I QbQ9 Qbbt QcAB.
Open Scope N_scope.
Import QcRp Qbyl QdfS Qb7x AccountFix CountFix OuterFix RateTerminal.
Local Definition sys_body:=Yh guestFn_process_unchecked_system_transaction.
Local Opaque evaluate Yi guestAst.
Definition low_system_tail:N:=Ye8d economical_price scan_limit.
Definition low_system_literal:N:=Eval vm_compute in CountFix.counted_price 2097152 low_system_tail.
Lemma low_system_literal_eq:CountFix.counted_price 2097152 low_system_tail=low_system_literal.
Proof. vm_cast_no_check(eq_refl low_system_literal). Qed.
Theorem system_builder_low:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych account_rate sys_body sys(Yh guestFn_update_builder_from_tx)low_system_literal).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YdBS(YaI _ _ economical_rate ScanFix.Ylsw)))).
intros input ctxt s0 k(Facts & Tables & Rate & Normal)sys Root s At Ms Hs.
change(reached sys_body sys Yro s)in At;change(Yga account_rate s Yro low_system_literal).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-low_system_literal_eq.
destruct(YaSY b s Fs(Accounts inc b Seen Build Fb))as(_ & tx & acc & m & Ts & Slot & Cell & Le).
refine(Yacf account_rate s _ _ _(CountFix.builder_counted s low_system_tail tx acc m Ms Hs Ts Slot Cell _)_).
2:{ unfold CountFix.counted_price;do 5 apply N.add_le_mono_l;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
intros z Rz fh _ _ _ Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
pose proof(Yn _ _ _ _ _ _ Root Az)as Rs.
refine(Ylcz account_rate economical_price z scan_limit Mz Hz(Outer z Az)_ _).
- intros x Rx Mx Hx;refine(YPG Qco2.witness_rate account_rate x _ _ _ _ Mx Hx _);[apply N.leb_le;vm_cast_no_check(eq_refl true)|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Az x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
End SystemBuilderFix.

Module BuilderFix.
Import Base words lemmas finite_map string mlstring panLang panSem asm Ast panProps Qa0 QU QT.
Import Qb6 QN Qdt Qb3 Qmq QHs Qdz Qoy QaH extra SourceSemantics QVA QTR list.
Import QhZ Qu1 QHX Qml QqF QUn QBx QXV QxP Qd3 QpJ QvI QeS QJ.
Import Qaa QhQ Qay QbP QaP Qa5 QzL Qat QzC Qah QbO Qax Classical Qdn.
Import QEW QG1 QvA QaM QaI QhO QagJ Qh4 QaT9 HostMemory QmQ QkJ Qws Qac.
Import Qgi Qgl QhM QJV Qam Qaf QbkD QbdZ QdYb QOT QiJ Qa0F QaOU QbQ9.
Import Q5l QdYc QbVQ Qbyl.
Open Scope N_scope.
Import QcRp Qb7x AccountFix CountFix OuterFix RateTerminal.
Local Opaque Ydw YbX source_work evaluate Yi guestAst.

Definition low_builder:N:=980000000000019.
Definition low_both:=OuterFix.low_scan_byte.

Lemma low_counted a d:
 22000<=d ->128*a<=d ->
 counted_price a (OuterFix.rest a d)<=low_builder+low_both*d.
Proof.
intros L D.
assert(F:counted_price 0 0<=2185711910178519)
 by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
assert(G:YI account_loop+scan_fee<=37661494271448)
 by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
assert(E:counted_price a(OuterFix.rest a d)=
 counted_price 0 0+(YI account_loop+scan_fee)*a+OuterFix.rest a d).
{ unfold counted_price;rewrite N.mul_0_r;lia. }
rewrite E;pose proof(N.mul_le_mono_r _ _ a G).
unfold OuterFix.rest,OuterFix.charge,OuterFix.YcaX,
 low_builder,low_both,OuterFix.low_scan_byte;lia.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys Yro z ->room sys<=room z+d) ->
(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych account_rate Yar sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(transaction_taken Ydh Yf7)
(YaI _ _(TxSites.packed Ydh Yf7)(YaI _ _ economical_rate (ScanTxFix.Yicr Ydh Yf7)))))).
intros input ctxt s0 k(Facts & Accounts & Packed & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga account_rate s Yro(low_builder+low_both*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(BuildRoute.Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs & Inside).
destruct(Accounts sys inc b Root Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).

destruct(Packed sys Root)as(Gap & Joint).
pose proof Ts as Tb;pose proof Slot as Sb;pose proof Cell as Cb.
change(room b)with(room(Yl b))in Took;rewrite <-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(Yaj(Yl b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(Yaj(Yl b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.

pose proof(Gap s At)as BaseRoom.
refine(Yacf account_rate s Yro _ _
 (CountFix.builder_counted s(OuterFix.rest(w2n m)d)
  tx acc m Ms Hs Ts Slot Cell _)
 (low_counted(w2n m)d ltac:(lia)ltac:(lia))).

intros z Rz fh Visit Entry Run Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Z.
pose proof(Joint inc b fh z Seen Build Fb
 (Yn _ _ _ _ _ _ Inside Visit)
 (eq_trans Entry Fs)Run
 (Yn _ _ _ _ _ _ Inside Rz)tx acc m Tb Sb Cb)as Pack.
refine(OuterFix.tail_from_low account_rate sys z(w2n m)d
 Mz Hz Pack ltac:(lia)(Bound z Z)_ _).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YPG Qco2.witness_rate account_rate x _ _ _ _ Mx Hx _);[apply N.leb_le;vm_cast_no_check(eq_refl true)|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
End Facts.
(* An oversized coefficient must be visible to the integrator. No fall-back
   to an all-rows literal in the per-transaction path. *)
Definition fits:=low_both<=?20000000000000.
Definition billed_flat:=low_builder.
Definition billed_bytes:=low_both.
Definition billed_delta:=low_heap_delta.
End BuilderFix.

Module CopyPaid.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN.
Import QzC QaP Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Qdz Qb3 QQ QDG Qqg.
Import QiJ Qh4 QRM QJ Qaa QcA Qcu QbO Qax QbP Qah QaS.
Import alist.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Import Qts.
Lemma copy_room {F} (s u:state 64 F)p:Yaay p=true ->mapped s ->has_heap s ->
 evaluate(p,s)=(None,u) ->room u+56<=room s.
Proof.
intros Q M H E;unfold Yaay in Q.
repeat match type of Q with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Q end.
apply bool_decide_spec in Q;subst.
destruct(Qb6G.YhD9 _ _ _ _ _ E)as(cb & cl & cr & cv & cz & Cn & Cb & Ct).
pose proof(Qb6G.Ydkj s _ _ cb cl cr Qb6G.Ydos M Cn ltac:(vm_cast_no_check(eq_refl(Some Qb6G.Ydos))))as ->.
rewrite(Qb6G.Yc61 cz u Ct);exact(Qb6G.YiaE(set_locals cl(dec_clock s))cz cv M H Cb).
Qed.
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Local Ltac settle c z:=lazymatch goal with |- ?l+owed _ _ _ <= ?rhs=>change(l+c*room z<=rhs)end;rewrite ?N.add_0_r;nia.
Lemma YhEC s p q a b:mapped s ->has_heap s ->floor_ok p=true ->Qdx.YbV s p a ->
(forall u,evaluate(p,s)=(None,u) ->room u+56<=room s) ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yga C u q b) ->Yga C s(Seq p q) (1+(a+(b-C*56))).
Proof.
intros M H Ok P Less Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(P _ _ _ L Nt J)as Le;injection W as <-.
split;[|intro R;exact(proj2(Yip p s u _ Ok M H L R))].
unfold owed;destruct(resumes(Some z))eqn:R;[pose proof(proj1(Yip p s u _ Ok M H L R));change(1+j+C*room u<=1+(a+(b-C*56))+C*room s);nia|change(1+j+0<=1+(a+(b-C*56))+C*room s);lia].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X.
destruct(Yip p s u _ Ok M H L eq_refl)as(_ & Hu);pose proof(Less u eq_refl)as Lt.
destruct(Q u eq_refl Hu _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+(b-C*56))+C*room s);nia|exact Y2].
Qed.
End Rules.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable R:list YeT.
Fixpoint walk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>if special R p then match p with
| Seq a b=>if Yaay a then plus(Some 1) (plus(YPa T X l a) (option_map(fun n=>n-C*56) (walk fuel(stay a l)b)))else plus(Some 1) (plus(walk fuel l a) (if gone l a then Some 0 else walk fuel(stay a l)b))
| If e a b=>let g:=flat(range l e)in plus(Some(YI p)) (if snd g=?0 then walk fuel(refine e false l)b else if 1<=?fst g then walk fuel(refine e true l)a else
match walk fuel(refine e true l)a,walk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end)
| Dec x _ e q=>plus(Some(YI p)) (walk fuel(setr x(range l e)l)q)
| DecCall x sh f args q=>plus(Some(YI p)) (match Ydb R f(List.map(range l)args)with Some n=>plus(Some n) (walk fuel(rdrop x l)q)|None=>
if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*QDW.gap_of f l args) (walk fuel(rdrop x l)q))else None end)
| panLang.Call kind f args=>if YhO p then plus(Some(YI p)) (plus(Ydb R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>walk fuel[]h|_=>Some 0 end))else None
| _=>None end else YPa T X l p end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YHg root start f args out.
Hypothesis Xs:YPt root start X.
Hypothesis Rs:List.Forall(Yfc C root start)R.
Theorem walk_ok fuel:forall p l n(s:state 64 F),walk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yga C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[walk]in Q].
destruct(special R p)eqn:Sp;[|destruct(Yaak T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(YMS C s p n Fl M H B)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(Yaay p1)eqn:Cp;apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
+ destruct(walk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
destruct(Yaak T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply YhEC;[exact M|exact H|exact Fl|exact B|intros u E;exact(copy_room s u p1 Cp M H E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YP _ _ _ _ E M)Hu(YbtB p1 l s u K E)).
+ apply at_seq;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(Ya4F p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YP _ _ _ _ E M)Hu(YbtB p1 l s u K E)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply at_if;[exact M|exact H|intros w V].
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in *.
+ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(walk fuel _ p1)as[a|];[|discriminate Q];destruct(walk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-.
intros r t k E Nt W;destruct(IH _ _ _ _ Qb Edge M H Kr r t k E Nt W)as[U V0];split;[lia|exact V0].
+ assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(walk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(walk fuel _ p2)as[b|];[|discriminate Q];injection Q as <-.
intros r t k E Nt W;destruct(IH _ _ _ _ Qa Edge M H Kr r t k E Nt W)as[U V0];split;[lia|exact V0].
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
apply at_call;[exact M|exact H| |exact Pure|].
+ intros body ls rt En;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
exact(YgKS C R root start Rs _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+ intros dst tag key hd en -> Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->).
assert(Cont:forall b,walk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yga C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(QIB.other_locals l y s en K Oth)). }
destruct(Ydb R _ _)as[a0|]eqn:Rt.
+ apply Ykq in Q as(a & b & [= <-] & Qb & ->);apply YhEA;[exact M|exact H| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
exact(YgKS C R root start Rs _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+ destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply Ykq in Q as(a & b & Qa & Qb & ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as <-.
destruct(walk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
assert(Flat:forall body ls rt,QJ.entry_call s f args body ls rt ->Qdx.YbV(set_locals ls(dec_clock s))body a1).
{ intros body ls rt En r t k E Nt W;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
exact(proj1(Yabj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
}
destruct(N.eq_dec(QDW.gap_of f l args)0)as[Zero|Pos].
* rewrite Zero,N.mul_0_r,N.sub_0_r;exact(YcHU C s y sh f args p a1 c M H Flat Fl(Cont c eq_refl)).
* apply QIB.at_grow;[exact M|exact H|exact Flat|exact Fl| |exact(Cont c eq_refl)].
intros body ls rt v z En E;unfold QDW.gap_of in Pos|-*.
destruct(YfA f QIB.alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(QIB.alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs & V & L & _);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as <-;
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite QIB.alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
 
Local Opaque walk.
Definition Yb4e fuel(a:mlstring*list rng):list YeT:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match walk fuel(List.combine(List.map fst ps) (snd a))p with None=>R
| Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma YjMn fuel a:List.Forall(Yfc C root start)(Yb4e fuel a).
Proof.
unfold Yb4e;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(walk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in *;rewrite D in D';injection D' as <- <- <-.
refine(walk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition YkZ C T X fuel l R:list YeT:=List.fold_left(fun R a=>Yb4e C T X R fuel a)l R.
Lemma Yup {F:Type} root(start:state 64 F)C T X fuel l:(forall f args out,T f args=Some out ->YHg root start f args out) ->YPt root start X ->
forall R,List.Forall(Yfc C root start)R ->List.Forall(Yfc C root start) (YkZ C T X fuel l R).
Proof. intros Ts Xs;induction l as[|a l IH];intros R E;[exact E|unfold YkZ in *;cbn[List.fold_left];apply IH;exact(YjMn C T X R root start Ts Xs E fuel a)]. Qed.
End CopyPaid.

Module SignerFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QG QMT QaH Qay QN QT QJ QBz QMd Qb0.
Import Qjw QsH Qbj QaQ QhZ Qdn QEW Qbh Qam Qgi Qgl QmQ QvI Qa5.
Open Scope N_scope.
Import QiJ QSc QJ9 QJ Qml QLz QuR Qt9 Qyk Qnj Qb6 Qdt Qts QwZ.
Import Qi2 Qqg Qh4 words Q6A Qgi Qgl QKF QNZ QIB Q3f Qacy Qbvn Qb0O.
Import ListNotations.
Definition lean_rate:N:=ScanFix.lean_builder_rate.
Local Opaque QIB.grow QaWw.tier Qts.walk Q1e.lwalk CopyPaid.walk CopyPaid.YkZ.
Import Qade.
Definition more_extras:=List.app QaEP.more_extras [(strlit "decode_account_from_leaf",QcoK.leaf_cost)].
Local Abbreviation ws_quote:=(grow lean_rate(op_rows more_extras)op_loops 100%nat[]
 (Yh guestFn_ws_get_account_optional)).
Definition ws_fee:=Eval vm_compute in HeapPairing.value ws_quote.
Lemma ws_ok:ws_quote=Some ws_fee.
Proof. vm_cast_no_check(eq_refl(Some ws_fee)). Qed.
Lemma ws_entry_full {F} root(start:state 64 F):
List.Forall(Ycg root start)more_extras ->
Yfc lean_rate root start(strlit "ws_get_account_optional",([top],ws_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)Qb0O.ws_decl)).
subst body;exact(grow_ok lean_rate _ _ root start(op_rows_hold root start _ G) (op_loops_hold root start)100%nat _[]_ s ws_ok R M H(knows_none F s)).
Qed.
Lemma expand {F} root(start:state 64 F):List.Forall(Ycg root start)extras ->
 List.Forall(Ycg root start)more_extras.
Proof.
intro G;unfold more_extras;apply List.Forall_app;split;[exact(QaEP.more_given _ _ G)|].
constructor;[exact(List.Forall_inv(ReadFix.seed_ok root start))|constructor].
Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ycg root start)extras ->
 Yfc lean_rate root start(strlit "ws_get_account_optional",([top],ws_fee)).
Proof. intro G;exact(ws_entry_full _ _ (expand _ _ G)). Qed.
Definition htab_set_row:YeT:=(strlit "htab_set",([top;top;top],Qbyc.YbPQ)).
Lemma htab_set_paid {F} root(start:state 64 F):Yfc lean_rate root start htab_set_row.
Proof.
intros ps body sh D s vs At M H _ _ _.
change(FLOOKUP Yi(strlit "htab_set")=Some(ps,(body,sh)))in D.
assert(B:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))
 by(vm_cast_no_check(eq_refl(Some(Yh guestFn_htab_set)))).
rewrite D in B;injection B as ->.
refine(Qts.YMS lean_rate s _ _ _ M H _);[vm_cast_no_check(eq_refl true)|].
intros r t k;exact(Qbyc.YbyW F s r t k M).
Qed.
Definition get_code_row:YeT:=(strlit "get_code",([top;top],QcAD.YdnI)).
Lemma get_code_paid {F} root(start:state 64 F):Yfc lean_rate root start get_code_row.
Proof.
intros ps body sh D s vs At M H _ _ _.
change(FLOOKUP Yi(strlit "get_code")=Some(ps,(body,sh)))in D.
assert(B:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "get_code"))=Some(Yh guestFn_get_code))
 by(vm_cast_no_check(eq_refl(Some(Yh guestFn_get_code)))).
rewrite D in B;injection B as ->.
refine(Qts.YMS lean_rate s _ _ _ M H _);[vm_cast_no_check(eq_refl true)|].
intros r t k;exact(@QcAD.YfET F s r t k M).
Qed.
Definition YhE2:=List.app(List.map(fun f=>(strlit f,tops f))
 ["record_pre_state_read";"warm_address";"jset";"set_account";"destroy_account";"modify_state_commit";
 "get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";
 "account_exists";"validate_authorization_checks";"increment_nonce"])
 [(strlit "set_code",[top;top;(0,23)])].
Definition Yebm:=CopyPaid.YkZ lean_rate(op_rows more_extras)op_loops 200 YhE2
 [(strlit "ws_get_account_optional",([top],ws_fee));htab_set_row;get_code_row].
Lemma rows_hold {F} root(start:state 64 F):List.Forall(Ycg root start)more_extras ->
 List.Forall(Yfc lean_rate root start)Yebm.
Proof.
intro G;unfold Yebm;apply CopyPaid.Yup;[exact(op_rows_hold _ _ _ G)|apply op_loops_hold|].
constructor;[exact(ws_entry_full _ _ G)|constructor;[apply htab_set_paid|constructor;[apply get_code_paid|constructor]]].
Qed.
Local Abbreviation Yebn:=(CopyPaid.walk lean_rate(op_rows more_extras)op_loops Yebm 200[]).
Import Qh4 Qt9 QJv QbL1 Qb0M QaSQ QdeE QUg QuR QdUc.
(* A failed per-authority guard must fail signer_checked. *)
Local Abbreviation signer_quote:=(low_rate Yebn lean_rate YcBy).
Definition signer_flat:=Eval vm_compute in HeapPairing.value signer_quote.
Lemma signer_checked:signer_quote=Some signer_flat.
Proof. vm_cast_no_check(eq_refl(Some signer_flat)). Qed.
Local Opaque op_rows op_loops low_rate Yeg YkZ grow walk.
Theorem signer_delegation:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)signer_flat).
Proof.
intro O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|exact(List.Forall_inv_tail(G s At))]. }
assert(Env:Ykr (Yh guestFn_set_delegation)s(YaZ YcBy)).
{ refine(QuR.put_given _ _ _(strlit "recover_authority",YaK0) (YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm))_).
refine(YhB _ _ "recover_authority" _ _ _(Yfu _ _ _ _(Yg7i _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end. }
assert(Ge:List.Forall(Ycg(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|constructor;[apply leaf_given|constructor]]. }
pose proof(expand _ _ Ge)as Gx.
refine(low_rate_ok Yebn(Yh guestFn_set_delegation)s lean_rate YcBy Env _ _ signer_checked s(reached_root _ _)).
intros p n W z Re M H;exact(CopyPaid.walk_ok lean_rate _ op_loops _ _ _(op_rows_hold _ _ _ Gx)
 (op_loops_hold _ _) (rows_hold _ _ Gx) 200%nat p[]n z W Re M H(Qnj.knows_none _ z)).
Qed.
Lemma signer_below_1e18:signer_flat<=1000000000000000000.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
End SignerFix.
Open Scope N_scope.
Lemma signer_small : SignerFix.signer_flat <= 10000000000000000000.
Proof. apply N.leb_le; vm_cast_no_check (eq_refl true). Qed.

Module GrowFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission List QQ QJ Qh4 Qnj Qqg Qafp QNZ QxZ QDW.
Import Qauz Q74 QqD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations Qbyc Qbvw Qj8 Q8C Qi2 QN QT.
Definition lean_rate:=ScanFix.lean_builder_rate.
Lemma grow_decl:FLOOKUP Yi(strlit "htab_grow")=
 Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)).
Proof. vm_cast_no_check(eq_refl(Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))). Qed.
Theorem grow_alive {F} root(start:state 64 F):Yfp lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
change(FLOOKUP Yi(strlit "htab_grow")=Some(ps,(body,sh)))in D.
rewrite grow_decl in D;injection D as _ <- _.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(YfA m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(@grow_eats F s t r I M H E S)as(X & Y);pose proof(@grow_work F s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(apply N.leb_le;vm_cast_no_check(eq_refl true));cbn[fst snd];nia.
Qed.
Definition YbNH:=known(setters |+ (strlit "htab_del",1255862677366)) [].
Definition YbNG:=YbaT(fun _ _ _=>None).
Definition YbOK:=Ypt lean_rate YbNH YbNG[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Local Opaque awalk.
Local Abbreviation Yb9D p:=(awalk lean_rate YbNH YbNG[]YbOK 200[]p).
Definition YbvR:=Eval vm_compute in match Yb9D journal_body with Some n=>n|None=>0 end.
Lemma YkoI:awalk lean_rate YbNH YbNG[]YbOK 200[]journal_body=Some YbvR.
Proof. vm_cast_no_check(eq_refl(Some YbvR)). Qed.
Local Opaque awalk.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma YeYk:holds root start YbNH.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(YmI _ _ _ _ _ _(Yg5u F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))end)).
Qed.
Lemma YeHM:YPt root start YbNG.
Proof. apply YbrB,YdeP;intros l e q n Q;discriminate. Qed.
Lemma YgYd:List.Forall(Yfp lean_rate root start)YbOK.
Proof.
unfold YbOK;apply YavK;[exact YeYk|exact YeHM|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque YbOK journal_body awalk YbvR YbNH YbNG.
Lemma YkS7 s:reached root start journal_body s ->mapped s ->has_heap s ->YhV lean_rate s journal_body YbvR.
Proof.
intros R M H;refine(YcfZ lean_rate YbNH YbNG[]YbOK root start YeYk YeHM(List.Forall_nil _)YgYd 200%nat journal_body[]YbvR s YkoI R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End GrowFix.

Module RestoreFix.
Import words lemmas asm Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics.
Import NatE SubmissionModel Observations Ast GasLimit HostMemory Submission Qaf Qat Qbe QfI Qdf Qac QazD.
Import QaM QaB QaZ QaL QrK Qar Qch QaU Qax QcR Qah Qa4e Qab QN.
Import QT Qdt QJ QdC Qam QvA QpJ QhO QGn QMc QKm Q91 QaTt Qml.
Import QUo QmQ Qb0 Qib QaDZ Qa0B QaJ5 Qb6 Qjw QG QU QcE QaP QQ.
Import QDB QXU Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QbP Qdn.
Import Qau6 QbiX Qh4 QiJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNZ Qbvw GrowFix Lia.
Local Opaque restore_pass YbvR.
Theorem YkBb {F} root(start s:state 64 F):
reached root start YEQ s ->mapped s ->has_heap s ->
Yga lean_rate s YEQ(restore_pass+4+(4+YbvR)*YCO s).
Proof.
intros At M Hp.
refine(paid_early_exit lean_rate root start journal_guard journal_body(fun st n=>n=YCO st)
YbvR restore_pass _ _ _(YCO s)s At M Hp eq_refl).
- apply YFS;[vm_cast_no_check(eq_refl true)|].
intros x r t k _;exact(@Ye7 F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+ exact(proj1(YkS7 root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+ exfalso;exact(Yih journal_body eq_refl x t _ E).
- intros st n v res u _ Map -> Guard Nz Pos Run Nt.
assert(Positive:0<YCO st).
{ destruct(Yaj1 st v Guard Nz)as(snap & len & S & L & Less);unfold YCO,Ya in *;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+ exfalso;exact(Yih journal_body eq_refl(dec_clock st)u _ Run).
+ exists(YCO u);split;[exact(YcVc(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.
Definition YeHz:=restore_pass+4+(4+YbvR)*YbC.
Definition open_fee:N:=Eval vm_compute in 1+(YeHz+2).
Definition YdQI:N:=Eval vm_compute in Q4n.YRm.
Theorem YkBc {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->
Ych lean_rate QG.entry_call start(Yh guestFn_state_restore)open_fee.
Proof.
intros start Decl M.
change(Ych lean_rate QG.entry_call start(Seq YEQ(panLang.Return(Const(n2w 0)))) (1+(YeHz+2))).
apply paid_seq.
2:{ apply YFS;[vm_cast_no_check(eq_refl true)|].
intros x r t k _;refine(@Ye7 F _ restore_lookup_env _ _ _ x r t k);match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))end. }
intros s At Ms Hs;destruct(YeCL before initial Decl)as(Count & Cap).
destruct(YeVX start(proj1 M)Count)with(p:=YEQ)(s:=s)as(n & C & Le).
- intros en Seen _;destruct(YeWg start(proj1 M)Cap _ _ Seen)as(live & Check & Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YeVW start u(proj1 M)R).
- exact At.
- intros r t k E G W;destruct(YkBb _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold YeHz;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
Local Opaque evaluate Yi guestAst QaH.source_work.
Lemma normal_fee_spec:YdQI=Q4n.YRm.
Proof. vm_cast_no_check(eq_refl Q4n.YRm). Qed.
Lemma normal_fee_value:YdQI=51705406983383.
Proof. vm_cast_no_check(eq_refl 51705406983383). Qed.
Lemma normal_fee_ceiling:YdQI<=660000000000000000.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma quick_fee_value:QbBI.quick_price=31855214599.
Proof. vm_cast_no_check(eq_refl 31855214599). Qed.
End RestoreFix.

Module RestoreZero.
Import Base Classical words lemmas finite_map string mlstring panLang panSem panProps.
Import Ast List Lia NArith QN QT QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst QaH.source_work.

Lemma same_snapshot {F}(s:state 64 F):
 FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)Qj8.journal_key ->
 Qj8.YCO s=0.
Proof.
 intro E;unfold Qj8.YCO;rewrite E.
 destruct(FLOOKUP(globals s)Qj8.journal_key)as[[[w]| | ]|];cbn;lia.
Qed.

Lemma zero_work {F}(s:state 64 F):
 mapped s ->Qj8.YCO s=0 ->
 Qdx.YbV s(Yh guestFn_state_restore)RestoreFix.YdQI.
Proof.
 intros M Z r t k E Nt W.
 pose proof(Qbvw.restore_work s t r k M E Nt W)as B.
 rewrite Z,N.mul_0_r,N.add_0_r in B.
 eapply N.le_trans;[exact B|apply N.leb_le;vm_cast_no_check(eq_refl true)].
Qed.

Lemma no_replay {F}(s:state 64 F):
 mapped s ->
 FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)Qj8.journal_key ->
 Qdx.YbV s(Yh guestFn_state_restore)RestoreFix.YdQI.
Proof. intros M S;exact(zero_work s M(same_snapshot s S)). Qed.
End RestoreZero.

Module RestoreReplay.
Import Base Classical words panLang panSem Ast NArith QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst QaH.source_work.

Lemma replay {F}(x y:state 64 F):
 mapped x ->Qa4Q.YaRf x ->Qac.Yl y=Qac.Yl x ->
 Qdx.YbV y(Yh guestFn_state_restore)RestoreFix.YdQI.
Proof.
 intros M L E;rewrite RestoreFix.normal_fee_spec.
 exact(Qcn2.live_entry_credit x y M L E).
Qed.
End RestoreReplay.

Module RestoreRows.
Import Base Classical words lemmas finite_map alist string mlstring asm panLang panSem panProps ffi.
Import Challenge SourceSemantics NatE Observations Ast GasLimit HostMemory Parameters panSem.
Import List ListNotations Lia NArith Bool.
Import QN QT QQ QJ Qaf Qaa Qab Qac Qh4 Qgi Qgl Qax Qbk QaU QaQ Qft QdH.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation rest:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst QaH.source_work.

Definition priced(start:T):Prop:=forall row fin,
 reached QG.entry_call start Qb0.Yd1 row ->evaluate(Qb0.Yd1,row)=(None,fin) ->
 Ycj Qb0.Yd1 row rest RestoreFix.YdQI.

Lemma project C(start row fin x:T):
 priced start ->reached QG.entry_call start Qb0.Yd1 row ->
 evaluate(Qb0.Yd1,row)=(None,fin) ->reached Qb0.Yd1 row Qam.Yar x ->
 Ych C Qam.Yar x rest RestoreFix.YdQI.
Proof.
 intros P Site Run Here;apply YFS;[exact QbBI.Ykms|].
 intros s r t j Inside.
 exact(P row fin Site Run s r t j(Yn _ _ _ _ _ _ Here Inside)).
Qed.

Definition undo(p:prog 64):bool:=match p with
|Seq(While(panLang.Cmp _(Var Local k)(Var Global m))_)_=>
 bool_decide(k=strlit "snap" /\ m=strlit "journal_n")
|_=>false end.

Definition preparation_mark(p:prog 64):bool:=match p with
|If _(DecCall k _ f [] _) _=>
 bool_decide(k=strlit "prep_snapshot" /\ f=strlit "state_snapshot")
|_=>false end.

Definition post_open_mark(p:prog 64):bool:=match p with
|Seq panLang.Skip(Seq q _)=>preparation_mark q
|_=>false end.

Definition creation_mark(p:prog 64):bool:=match p with
|Seq(If _(Dec k _ _ _) _)(Seq(panLang.Call _ f _)(panLang.Return(Var Local c)))=>
 bool_decide(k=strlit "parent") && bool_decide(f=strlit "state_restore") &&
 bool_decide(c=strlit "child")
|_=>false end.

Definition outer p:=post_open_mark p || creation_mark p.
Definition inner p:=QdYi.Yc7a p || (preparation_mark p || creation_mark p).

Definition skip_outer:=outside_names(List.map strlit
 ["state_restore";"finish_child";"frame_epilogue";"run_frames"]).

Definition skip_inner:=outside_names(List.map strlit
 ["state_restore";"finish_child";"frame_epilogue"]).

Lemma routes:
 List.forallb(cut_entry outer undo skip_outer)(functions guestAst)=true /\
 Ye0 outer undo skip_outer Qb0.Yd1=true /\
 Ye0 outer undo skip_outer rest=false /\
 List.forallb(cut_entry inner undo skip_inner)(functions guestAst)=true /\
 Ye0 inner undo skip_inner Yax=true /\
 Ye0 inner undo skip_inner rest=false /\
 YeS post_open_mark QG.entry_call=[Yax] /\
 YeS creation_mark QG.entry_call=[QcQ.Yiv] /\
 YeS preparation_mark QG.entry_call=[preparation] /\
 YeS QdYi.Yc7a QG.entry_call=[Qa1.YU].
Proof.
 repeat apply conj;
 match goal with |- _ = ?v => vm_cast_no_check(eq_refl v) end.
Qed.

Lemma identify mark p q(start s:T):
 YeS mark QG.entry_call=[p] ->code start=Yi ->
 reached QG.entry_call start q s ->mark q=true ->q=p.
Proof.
 intros Cat C R Hit;pose proof(Yc9 mark QG.entry_call start s q C R Hit)as I.
 rewrite Cat in I;destruct I as[H|[]];exact(eq_sym H).
Qed.

Lemma clean_tail(row fin s:T):
 code row=Yi ->evaluate(Qb0.Yd1,row)=(None,fin) ->
 reached Qb0.Yd1 row Yax s ->QdYi.clean(fst(evaluate(Yax,s))).
Proof.
 intros C Run R;destruct QdYi.round_only as(_ & Closed & Tables & Top).
 assert(W:forall q u,reached Qb0.Yd1 row q u ->
   QdYi.clean(fst(evaluate(q,u))) \/
   excludes_site QdYi.Yc7a QZd.outside_driver q=true).
 { intros q u Path;induction Path as[|a v b y P IH E].
   - left;rewrite Run;exact Logic.I.
   - pose proof(YN _ _ C _ _ P)as Ca;destruct IH as[Ok|Off].
     + exact(QdYi.clean_edge _ _ _ _ Ca E(YaT _ _ Tables _ _ _ _ C Top P)Ok).
     + right;exact(YDk _ _ Closed _ _ _ _ Ca E Off). }
 destruct(W _ _ R)as[Ok|Off];[exact Ok|].
 assert(B:excludes_site QdYi.Yc7a QZd.outside_driver Yax=false)
   by(vm_cast_no_check(eq_refl false)).
 rewrite B in Off;discriminate.
Qed.

Definition in_region(start:T)(p:prog 64)(x:T):Prop:=
 exists s,reached QG.entry_call start p s /\ reached p s rest x.

Lemma split_path(start row fin x:T):
 code start=Yi ->reached QG.entry_call start Qb0.Yd1 row ->
 evaluate(Qb0.Yd1,row)=(None,fin) ->reached Qb0.Yd1 row rest x ->
 in_region start Qa1.YU x \/ in_region start QcQ.Yiv x \/
 exists s,reached QG.entry_call start Yax s /\ reached preparation s rest x /\
 QdYi.clean(fst(evaluate(Yax,s))).
Proof.
 intros C Site Run R.
 destruct routes as(A & B & D & F & G & H & Op & Cr & Pr & Rd).
 pose proof(YN _ _ C _ _ Site)as Co.
 destruct(Yft outer undo skip_outer A _ _ _ _ Co B D R)as(q & s & K & P & L).
 pose proof(Yn _ _ _ _ _ _ Site P)as S.
 unfold outer in K;apply Bool.orb_true_iff in K as[K|K].
 2:{ pose proof(identify _ _ _ _ _ Cr C S K)as Eq;subst q.
     right;left;exists s;exact(conj S L). }
 pose proof(identify _ _ _ _ _ Op C S K)as Eq;subst q.
 pose proof(YN _ _ C _ _ S)as Cs.
 destruct(Yft inner undo skip_inner F _ _ _ _ Cs G H L)as(p & u & J & V & W).
 pose proof(Yn _ _ _ _ _ _ S V)as U.
 unfold inner in J;apply Bool.orb_true_iff in J as[J|J].
 { pose proof(identify _ _ _ _ _ Rd C U J)as E;subst p.
   left;exists u;exact(conj U W). }
 apply Bool.orb_true_iff in J as[J|J].
 - pose proof(identify _ _ _ _ _ Pr C U J)as E;subst p.
   pose proof(Qa8S.YlFW s u s Cs V(Qahg.Ybiy s))as Eq;subst u.
   right;right;exists s;exact(conj S(conj W(clean_tail _ _ _ Co Run P))).
 - pose proof(identify _ _ _ _ _ Cr C U J)as E;subst p.
   right;left;exists u;exact(conj U W).
Qed.

Definition safe f:=QZd.outside_driver f && skip_inner f.
Definition conflict p:=negb(QJp.separated undo safe p).

Lemma prep_tables:
 List.forallb(YaE undo safe)(functions guestAst)=true /\
 List.forallb(YaE conflict QZd.outside_driver)(functions guestAst)=true /\
 excludes_site conflict QZd.outside_driver preparation=true /\
 safe(strlit "state_snapshot")=true /\ safe(strlit "depth0_prepare")=true /\
 undo rest=true /\ excludes_site undo safe rest=false.
Proof.
 repeat apply conj;
 match goal with |- _ = ?v => vm_cast_no_check(eq_refl v) end.
Qed.

Lemma unique(s x y:T):
 code s=Yi ->reached preparation s rest x ->reached preparation s rest y ->x=y.
Proof.
 intros C X Y;destruct prep_tables as(A & B & D & _ & _ & Hit & Off).
 assert(Ok:forall q u,reached preparation s q u ->QJp.separated undo safe q=true).
 { intros q u R;pose proof(YaT _ _ B _ _ _ _ C D R)as E.
   unfold conflict in E;exact(proj1(Bool.negb_false_iff _)E). }
 exact(proj2(QJY.YaBa undo safe A preparation s rest x
  (QJY.YUO undo safe A preparation s rest x C Ok X Off)Hit C rest y
  (QJY.YUO undo safe A preparation s rest y C Ok Y Off)Hit)).
Qed.

Lemma handler_step dst tag key h f args(s:T)b ls rt exn(u:T)sh:
 QJ.entry_call s f args b ls rt ->
 evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->
 FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->is_valid_value s Local key exn=true ->
 exists y:T,fst(evaluate(panLang.Call(Some(dst,Some(tag,(key,h))))f args,s))=
            fst(evaluate(h,y)).
Proof.
 intros(vs & A & L & Nz) B K S V.
 exists(set_var key exn(set_locals(locals s)u)).
 rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body].
 rewrite A,L,(proj2(N.eqb_neq _ _)Nz),fix_clock_evaluate,B,
  (proj2(bool_decide_spec _)eq_refl),K,(proj2(bool_decide_spec _)S),V.
 reflexivity.
Qed.

Lemma caught(s x:T):code s=Yi ->reached YI7 s rest x ->
 exists h:T,fst(evaluate(YI7,s))=fst(evaluate(YjZ,h)).
Proof.
 intros C R;destruct prep_tables as(A & _ & _ & _ & Safe & Hit & _).
 unfold YI7 in R |- *.
 destruct(Qbi.Ya5 _ _ _ _ R)as[[D _]|(p & v & E & Tail)];[discriminate D|].
 inversion E;subst.
 - exfalso;refine(Qa4W.outside_run _ _ A _ _ rest x _ _ Hit Tail);[exact C|].
   eapply(Yeh _ _ A);[exact C|eassumption|exact Safe].
 - eapply handler_step;first[eassumption|reflexivity].
Qed.

Lemma trace_result(s x:T):code s=Yi ->reached preparation s rest x ->
 exists h:T,fst(evaluate(preparation,s))=fst(evaluate(YjZ,h)).
Proof.
 intros C R;destruct prep_tables as(A & _ & _ & Safe & _ & Hit & _).
 rewrite(proj1 prep_shape)in R |- *.
 destruct(Qa4W.down_if undo _ _ _ s rest x eq_refl Hit R)as(w & _ & D & E & _).
 destruct(negb(bool_decide(w=n2w 0)))in D,E.
 2:{ exfalso;exact(Qa4W.outside_run _ _ A panLang.Skip s rest x C eq_refl Hit D). }
 unfold Yaer in D.
 destruct(Qa4W.down_call _ _ A _ _ _ _ _ s rest x D C eq_refl Hit Safe)
   as(v & m & P & Cm & E1).
 unfold YaZg in P.
 destruct(Qa4W.down_dec undo _ _ _ _ _ rest x eq_refl Hit P)as(a & _ & L & E2 & _).
 unfold Ybeq in L.
 destruct(Qa4W.down_dec undo _ _ _ _ _ rest x eq_refl Hit L)as(b & _ & F & E3 & _).
 match type of F with
 | reached _ ?st _ _ => destruct(caught st x Cm F)as(h & Eh)
 end.
 exists h;exact(eq_trans E(eq_trans E1(eq_trans E2(eq_trans E3 Eh)))).
Qed.

Lemma returns(s x:T):code s=Yi ->reached preparation s rest x ->
 QdYi.clean(fst(evaluate(Yax,s))) ->
 exists ret t,evaluate(preparation,s)=(Some(panSem.Return ret),t) /\
              evaluate(Yax,s)=(Some(panSem.Return ret),t).
Proof.
 intros C R Ok;destruct(trace_result s x C R)as(h & E).
 destruct(evaluate(YjZ,h))as[r z]eqn:H in E.
 destruct(Qaln.YcXh YjZ eq_refl h z r H)as[NB NC].
 destruct r as[r|];[|exfalso;exact(Ql4.Yctb _ (proj2 prep_shape) h z H)].
 destruct(evaluate(preparation,s))as[v t]eqn:P in E;cbn[fst]in E;subst v.
 assert(A:evaluate(Yax,s)=(Some r,t)).
 { change(evaluate(Seq panLang.Skip(Seq preparation prepared),s)=(Some r,t)).
   rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip).
   change(evaluate(Seq preparation prepared,s)=(Some r,t)).
   rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,P;reflexivity. }
 rewrite A in Ok.
 destruct r;try solve[exfalso;exact Ok|exfalso;apply NB;reflexivity|exfalso;apply NC;reflexivity].
 eexists;exists t;exact(conj P A).
Qed.

Lemma entry_link(s h x t:T)ret:
 code s=Yi ->reached preparation s rest x ->reached preparation s YjZ h ->
 evaluate(YjZ,h)=(Some(panSem.Return ret),t) ->
 Yl x=Yl h /\ (QAE.Yzg h ->Qj8.YCO x=0).
Proof.
 intros C R Inh Run;pose proof(YN _ _ C _ _ Inh)as Ch.
 destruct(QaCC.Yaea h t ret Run)as(Site & Ended).
 rewrite(proj2 QaCC.cleanup_order)in Site,Ended.
 destruct(QaB.YaB QaCC.journal_call QaCC.Yw7 h t ret eq_refl Ended)as(u & Call & _).
 pose proof(Qc0.YkY _ _ _ _ Call)as Nz.
 destruct(Qav.YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & _).
 assert(En:QJ.entry_call h(strlit "state_restore")[Var Local(strlit "prep_snapshot")]b ls rt)
   by(exists vs;exact(conj Args(conj L Nz))).
 assert(Path:reached preparation s b(set_locals ls(dec_clock h))).
 { eapply reached_child.
   - eapply reached_child;[exact(Yn _ _ _ _ _ _ Inh Site)|apply seq_left_run].
   - eapply called_run;exact En. }
 cbn[extra.OPT_MMAP eval]in Args.
 destruct(FLOOKUP(locals h)(strlit "prep_snapshot"))as[val|]eqn:V in Args;
   [injection Args as <-|discriminate Args].
 assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(rest,One)))
   by(vm_cast_no_check(eq_refl(Some([(strlit "snap",One)],(rest,One))))).
 unfold lookup_code in L;rewrite Ch,Fn in L.
 destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
 rewrite(unique s x _ C R Path).
 split;[reflexivity|intro Sync;apply RestoreZero.same_snapshot].
 change(Some val=FLOOKUP(globals h)(strlit "journal_n")).
 exact(eq_trans(eq_sym V)Sync).
Qed.

Lemma handler input ctxt s0 k:
 start_setup input ctxt s0 k ->let start:=set_clock k s0 in
 mapped start ->Qai.YC QG.entry_call start 1 ->Qai.YB QG.entry_call start 1 ->
 Qwr.Ypg start ->QC8.YlS 2 s0 k ->
 forall s x,reached QG.entry_call start Yax s ->reached preparation s rest x ->
 QdYi.clean(fst(evaluate(Yax,s))) ->Qdx.YbV x rest RestoreFix.YdQI.
Proof.
 intros D start M U P Meter Late s x Root R Ok;unfold start_setup in D.
 pose proof(YN _ _ (proj1 M) _ _ Root)as C.
 pose proof(Yn _ _ _ _ _ _ Root(Qahg.Ybiy s))as At.
 destruct(returns s x C R Ok)as(ret & t & Run & Whole).
 destruct(QbUZ.Ygud start s(proj1 M)Root)
   as(o & ls & rt & child & z & m & Ro & Enter & Opened & Es & _).
 assert(Ptr:QU.Ya s(strlit "child")child).
 { rewrite Es;unfold QU.Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
 pose proof(Qft.YauT 12 _ Yax(proj2 Qft.child_return_checks)
   s t (Some(panSem.Return ret)) child Ptr Whole)as Val.
 change(ret=ValWord child)in Val;subst ret.
 destruct(QAE.YkeF s t _ C Run)as(u & last & Site & U0 & Snap & Catch & _).
 destruct(QAE.YkeM u last _(YN _ _ C _ _ Site)Catch)
   as(en & failed & exn & h & En & Dp & Throw & H & LocalSnap & Hit & Ret).
 pose proof(Yn _ _ _ _ _ _ Site Hit)as Inh.
 destruct(entry_link s h x last _ C R Inh Ret)as(Eq & Zero).
 destruct(N.eq_dec(Qj8.YCO x)0)as[Z|NZ].
 { exact(RestoreZero.zero_work x(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At R))Z). }
 refine(RestoreReplay.replay h x(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Inh))_ Eq).
 apply(Qbkr.YkH0 failed h H).
 assert(Change:FLOOKUP(globals failed)(strlit "journal_n")<>
               FLOOKUP(globals en)(strlit "journal_n")).
 { intro Same;apply NZ,Zero;unfold QAE.Yzg in Snap |- *.
   rewrite LocalSnap,Snap,(f_equal(@globals _ _)H:globals h=globals failed),Same.
   now rewrite(f_equal(@globals _ _)En:globals en=globals u). }
 destruct(Qfc.Y1z input ctxt s0 k o ls rt z child 0 D U P Ro Enter Opened(N.le_0_l _))
   as(Packet & Layout).
 assert(Lay:Qfc.opened_child_layout s child)by(rewrite Es;exact Layout).
 assert(Pkt:QdE.Ylw s child)by(rewrite Es;exact Packet).
 destruct(QQ8.Ya5i input ctxt s0 k s child 0 D U P At(N.le_0_l _)(proj1(proj2 Lay)))
   as(msg & Value & Ext).
 pose proof(Yn _ _ _ _ _ _ Site Dp)as InD.
 pose proof(Yn _ _ _ _ _ _ At InD)as Seen.
 pose proof(path_mapped _ _ _ _ M Seen)as Me.
 pose proof(eq_trans En U0)as Entry.
 assert(A:QaE.YD en child).
 { unfold QaE.YD;rewrite(f_equal(@globals _ _)Entry:globals en=globals s).
   exact(proj1(proj2 Lay)). }
 assert(V:QY.Yj en child 112=panSem.Word msg).
 { unfold QY.Yj;rewrite(f_equal(@memory _ _)Entry:memory en=memory s);exact Value. }
 pose proof(QC8.Ya5H 2 s0 k _ _ _ _ Late At Run)as Time.
 pose proof(QC8.Ya5H 2 s0 k _ _ _ _ Late Seen Throw)as Last.
 pose proof(Qbmj.Yiu0 input ctxt s0 k 1 D U P
   (Qb0f.Yiu1 input ctxt s0 k 0 D Meter(N.le_0_l _)U P
    (Qdbr.Yh2f input ctxt s0 k 0 D Meter(N.le_0_l _)U P)))as Live.
 refine(Live s en failed child msg exn h t At Lay Pkt InD Entry Inh H
   Run ltac:(lia) V Ext Throw ltac:(lia) Change _).
 intros(te & Env & Null);apply Change.
 assert(Cells:Qb1.YdJ child).
 { apply Qb1.YkS;rewrite <-(proj2 Me);apply(Qbq.Yca en child _ Me(proj1 Lay));
   [lia|reflexivity|lia|reflexivity]. }
 exact(QsJ.Yaq1 en failed child msg te _ Me A(proj1 Lay)Cells V Ext Env Null Throw eq_refl).
Qed.

Lemma late:covered_starts(fun _ _ s0 k=>QC8.YlS 2 s0 k ->priced(set_clock k s0)).
Proof.
 refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ QhM.Ydh
   (YaI _ _ QkJ.Yf7(YaI _ _ Qaa9.undo_inside_rounds Qco5.Yhg6))))).
 intros input ctxt s0 k(D & Facts & (Meter & _) & Frames & Create)
   Late row fin Site Run x r t j Path Mx E Nt W.
 unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts.
 destruct Facts as(M & Sites & _).
 destruct(split_path _ _ _ _(proj1 M)Site Run Path)
   as[(s & At & L)|[(s & At & L)|(s & At & L & Ok)]].
 - rewrite RestoreFix.normal_fee_spec;exact(Frames s At x r t j L Mx E Nt W).
 - rewrite RestoreFix.normal_fee_spec;exact(Create s At x r t j L Mx E Nt W).
 - pose proof(Qau.Yad _ _ _ D)as Bs.
   destruct(QdC.YhG(set_clock k s0)M Bs(QcB.YhK _(proj1 M)Sites))as(U0 & P0).
   destruct(Qcx.YcH _ _ _ U0 P0)as(U & P).
   exact(handler input ctxt s0 k D M U P Meter Late s x At L Ok r t j E Nt W).
Qed.

Theorem covered:Qgi.covered_starts(fun _ _ s0 k=>priced(set_clock k s0)).
Proof.
 refine(QC8.YaAr 2 _ _ late _).
 intros input ctxt s0 k Calm B row fin Site Run x r t j Path Mx E Nt W.
 pose proof(QC8.Ybcj _ _ _ _ Calm(Yn _ _ _ _ _ _ Site Path))as Cx.
 refine(B(QC8.raised 2 row)(QC8.raised 2 fin)
   (QC8.YWp 2 _ _ _ _ Site)(QC8.YYp 2 _ _ _ _ Run ltac:(discriminate))
   (QC8.raised 2 x)r(QC8.raised 2 t)j(QC8.YWp 2 _ _ _ _ Path)
   Mx(QC8.YYp 2 _ _ _ _ E Nt)Nt _).
 rewrite(QC8.YaYz _ 2 rest x Cx);exact W.
Qed.
End RestoreRows.

Module WarmFix.
Import Base Classical words alignment lemmas finite_map alist string mlstring.
Import asm panLang panSem panProps ffi SourceSemantics Ast HostMemory Parameters.
Import List ListNotations NArith Bool Lia.
Import QQ QJ QN QT QU Qad Qae Qdk Qay Qh4 QxZ GrowFix.
Import QaM Qaa Qab Qkg QOe Qn0 Q7G Qiu QdKr Qgl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst QaH.source_work evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation idx:=(strlit "i").
Local Abbreviation xa:=(strlit "aa").
Local Abbreviation xk:=(strlit "ak").
Local Abbreviation low:=(n2w 88:word 64).

Definition insert_cmd (x:varname)(key:exp 64):prog 64:=
 panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)].
Definition fee x key:=1+((YI(insert_cmd x key)+(Qaln.YIQ+0))+4).
Definition YdgW:N:=Eval vm_compute in fee xa address_key.
Definition key_fee:N:=Eval vm_compute in fee xk key_entry.
Lemma warm_values:YdgW=60732 /\ key_fee=60731.
Proof. split;reflexivity. Qed.
Lemma warm_ceilings:YdgW<100000000000 /\ key_fee<100000000000.
Proof. split;apply N.ltb_lt;vm_cast_no_check(eq_refl true). Qed.
Lemma fees:YdgW=fee xa address_key /\ key_fee=fee xk key_entry.
Proof. split;reflexivity. Qed.
Lemma address_body_shape:QaVJ.warm_body=Qiu.warm_body xa idx address_key.
Proof. vm_cast_no_check(eq_refl(Qiu.warm_body xa idx address_key)). Qed.
Lemma key_body_shape:QaVJ.YWU=Qiu.warm_body xk idx key_entry.
Proof. vm_cast_no_check(eq_refl(Qiu.warm_body xk idx key_entry)). Qed.
Lemma rate_ok:12<=lean_rate.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Local Opaque YdgW key_fee lean_rate.

Lemma entry_alive {F}(s:state 64 F)x key lo tab size lanes body ls rt:
 mapped s ->has_heap s ->Ya s x tab ->sourceBase<=w2n tab ->
 YkQ size ->8<=8*lanes ->YVh s lo tab size(8*lanes) ->
 QJ.entry_call s(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)]body ls rt ->
 YhV lean_rate(set_locals ls(dec_clock s))body Qaln.YIQ.
Proof.
 intros M Hp Ax Base Width Wide V(vs & Args & L & _).
 cbn[extra.OPT_MMAP eval]in Args.
 unfold Ya in Ax;rewrite Ax in Args.
 destruct(eval s key)as[v|]in Args;[injection Args as <-|discriminate Args].
 unfold lookup_code in L;rewrite(proj1 M),Qt5.YaHK in L.
 destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
 set(en:=set_locals _(dec_clock s)).
 destruct V as(hp & a & Ptr & _ & Lim & Ct & _).
 refine(Qaln.YcxU lean_rate en hp (Qar.Build_table_instance tab size lanes a)
   (panSem.Word(n2w 1))rate_ok _ Hp _).
 - split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
   refine(QXp.YGK s en hp (Qar.Build_table_instance tab size lanes a) eq_refl _).
   exact(conj Base(conj Width(conj Wide(Qe0.YJM s hp tab size(8*lanes)a Ct)))).
 - reflexivity.
Qed.

Section Price.
Context {F:Type}(s:state 64 F)(x:varname)(key:exp 64)(lo tab:word 64)(size lanes:N).
Context (M:mapped s)(Hp:has_heap s)(Ax:Ya s x tab)(Base:sourceBase<=w2n tab)
 (Width:YkQ size)(Wide:8<=8*lanes)(V:YVh s lo tab size(8*lanes)).

Lemma insert_alive:YhV lean_rate s(insert_cmd x key)(YI(insert_cmd x key)+(Qaln.YIQ+0)).
Proof.
 unfold insert_cmd;apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
 intros body ls rt;exact(entry_alive s x key lo tab size lanes body ls rt M Hp Ax Base Width Wide V).
Qed.
Lemma body_alive:YhV lean_rate s(Qiu.warm_body x idx key)(fee x key).
Proof.
 unfold Qiu.warm_body,fee,insert_cmd;apply YAA;[exact insert_alive|].
 intros u E H;pose proof(YP _ _ _ _ E M)as Mu.
 apply YW6;[reflexivity|exact Mu|exact H|].
 intros r t k R G W.
 refine(@Qb6.Ye7 F _ (@Qbvw.restore_lookup_env F)
   (Assign Local idx(QU.increment idx(n2w 1)))4 _ u r t k Mu R G W).
 vm_cast_no_check(eq_refl(Some 4)).
Qed.
End Price.

Definition table_at x size lanes(s:T):Prop:=
 exists tab,Ya s x tab /\ sourceBase<=w2n tab /\ YVh s low tab size(8*lanes).
Definition address_at:=table_at xa 20 3.
Definition slot_at:=table_at xk 52 7.
Definition tables(start:T):Prop:=
 (forall s,reached root start QaVJ.warm_body s ->address_at s) /\
 (forall s,reached root start QaVJ.YWU s ->slot_at s).
Definition evidence(start:T):Prop:=
 (forall s,reached root start QaVJ.warm_body s ->mapped s ->has_heap s ->YhV lean_rate s QaVJ.warm_body YdgW) /\
 (forall s,reached root start QaVJ.YWU s ->mapped s ->has_heap s ->YhV lean_rate s QaVJ.YWU key_fee).
Lemma tables_evidence start:tables start ->evidence start.
Proof.
 intros[A K];split;intros s R M H.
 - destruct(A s R)as(t & L & B & V);rewrite address_body_shape,(proj1 fees).
   exact(body_alive s xa address_key low t 20 3 M H L B ltac:(left;left;reflexivity)ltac:(lia)V).
 - destruct(K s R)as(t & L & B & V);rewrite key_body_shape,(proj2 fees).
   exact(body_alive s xk key_entry low t 52 7 M H L B ltac:(left;right;left;reflexivity)ltac:(lia)V).
Qed.

Definition inputs(a:T):Prop:=exists mv,
 Yo a mv /\ w2n mv<=w2n Yy /\ QQ0.warming_listed_rows a /\
 (exists p,Ya a(strlit "sender")p /\ 88<=w2n p /\ w2n p+20<=w2n mv) /\
 (exists p n,Ya a(strlit "al_keys")p /\ Ya a(strlit "nkeys")n /\
   w2n n<9223372036854775808 /\ 88<=w2n p /\ w2n p+52*w2n n<=w2n mv).
Definition messages(start:T):Prop:=forall en mid a,
 reached root start Qam.Yar en ->
 evaluate(Qc1.fresh_tx_call,en)=(None,mid) ->
 caller_path YmV Ylo a(YdF false)mid ->clock a<>0 ->inputs a.
Definition setup(start:T):Prop:=mapped start /\ base_addr start=n2w sourceBase /\
 Qb7K.Ybmu root start /\ messages start.

Lemma covered_setup:Qgi.covered_starts(fun _ _ s0 k=>setup(set_clock k s0)).
Proof.
 refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ QhM.Ydh(YaI _ _ Qa2s.Yekq QkJ.Yf7)))).
 intros input ctxt s0 k(D & Facts & Rows & Meter & _).
 unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
 set(start:=set_clock k s0)in *.
 assert(B:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
 destruct(QdC.YhG start M B(QcB.YhK _(proj1 M)Sites))as(U & P).
 split;[exact M|split;[exact B|split;[exact(Qb7K.Yf8q start M B U P)|]]].
 destruct(Qcx.YcH _ _ _ U P)as(U1 & P1).
 destruct(proj2 Meter 0 U1 P1)as(((Res & _) & _) & _).
 intros en mid a Ren Fresh Path Pos.
 destruct(Yzh _ _ _ _ _ _ _ Path(proj2 QQ0.ordinary_message_cuts))as(e & Way & Tail).
 assert(Mid:reached root start(YdF false)mid).
 { rewrite QaaC.Ya02 in Ren;eapply reached_child;[exact Ren|apply seq_right_run;exact Fresh]. }
 pose proof(cut_path_reaches _ _ _ _ _ Way)as Rme.
 pose proof(Yn _ _ _ _ _ _ Mid Rme)as Re.
 pose proof(QaN.YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
 pose proof(QaN.YaH _ _ _ _ Rme)as Tm.
 pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
 destruct(Qcze.Yg4a input ctxt s0 k 0 en D U1 P1 Res Ren ltac:(lia))
   as(b & bo & arr & pl & rows & n & bs & ws & Init & Body & Input & Mb & Seed & Low & Sp & Bs & Bo & EndK & _).
 destruct(QaQF.YcSa input ctxt s0 k b en mid e 1 bs pl rows n bo arr ws D U1 P1 Init
   (fun u v r R E L=>Body u v r R E ltac:(lia)) Input Ren Fresh Way ltac:(lia) Mb Seed Low Sp Bs Bo EndK)
   as(_ & _ & _ & _ & tx & ts & _ & Ne & _ & _ & _ & Keys & _).
 pose proof(path_mapped _ _ _ _ M Mid)as Mm.
 destruct(Q3L.YdJi start mid 0 M B U P Mid(N.le_0_l _))as(h & fp & sp & [H _] & Lo & Hi & _).
 destruct(QcG.Yo8 YmV(YdF false)mid a Ylo(w2n h)(proj1 alloc_observers)(proj1 Mm)
   (proj1 alloc_floor_checks)ltac:(exists h;exact(conj H(conj(N.le_refl _)Hi)))
   (cut_path_reaches _ _ _ _ _ Path)ltac:(rewrite msg_node_shape;reflexivity))as(mv & Ha & _ & Lim).
 assert(Arrays:forall u p,caller_path QaMX.YCy QZX.Yop u QEz.Yeo e ->Yo u p ->QaRZ.Ybbk u p).
 { intros u p W Hp;pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ W))as R.
   apply(Qa2s.YeKb 2 start u p).
   refine(Rows(QD0.YhN 2 u)p(QD0.You 2 _ _ _ _ R)_ Hp).
   change(0+1+1<=clock u+2);lia. }
 destruct(QaRZ.YiCC start e a 0 mv tx M B U P(QaR0.Yga9 input ctxt s0 k D)
   Re Tail(N.le_0_l _)Ha Lim Ne Keys Arrays)as(Listed & z & Nz & Small).
 assert(Z:w2n(n2w z:word 64)=z)by(rewrite w2n_n2w;apply N.mod_small;change(z<18446744073709551616);lia).
 exists mv;split;[exact Ha|split;[exact Lim|split;[exact Listed|]]].
 exact(Yfpu mid a h mv(n2w z)Mm H ltac:(unfold sourceBase in Lo;lia)Hi Path Ha Nz
   ltac:(rewrite Z;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Z;lia)).
Qed.

Local Abbreviation ma:=(QaVJ.entry_mark QaVJ.warm_mark).
Local Abbreviation mk:=(QaVJ.entry_mark QaVJ.Y6E).
Local Abbreviation ga:=(QaVJ.YacH QaVJ.warm_mark QaVJ.warm_loop).
Local Abbreviation gk:=(QaVJ.YacH QaVJ.Y6E QaVJ.YahQ).
Local Abbreviation bindK:=(mark_bind "ak" "htab_new").

Lemma cuts:
 first_before YmV ma(YdF false)=Some Ylo /\
 first_before YmV mk(YdF false)=Some Ylo /\
 first_before QaVa.YdfR ma Ylo=Some YtG /\
 first_before bindK mk Ylo=Some Ya1Z /\
 QSN.spine_slot mk(strlit "al_keys")Ylo=true /\
 QSN.spine_slot mk(strlit "nkeys")Ylo=true /\
 Qd8.YBT Ylo=true.
Proof. repeat apply conj;match goal with |- _ = ?v=>vm_cast_no_check(eq_refl v)end. Qed.

Lemma message_path(start x:T)m goal early anchor:
 mapped start ->messages start ->
 QaVJ.Ya9p(QaVJ.entry_mark m)goal early anchor ->
 first_before YmV(QaVJ.entry_mark m)(YdF false)=Some Ylo ->
 reached root start goal x ->
 exists a,reached root start Ylo a /\ inputs a /\ caller_path(QaVJ.entry_mark m)goal x Ylo a.
Proof.
 intros M Msg(A & B & C & D & _)First R.
 assert(Route:QaVJ.Ya9p(QaVJ.entry_mark m)goal(fun _=>true)Qam.Yar).
 { refine(conj A(conj B(conj C(conj D _))));rewrite QaaC.Ya02;reflexivity. }
 destruct(QaVJ.YcA6 start x _ _ _ _ Route M R)as(en & Ren & W).
 rewrite QaaC.Ya02 in W.
 destruct(QaaC.Y0Q _ _ _ _ _ _ W eq_refl)as(mid & E & P).
 destruct(Yzh _ _ _ _ _ _ _ P First)as(a & To & Tail).
 exists a;split.
 - rewrite QaaC.Ya02 in Ren;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ To)].
   eapply reached_child;[exact Ren|apply seq_right_run;exact E].
 - split;[apply(Msg en mid a Ren E To)|exact Tail].
   rewrite msg_node_shape in Tail.
   destruct(Q4E.YhJ8 _ _ _ _ _ _ _ _ _ Tail eq_refl)
     as(pc & ls & rt & v & u & (vs & _ & _ & Tick) & _);exact Tick.
Qed.

Lemma new_table(sn x:T)m goal name n stride half cont:
 mapped sn ->Qaw.Y7 sn ->QbI.YaSd n stride half=true ->
 caller_path(QaVJ.entry_mark m)goal x(DecCall name One(strlit "htab_new")(QbI.YGh n half)cont)sn ->
 exists s tab stop,Yo sn tab /\ sourceBase<=w2n tab /\ aligned 3 tab=true /\
 child_run(DecCall name One(strlit "htab_new")(QbI.YGh n half)cont)sn cont s /\
 Ya s name tab /\ QbI.Yyf s tab stop n stride /\ caller_path(QaVJ.entry_mark m)goal x cont s.
Proof.
 intros M(h & fp & sp & (H & _) & Base & Lim & _ & _ & _ & Al & _)Ok Path.
 destruct(Q4E.YhJ8 _ _ _ _ _ _ _ _ _ Path eq_refl)as(pc & ls & rt & v & u & Enter & Run & Sh & Tail).
 pose proof Enter as(vs & Args & L & _);cbn[QbI.YGh extra.OPT_MMAP eval]in Args;injection Args as <-.
 unfold lookup_code in L;rewrite(proj1 M),QaRr.Ydn7 in L.
 destruct(_ && _)%bool in L;[injection L as Db Dl Dr;subst pc ls rt|discriminate L].
 lazymatch type of Run with evaluate(_,?en)=_=>
 destruct(QbI.Y4k en u h n stride half v M H Base Lim Al Ok
  ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
  ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
  Run)as(-> & stop & Created)end.
 exists(set_var name(ValWord h)(set_locals(locals sn)u)),h,stop.
 split;[exact H|split;[exact Base|split;[exact Al|split]]].
 - eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity].
 - split;[apply Qbd.YaS|exact(conj Created Tail)].
Qed.

Lemma gap tab:sourceBase<=w2n(tab:word 64) ->w2n low+24<=w2n tab.
Proof. unfold sourceBase;change(w2n low)with 88;lia. Qed.
Lemma empty_table(s:T)tab stop n lanes:
 sourceBase<=w2n tab ->YkQ n ->8<=8*lanes ->QbI.Yyf s tab stop n(8*lanes) ->
 YVh s low tab n(8*lanes) /\ linked_companion s low tab n lanes.
Proof.
 intros B W L C;pose proof(created_state s low tab stop n _ C(gap tab B))as V.
 split;[exact V|apply(companion_of_empty s low tab n lanes B W L V)].
 destruct C as(_ & _ & _ & ks & ns & ord & h & _ & _ & Rt & _);exact Rt.
Qed.

Local Abbreviation reset s:=(set_var idx(ValWord(n2w 0))s).
Local Abbreviation frame tab o s:=(warm_frameL idx low tab o s).
Lemma reset_frame tab(o s:T):frame tab o s ->frame tab o(reset s).
Proof.
 intros[L R];split;[|exact R].
 intros y Ny;rewrite Qcw.YgK by(intro E;exact(Ny(eq_sym E)));exact(L y Ny).
Qed.
Definition ready x e key size lanes(s:T):Prop:=
 exists tab o pos j,
 sourceBase<=w2n tab /\ Ya o x tab /\ w2n pos<2^63 /\
 (forall u,frame tab o u ->eval u e=Some(ValWord pos)) /\
 (forall u d,frame tab o u ->Ya u idx(n2w d) ->d<w2n pos ->
    exists p,eval u key=Some(ValWord p) /\ w2n p+size<=dimword 64 /\
     forall c,QbT.Yct p size c ->Qaq.YA low(w2n tab-w2n low)c) /\
 j<=w2n pos /\ Ya s idx(n2w j) /\ frame tab o s /\
 YVh s low tab size(8*lanes) /\ linked_companion s low tab size lanes.

Lemma scan(start:T)x e key size lanes mark:
 let b:=Qiu.warm_body x idx key in let loop:=While(QvI.below idx e)b in
 mapped start ->x<>idx ->YkQ size ->8<=8*lanes ->Qdf.ordinary_with_bytes b=true ->
 QbB.Ypz mark loop ->mark b=true ->
 (forall q u s,reached root start q u ->child_run q u loop s ->q<>loop ->ready x e key size lanes s) ->
 forall s,reached root start b s ->table_at x size lanes s.
Proof.
 intros b loop M Xi W Wide Bytes Par Hit Init.
 assert(All:forall s,reached root start loop s ->ready x e key size lanes s).
 { unfold loop;apply QbsO.YeHy;[discriminate|exact Init|].
   intros s v t r R(tab & o & pos & j & B & A & Small & Len & Key & Le & I & Fm & V & L)G Nz _ E [->| ->].
   2:{ exfalso;exact(Qdf.YfQ b Bytes _ _ _ E). }
   pose proof(QvI.Ycgu s idx e j pos v I(Len s Fm)(N.le_lt_trans _ _ _ Le Small)Small G Nz)as Lt.
   assert(Ax:Ya s x tab)by(unfold Ya;rewrite(proj1 Fm x Xi);exact A).
   destruct(warm_body_stepL x idx key low tab size(8*lanes)lanes(w2n pos)o
     B W eq_refl Wide(N.le_refl 88)(gap tab B)Key(dec_clock s)t j
     (path_mapped _ _ _ _ M R)Ax Lt Fm V(companion_frame s(dec_clock s)_ _ _ _ eq_refl L)I E)
     as(It & Ft & Vt & Lt' & _).
   exists tab,o,pos,(j+1);split;[exact B|split;[exact A|split;[exact Small|split;[exact Len|split;[exact Key|]]]]].
   split;[lia|exact(conj It(conj Ft(conj Vt Lt')))]. }
 intros s R;destruct(QbB.Yks _ _ _ _ _ Par(proj1 M)R Hit)as(h & Rh & Edge).
 destruct(All h Rh)as(tab & o & pos & j & B & A & _ & _ & _ & _ & _ & Fm & V & _).
 assert(Ax:Ya h x tab)by(unfold Ya;rewrite(proj1 Fm x Xi);exact A).
 unfold loop,b,Qiu.warm_body in Edge;inversion Edge;subst.
 exists tab;exact(conj Ax(conj B V)).
Qed.

Lemma addresses(start x:T):setup start ->reached root start ga x ->
 ready xa QaVJ.YadB address_key 20 3(reset x).
Proof.
 intros(M & B & Hot & Msg)R.
 destruct cuts as(Ca & _ & First & _).
 destruct(message_path start x _ _ _ _ M Msg(proj1 QaVJ.YfhT)Ca R)
  as(a & Ra & (mv & Ha & Lim & Listed & (kv & Ks & Kl & Kh) & _) & P).
 destruct(Yzh _ _ _ _ _ _ _ P First)as(sn & Way & Path).
 pose proof(cut_path_reaches _ _ _ _ _ Way)as Q.
 pose proof(Yn _ _ _ _ _ _ Ra Q)as Rs.
 pose proof(Hot YtG sn ltac:(rewrite aa_node_shape;reflexivity) Rs)as Arena.
 rewrite aa_node_shape in Path.
 destruct(new_table sn x QaVJ.warm_mark ga xa 20 24 32 YMM(path_mapped _ _ _ _ M Rs)Arena
   ltac:(vm_cast_no_check(eq_refl true))Path)as(s & tab & stop & Hp & Base & At & Edge & Ax & C & Tail).
 rewrite <-aa_node_shape in Edge.
 pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Rs Edge))as Ms.
 destruct(QaRZ.YlJv a sn s mv tab(path_mapped _ _ _ _ M Ra)Ha Lim Q Edge Hp)as(Loc & (Span & _) & _).
 destruct(Listed sn s tab Q Edge Hp)as(nal & Ln & Nb & KA).
 destruct(QbSA.YgE5 start sn s tab M B Rs Hp(reached_child _ _ _ _ _ _(reached_root _ _)Edge))
   as(base & Pb & Bl & Bh).
 change(w2n Qan.YF)with 2701132496 in Bl.
 assert(Wlo:w2n low=88)by reflexivity.
 pose proof(w2n_lt tab)as Tt.
 assert(W:YkQ 20)by(left;left;reflexivity).
 destruct(empty_table s tab stop 20 3 Base W ltac:(lia)C)as(V & L).
 rewrite aa_cont_shape in Tail.
 destruct(path_seq _ _ _ _ _ _ Tail eq_refl)as(u0 & E0 & P0);apply skip_run in E0;subst u0.
 destruct(path_seq _ _ _ _ _ _ P0 eq_refl)as(u & E & P1).
 assert(K:eval s(Var Local(strlit "sender"))=Some(ValWord kv))
   by(cbn[eval];rewrite Loc by discriminate;exact Ks).
 pose proof(Y8E low tab kv 20 YaTc At ltac:(lia)ltac:(lia))as Cov.
 destruct(Ydcj s u xa(Var Local(strlit "sender"))low tab kv 20 24 3 Ms E Ax K Base W eq_refl
   ltac:(lia)(N.le_refl 88)(gap tab Base)ltac:(lia)Cov V)as(Vu & Keep & _ & Lu & Dom & _).
 pose proof(table_insert_linked s u xa(Var Local(strlit "sender"))low tab kv 20 24 3 Ms E Ax K Base
   ltac:(lia)(N.le_refl 88)(gap tab Base)ltac:(lia)Cov V L)as Lk.
 pose proof(Qah.Yao _ _ Qq3.protected_precompiles(Ye6d,s)(proj1 Ms)eq_refl _ _ E)as Gk.
 assert(Fu:frame tab s u)by(split;[intros;rewrite Lu;reflexivity|exact(conj Keep(conj Dom Gk))]).
 destruct(path_seq _ _ _ _ _ _ P1 eq_refl)as(u2 & E2 & P2);apply skip_run in E2;subst u2.
 destruct(path_seq _ _ _ _ _ _ P2 eq_refl)as(u3 & E3 & P3).
 destruct(QbN.YcU _ _ _ _ E3)as(v & Ev & ->);cbn[eval]in Ev;injection Ev as <-.
 destruct(path_seq _ _ _ _ _ _ P3 eq_refl)as(u4 & E4 & P4).
 destruct(Q4E.YjDb _ _ _ _ _ _ P4 eq_refl)as(_ & ->).
 rewrite warm_loop_body in E4.
 pose proof(reset_frame tab s u Fu)as F3.
 assert(A3:Ya(reset u)xa tab)by(unfold Ya;rewrite(proj1 F3)by discriminate;exact Ax).
 destruct(warm_loop_stateL xa idx QvB.Yb6K QvB.YcFf low tab 20 24 3 18 s
   ltac:(discriminate)Base W eq_refl ltac:(lia)(N.le_refl 88)(gap tab Base)
   (proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
   with(s:=reset u)(t:=u4)(j:=0)as(_ & F4 & V4 & L4 & _).
 - intros t j w _ I J G Nz;cbn[QvB.YcFf eval]in G;unfold QvB.YLQ in G;unfold Ya in I.
   rewrite I in G;cbn[asm.word_cmp ValWord]in G;rewrite YaEj in G by lia.
   destruct(N.ltb_spec j 18);[lia|injection G as <-;contradiction].
 - intros t j(_ & _ & _ & Ps)I J;exists(base+n2w(j*20))%w.
   assert(Eb:w2n(base+n2w(j*20))%w=w2n base+j*20)by(apply QZ.Yq;lia).
   split;[|split;[lia|apply Y8E;[exact YaTc|exact At|lia|lia]]].
   cbn[QvB.Yb6K eval extra.OPT_MMAP];unfold QvB.YLQ;rewrite Ps,Pb;unfold Ya in I;rewrite I.
   change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w)).
   rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
 - exact(YP _ _ _ _ E Ms).
 - exact A3.
 - lia.
 - exact F3.
 - exact Vu.
 - exact(companion_frame u(reset u)_ _ _ _ eq_refl Lk).
 - apply Qbd.YaS.
 - exact E4.
 - assert(Len:w2n(nal+n2w 1)%w=w2n nal+1)by(apply QZ.Yq;change(dimword 64)with 18446744073709551616;lia).
   exists tab,s,(nal+n2w 1)%w,0.
   split;[exact Base|split;[exact Ax|split;[rewrite Len;exact Nb|split;[|split]]]].
   + intros t F;apply(Ybc t(strlit "nal")nal(n2w 1));unfold Ya;rewrite(proj1 F)by discriminate;exact Ln.
   + intros t j(Fl & Fm & Fa & _)I J;rewrite Len in J.
     destruct(KA t j Fl Fm Fa I J)as(p & Ep & Lp & Up).
     exists p;split;[exact Ep|split;[lia|exact(Y8E low tab p 20 YaTc At Lp Up)]].
   + split;[apply N.le_0_l|split;[apply Qbd.YaS|split;[exact(reset_frame tab s u4 F4)|]]].
     exact(conj V4(companion_frame u4(reset u4)_ _ _ _ eq_refl L4)).
Qed.

Lemma slots(start x:T):setup start ->reached root start gk x ->
 ready xk QaVJ.Ya6z key_entry 52 7(reset x).
Proof.
 intros(M & _ & Hot & Msg)R.
 destruct cuts as(_ & Ck & _ & First & Sl & Sn & Floor).
 destruct(message_path start x _ _ _ _ M Msg(proj1 QaVJ.Ye83)Ck R)
   as(a & Ra & (mv & Ha & Lim & _ & _ & p & nk & K & Nk & Small & Lp & Up) & P).
 pose proof(QSN.YBr _ _ _ _ _ _ P Sl)as Lk.
 pose proof(QSN.YBr _ _ _ _ _ _ P Sn)as Ln.
 destruct(Yzh _ _ _ _ _ _ _ P First)as(sn & Way & Path).
 pose proof(cut_path_reaches _ _ _ _ _ Way)as Q.
 pose proof(Yn _ _ _ _ _ _ Ra Q)as Rs.
 assert(Hit:QcSc.hot Ya1Z=true)by(rewrite ak_node_shape;reflexivity).
 destruct(QcG.Yo8 QcSc.hot Ylo a sn Ya1Z(w2n mv)(proj2(proj2(proj2 QcSc.Yf8s)))
   (proj1(path_mapped _ _ _ _ M Ra))Floor
   ltac:(exists mv;exact(conj Ha(conj(N.le_refl _)Lim)))Q Hit)as(h & H & Lower & _).
 rewrite ak_node_shape in Path.
 destruct(new_table sn x QaVJ.Y6E gk xk 52 56 8 YcHg(path_mapped _ _ _ _ M Rs)
   (Hot _ _ Hit Rs)ltac:(vm_cast_no_check(eq_refl true))Path)
   as(s & tab & stop & Hp & Base & At & _ & Ax & C & Tail).
 unfold Yo in Hp;rewrite Hp in H;injection H as <-.
 rewrite ak_cont_shape in Tail.
 destruct(Q4E.YjDb _ _ _ _ _ _ Tail eq_refl)as(_ & Eq);subst x.
 destruct(empty_table s tab stop 52 7 Base ltac:(left;right;left;reflexivity)ltac:(lia)C)as(V & L).
 exists tab,s,nk,0.
 split;[exact Base|split;[exact Ax|split;[exact Small|split;[|split]]]].
 - intros t F;cbn[QaVJ.Ya6z eval];rewrite(proj1 F)by discriminate;rewrite Ln;exact Nk.
 - intros t j F I J;exists(p+n2w(j*52))%w.
   assert(A:FLOOKUP(locals t)(strlit "al_keys")=Some(ValWord p))
     by(rewrite(proj1 F)by discriminate;rewrite Lk;exact K).
   pose proof(w2n_lt tab)as Tt.
   assert(W:w2n(p+n2w(j*52))%w=w2n p+j*52)by(apply QZ.Yq;lia).
   split;[|split;[lia|apply Y8E;[exact YaTc|exact At|change(w2n low)with 88;lia|lia]]].
   cbn[key_entry eval extra.OPT_MMAP];rewrite A;unfold Ya in I;rewrite I.
   change(Some(ValWord(p+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(p+n2w(j*52))%w)).
   rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
 - split;[apply N.le_0_l|split;[apply Qbd.YaS|split]].
   + apply reset_frame;split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
   + exact(conj V(companion_frame s(reset s)_ _ _ _ eq_refl L)).
Qed.

Definition address_mark(p:prog 64):bool:=match p with
 | Seq(panLang.Call _ f [_;panLang.Load One(Op asm.Add[Var Local a;_]);_])(Assign Local k _)=>
   bool_decide(f=strlit "htab_set") && bool_decide(a=strlit "al_addrs") && bool_decide(k=idx)
 | _=>false end.
Definition slot_mark(p:prog 64):bool:=match p with
 | Seq(panLang.Call _ f [_;Op asm.Add[Var Local a;_];_])(Assign Local k _)=>
   bool_decide(f=strlit "htab_set") && bool_decide(a=strlit "al_keys") && bool_decide(k=idx)
 | _=>false end.
Lemma warm_parents:QbB.Ypz address_mark QaVJ.warm_loop /\ address_mark QaVJ.warm_body=true /\
 QbB.Ypz slot_mark QaVJ.YahQ /\ slot_mark QaVJ.YWU=true.
Proof.
 unfold QbB.Ypz,QcR.YAm;repeat apply conj;
 match goal with |- _ = ?v=>vm_cast_no_check(eq_refl v)end.
Qed.

Theorem covered_tables:Qgi.covered_starts(fun _ _ s0 k=>tables(set_clock k s0)).
Proof.
 refine(Yb9 _ _ _ covered_setup);intros input ctxt s0 k Env.
 set(start:=set_clock k s0)in *.
 destruct warm_parents as(Pa & Ha & Pk & Hk).
 unfold QaVJ.warm_loop in Pa;unfold QaVJ.YahQ in Pk.
 rewrite address_body_shape in Pa,Ha;rewrite key_body_shape in Pk,Hk.
 unfold tables;rewrite address_body_shape,key_body_shape.
 split.
 - refine(scan start xa QaVJ.YadB address_key 20 3 address_mark(proj1 Env)
    ltac:(discriminate)ltac:(left;left;reflexivity)ltac:(lia)(proj2 warm_bodies_bytes)Pa Ha _).
   intros q u s R E No;rewrite <-address_body_shape in E,No.
   destruct(QaVJ.warm_entry start(proj1 Env)q u s R E No)as(_ & x & Rx & ->).
   exact(addresses start x Env Rx).
 - refine(scan start xk QaVJ.Ya6z key_entry 52 7 slot_mark(proj1 Env)
    ltac:(discriminate)ltac:(left;right;left;reflexivity)ltac:(lia)key_body_bytes Pk Hk _).
   intros q u s R E No;rewrite <-key_body_shape in E,No.
   destruct(QaVJ.slots_entry start(proj1 Env)q u s R E No)as(_ & x & Rx & ->).
   exact(slots start x Env Rx).
Qed.
Theorem covered:Qgi.covered_starts(fun _ _ s0 k=>evidence(set_clock k s0)).
Proof. refine(Yb9 _ _ _ covered_tables);intros input ctxt s0 k H;exact(tables_evidence _ H). Qed.
End WarmFix.

Module WarmLoopsFix.
Import Base Classical string mlstring words lemmas asm finite_map extra.
Import panLang panSem panProps HostMemory NArith Lia.
Import QQ QJ QU Qh4 QvI QaVJ QbRh Qdg3 GrowFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate QN.Yi Ast.guestAst QaH.source_work lean_rate WarmFix.YdgW WarmFix.key_fee.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (C:WarmFix.evidence start /\ QbRh.row_counts start).
Let Counts:=proj2 C.
Theorem warm_live row:Ycj QG.entry_call start warm_body row ->
Ych lean_rate QG.entry_call start warm_loop(row+scan_cost(below(strlit "i")YadB)warm_body WarmFix.YdgW(address_limit+1)).
Proof.
intro Body;refine(YdEt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact(YcXf)|apply N.ltb_lt;vm_cast_no_check(eq_refl true)| | |exact(proj1(proj1 C))|vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
- intros st u pos r Way E Run;unfold YadB in *;cbn[eval OPT_MMAP]in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yagu(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(QbRh.warm_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(QbRh.warm_count start Counts _ Rx)as(n & H & Le).
exists(n2w(n+1));split;[unfold YadB;cbn[eval OPT_MMAP];pose proof(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit in *;lia].
Qed.
Theorem slots_live row:Ycj QG.entry_call start YWU row ->
Ych lean_rate QG.entry_call start YahQ(row+scan_cost(below(strlit "i")Ya6z)YWU WarmFix.key_fee slot_room).
Proof.
intro Body;refine(YdEt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact(YcXe)|apply N.ltb_lt;vm_cast_no_check(eq_refl true)| | |exact(proj2(proj1 C))|vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
- intros st u pos r Way E Run;exact(Yagu(strlit "nkeys")YWU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(QbRh.slots_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(QbRh.slots_count start Counts _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold slot_room in *;lia].
Qed.
End Loops.
End WarmLoopsFix.

Module TxMergeFix.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcQk Qcn5 Qbyb QbIw Qa83 QiJ QbBx QY QpJ QhO.
Import finite_map.
Import mlstring.
Import Qdd3 Qdd4 Q5k Q1c Qab.
Import words.
Import Qdd5 Qb6R Qb6X QdTu.
Definition Y8d:N:=464609124263.
Lemma YjES m d:128*m<=d ->priced_merge(union_allowance inner_limit)m<=Yakd+Y8d*d.
Proof.
intros D.
assert(Unit:merge_step+union_allowance inner_limit<=Y8d*128)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
change Yakd with(priced_merge(union_allowance inner_limit)0);unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite <-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem Yfe0:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys merge_program s ->
forall d,(forall z,reached Yar(YhN 1 sys)YbX z ->room sys<=room z+d) ->
Qdx.YbV s merge_program(Yakd+Y8d*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YlA7 Ydh Yf7)
(YqP 1 _(QdYb.transaction_delta Ydh Yf7))))).
intros input ctxt s0 k(Facts & Link & Delta)sys s Root At d Bound.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Link sys s Root At)as(bs & tx & arr & extra & H & Old & (hp & old & others & Src & bw & ow & T & Seed & _) & z & tab & Rz & Tz & Oz & Os & Same).
destruct(Delta(YhN 1 sys)z(You 1 _ _ _ _ Root)Rz)
as(tx0 & tab0 & m & G & (_ & O) & (_ & Count) & Budget).
rewrite Tz in G;injection G as <-;rewrite Oz in O;injection O as <-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as <-.
change(room z+160+128*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof((YgoQ _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(YjFs _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply YjES;lia.
Qed.
End Facts.

End TxMergeFix.
Module RateFix.
Import NArith Bool.
Open Scope N_scope.
Definition R_exec:=ScanFix.lean_builder_rate.
(* These constraints cover the two full miss charges, the live copy
   and its continuation, and the two retained 10T pointwise proofs. *)
Definition covers (r:N):Prop:=10000000000000<=r /\ ReadFix.insert_raw<=ShortWalk.fast_add_fee+8*r /\
 ReadFix.copy_fee+ReadFix.tail_fee+301<=56*r /\ ScanFix.index_raw<=Qbs2.Ya46+32*r.
Lemma covers_exec:covers R_exec.
Proof. unfold covers;repeat apply conj;apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma least_exec r:covers r ->R_exec<=r.
Proof.
assert(B:R_exec=0 \/ R_exec<=10000000000000 \/
 ShortWalk.fast_add_fee+8*(R_exec-1)<ReadFix.insert_raw \/ 56*(R_exec-1)<ReadFix.copy_fee+ReadFix.tail_fee+301 \/
 Qbs2.Ya46+32*(R_exec-1)<ScanFix.index_raw).
{ assert(Test:((R_exec=?0)||(R_exec<=?10000000000000)||
 (ShortWalk.fast_add_fee+8*(R_exec-1)<?ReadFix.insert_raw)||(56*(R_exec-1)<?ReadFix.copy_fee+ReadFix.tail_fee+301)||
 (Qbs2.Ya46+32*(R_exec-1)<?ScanFix.index_raw))%bool=true)by(vm_cast_no_check(eq_refl true)).
 repeat rewrite Bool.orb_true_iff in Test.
 rewrite N.eqb_eq,N.leb_le,!N.ltb_lt in Test;tauto. }
unfold covers;intros(A & I & C & J);lia.
Qed.
Definition both_bytes:=Eval vm_compute in BuilderFix.billed_bytes+TxMergeFix.Y8d.
Definition C_new:=Eval vm_compute in R_exec+both_bytes.
Definition index_parts:=Eval vm_compute in
 (ScanFix.index_raw-ReadFix.pre_fee-ScanFix.flat(Qvd.Yhh true),ReadFix.pre_fee,
  ScanFix.flat(Qvd.Yhh true),ReadFix.insert_raw=?RateScan.add_raw).
Definition thresholds:=Eval vm_compute in
 (10000000000000,(ReadFix.insert_raw-ShortWalk.fast_add_fee+7)/8,
 (ReadFix.copy_fee+ReadFix.tail_fee+356)/56,(ScanFix.index_raw-Qbs2.Ya46+31)/32).
Definition audit:=Eval vm_compute in
 (thresholds,ReadFix.root_fee,ReadFix.copy_fee,ReadFix.tail_fee,ReadFix.read_fee,ReadFix.pre_fee,
  ScanFix.index_raw,ScanFix.add_raw,ScanFix.index_fee,ScanFix.insert_fee,
  ScanFix.lean_price,AccountFix.scan_fee,OuterFix.low_scan_byte,BuilderFix.low_both,
  (ScanFix.lean_price<=?380000000),BuilderFix.fits,(R_exec<=?16000000000000),(R_exec<=?21000000000000),R_exec,both_bytes,C_new,BuilderFix.billed_flat,SystemBuilderFix.low_system_literal).
End RateFix.
