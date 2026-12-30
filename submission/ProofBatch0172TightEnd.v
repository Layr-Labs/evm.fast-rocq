From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0094 ProofBatch0102 ProofBatch0103 ProofBatch0127 ProofBatch0130 ProofBatch0145 ProofBatch0171.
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
From Candidate Require Import ProofBatch0172Heap.
From Candidate Require Import ProofBatch0172EndRate ProofBatch0172Rate10.
Module EncodingSite.
Import Base Classical string finite_map words alignment lemmas extra mlstring asm panLang panSem panProps Ast SourceSemantics QN QT QU QaC Qat QQ QaP.
Import QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds QY Qd0 QaI QgP Qea Qud Qbs QbI.
Import QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv.
Import Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY.
Import QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QvI Qa0K Qae QeS.
Definition observe (p:prog 64):bool:=match p with
| DecCall _ _ _ _ (DecCall _ _ g _ _) => bool_decide(g=strlit "encode_account")
| _=>false end.
Definition safe {F} root(start:state 64 F):=forall p s,
 reached root start p s ->observe p=true ->Y7 s.
Theorem at_entry {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->safe QG.entry_call start.
Proof.
intros M B U P p s Site Mark.
refine(YkX observe start s p 0 _ _ eq_refl eq_refl _ _ _ M B U P Mark Site(N.le_0_l _)).
- vm_cast_no_check(eq_refl true).
- vm_cast_no_check(eq_refl true).
- vm_cast_no_check(eq_refl true).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End EncodingSite.

Module EncodingCredit.
Import Base Classical words lemmas finite_map string mlstring panLang panSem asm Ast panProps Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt.
Import Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra SourceSemantics QVB QSI QS9 QGy QVA Qsx Qfi Qrp QhZ QTR QfX QpK Qp0 QTQ list.

Import QeI QtV Qfb QhZ QJ Qu1 QHX Qml QDs Qut QqF QbP QqE QUn QBx Qpc QXV Qkz QxP QkE QLl QZH.
Import QzL QzC Qd3 QY QpJ QFk QwN Qq4 QqN Qqt Qq6 QM9 Qdx.
Local Opaque root_lookup.

Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL.
Import QG3 Qae Qat Qio QzC QFk.
Local Opaque root_lookup.
Import Qa0K.
(* The generic potential adds 100 for a malformed pointer. Here the
   observed entry supplies a genuine pointer, so no truncation is needed. *)
Lemma alloc_exact {F}(s:state 64 F)n:mapped s ->Y7 s ->
 takes s(strlit "alloc")[panLang.Const n](w2n n).
Proof.
intros M(h&fp&sp&(Ph&_)&Low&High&_)pc ls rt v t(vs&Args&L&_)E.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite Yet in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(YdK _ _ n v)in E;[|exact(proj1 M)|reflexivity].
destruct E as(p&Old&Room&Cap&_&_&Writes).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Old.
change(w2n h<=w2n Yy)in High.
rewrite Ph in Old;injection Old as <-;specialize(Room High).
unfold room,lift,YwO;rewrite Writes,FLOOKUP_UPDATE,Ph.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence].
cbn[ValWord];rewrite(proj2(N.leb_le _ _)High),(proj2(N.leb_le _ _)Cap).
repeat match goal with |- context[if ?a <? ?b then _ else _]=>destruct(N.ltb_spec a b)end;lia.
Qed.
Definition others:=List.map strlit["htab_get";"ws_get_account_optional";"encode_account";"cache_get_root"].
Definition allowed f:=orb(grows f)(existsb(fun g=>bool_decide(f=g))others).
Lemma checked:List.forallb heap_checked others=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem allow_env {F} n:@YtB(fits n)F allowed.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold allowed in Ok;apply orb_true_iff in Ok as[G|Ok].
{ exact(growing_env n f G vs p ls sh L s t v M Fit E). }
apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(w&->&_).
exact(N.le_trans _ _ _(proj1(Yex2 _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
 
Section Rows.
Context {F:Type}(C:N)(root:prog 64)(start:state 64 F)(callee:mlstring->option N).
Hypothesis Env:Ykr root start callee.
Hypothesis Safe:EncodingSite.safe root start.
Definition rebate (site:prog 64) f (args:list(exp 64)) :=
 if EncodingSite.observe site && bool_decide(f=strlit "alloc") then
 match args with [panLang.Const w]=>w2n w | _=>0 end else 0.
Lemma debit p s f args:reached root start p s ->mapped s ->allowed f=true ->
 takes s f args(rebate p f args).
Proof.
intros R M G.
assert(Z:takes s f args 0).
{ intros body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(allow_env(YwO(globals s))f G vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le.
unfold fits in Le;apply YbJi in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
unfold rebate;destruct(_ && _)%bool eqn:E;[|exact Z].
apply andb_true_iff in E as[At D];apply bool_decide_spec in D;subst f.
destruct args as[|a[|? ?]];try exact Z;destruct a;try exact Z.
apply alloc_exact;[exact M|exact(Safe p s R At)].
Qed.
Fixpoint has_encoding(p:prog 64):bool:=match p with
| Dec _ _ _ b=>has_encoding b
| DecCall _ _ _ _ b=>orb(EncodingSite.observe p)(has_encoding b)
| Seq a b|If _ a b=>orb(has_encoding a)(has_encoding b)
| _=>false end.
Definition plain p:=if has_encoding p then None else if arena_check allowed p
 then region_quote no_marks no_loops callee p else None.
Fixpoint quote p:option N:=match plain p with Some n=>Some n|None=>match p with
| Dec _ _ _ b=>Ylp(YI p)(quote b)
| DecCall _ _ f args b=>if allowed f then
  Ylp(YI p)(Yto(callee f)(option_map(fun k=>k-C*rebate p f args)(quote b)))else None
| Seq a b=>Ylp 1(Yto(quote a)(quote b))
| If _ a b=>Ylp(YI p)(YCC N.max(quote a)(quote b))
| _=>None end end.
Lemma sound p n:quote p=Some n ->paid C root start p n.
Proof.
revert p n;fix rec 1;intros p n Q s R M.
destruct p;cbn[quote]in Q.
all:destruct(plain _)as[k|]eqn:Fl;try(injection Q as <-;unfold plain in Fl;destruct(has_encoding _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];
refine(pays_flat C allowed s _ k(fun j=>allow_env j)Chk M _);intros r t j;exact(Y4f root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl.
- destruct(quote p)as[k|]eqn:B;[|discriminate Q];injection Q as <-.
apply pays_dec;intros v V Sh;refine(rec p k B _ _ _).
+ exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+ exact M.
- destruct(quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as <-.
apply pays_seq.
+ exact(rec p1 k1 B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+ intros u Run;exact(rec p2 k2 B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YP _ _ _ _ Run M)).
- destruct(quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as <-.
apply pays_if.
+ intros w W Nz;refine(rec p1 k1 B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+ intros W;refine(rec p2 k2 B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct(allowed _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(quote p)as[k|]eqn:B;[|discriminate Q];injection Q as <-.
refine(pays_bind C _ _ _ _ p s u k _ _(debit _ _ _ _ R M Gr)_ M).
+ intros body ls rt Enter;exact(call_cost root start callee Env _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
+ intros u' z v Eq Step Mz;refine(rec p k B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Rows.
End EncodingCredit.
Module CreditCap.
Import Base Classical words lemmas finite_map string mlstring panLang panSem asm Ast panProps Qa0 QU QT Qb6 Qu6 QQ QN Qdt Qdn QmE.
Import QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH extra SourceSemantics QVB QSI QS9 QGy QVA Qsx Qfi Qrp QTR QfX.
Import QpK Qp0 QTQ list QeI QtV Qfb QhZ Qu1 QHX Qml QDs Qut QqF QqE QUn QBx Qpc QXV Qkz QxP QkE.
Import QLl QZH Qd3 QY QpJ QwN Qq4 QqN Qqt Qq6 QM9 Qdx QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1.
Import QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk Qa0K QdXg QaEq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbVK.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=YaqL(count_word "sw") (YaqL zero
(1+((scan_cost(below(strlit "i") (var "cap"))YEj r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}(root:prog 64)(start:state 64 F)(L C w available:N).
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Space:forall s,reached root start YXb s ->room s<=available.
Lemma reset (s:state 64 F) q b:mapped s ->
 (forall u,evaluate(Assign Local(strlit "i")zero,s)=(None,u) ->
 u=set_var(strlit "i")(ValWord(n2w 0))s ->pays C u q b) ->
 pays C s(Seq(Assign Local(strlit "i")zero)q)(1+(YI(Assign Local(strlit "i")zero)+b)).
Proof.
intros M K;apply pays_seq.
- refine(pays_flat C grows s _ _(fun j=>growing_env j)_ M(Ylk3 s(strlit "i")zero));reflexivity.
- intros u Run;apply K;[exact Run|].
  destruct(QbN.YcU _ _ _ _ Run)as(v&V&->);cbn[zero eval]in V;injection V as <-;reflexivity.
Qed.
Lemma counted s e b q pos row tail:
 framed_stride(strlit "i")b=Some 1 ->
 (forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
 (forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
 paid C root start b row ->
 reached root start(Seq(While(below(strlit "i")e)b)q)s ->mapped s ->
 Ya s(strlit "i")(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
 (forall u,reached root start q u ->mapped u ->pays C u q tail) ->
 pays C s(Seq(While(below(strlit "i")e)b)q)(1+(scan_cost(below(strlit "i")e)b row L+tail)).
Proof.
intros A K T P R M Z V B H;apply pays_seq.
- exact(counted_pays C root start s _ e b pos row L A small K T A P
   (reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Z V B).
- intros u E;exact(H u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YP _ _ _ _ E M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YEj r1 ->paid C root start YWX r3 ->
paid C root start account_row r4 ->paid C root start YacB e ->
Ycj root start YXb(heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbV s YXb(heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(Yacy root start);[exact R|];intros v V R1.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
apply(Yacy root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as <-.
set(s2:=set_var(strlit "i")_ _)in *.
assert(Cap:Ya s2(strlit "cap")pos)by(apply Y7k;[discriminate|apply YNM]).
rewrite E2 in R2|-*.
apply(Yk7Z C available);[exact Initial| |].
{ refine(counted_pays C root start s2(strlit "i")(var "cap")YEj pos r1 L _ small _ _ _ Row1 _ M(YNM _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YapH "cap" YEj pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YP _ _ _ _ Run M)as M3.
pose proof(YcrC(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply(pays_work C);apply YeRk;[| |exact M3].
{ intros body ls rt Enter.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by
(vm_cast_no_check(eq_refl(Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One))))).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply Y7k;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply reset;[exact M4|];intros u Run4 ->.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted _ (var "cap")YWX YbaY pos r3).
- exact(f_equal(fun x=>snd(fst(fst(fst x))))St).
- intros st y;exact(YapH "cap" YWX pos st y(f_equal(fun x=>snd(fst(fst x)))St)).
- intros st H;exact H.
- exact Row3.
- exact R5.
- exact M4.
- apply YNM.
- apply Y7k;[discriminate|exact Cap4].
- exact Fit.
- intros s6 R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply pays_dec;intros av AV Sh.
pose proof(reached_child _ _ _ _ _ _ R6(dec_run _ _ _ _ _ _ AV Sh))as R7.
pose proof(YYq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply reset;[exact M6|];intros u Run7 ->.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted _ (var "acap")account_row YacB apos r4).
+ exact(f_equal(fun x=>snd(fst x))St).
+ intros st y;exact(YapH "acap" account_row apos st y(f_equal snd St)).
+ intros st H;exact H.
+ exact Row4.
+ exact R8.
+ exact M6.
+ apply YNM.
+ apply Y7k;[discriminate|apply YNM].
+ exact Afit.
+ exact End.
Qed.
End Composition.
End CreditCap.
Module CreditRoot.
Import Base Classical words lemmas finite_map string mlstring panLang panSem asm Ast panProps Qa0 QU QT Qb6 Qu6 QQ QN Qdt Qdn QmE.
Import QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH extra SourceSemantics QVB QSI QS9 QGy QVA Qsx Qfi Qrp QTR QfX.
Import QpK Qp0 QTQ list QeI QtV Qfb QhZ Qu1 QHX Qml QDs Qut QqF QqE QUn QBx Qpc QXV Qkz QxP QkE.
Import QLl QZH Qd3 QY QpJ QwN Qq4 QqN Qqt Qq6 QM9 Qdx QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1.
Import QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk Qa0K QbVK Qh4 QcR0.
Import QcRZ QQI Q6l QcRt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcoM QdXh QdgS CreditCap.
Definition low_root_calc available L c za callee w:=
bind(heap_quote c callee no_marks(paying za)Ybc4) (fun d=>bind(heap_quote c callee(mslot(Yc9Z c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YaCV) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YEj) (fun r1=>
bind(EncodingCredit.quote c callee YWX) (fun r3=>bind(EncodingCredit.quote c callee account_row) (fun r4=>bind(heap_quote c callee no_marks(paying za)YacB) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=YdTv root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Hypothesis Safe:EncodingSite.safe root start.
Hypothesis Space:forall s,reached root start YXb s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee from_base=Some n ->Ycj root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>Y4f root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start Ybc4 d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite Ye8V in In;destruct In as[[= <- <-]|[]];exact(Ye8W root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YadL(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YEj r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(EncodingCredit.sound C root start callee Env Safe)as Price.
assert(Last:paid C root start YacB e)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qe).
pose proof(CreditCap.heap_cap_paid root start L C from_base available small Counts Fund Space r1 r3 r4 e Row1(Price _ _ Q3)(Price _ _ Q4)Last)as Cap.
refine(Y4f root start _ _ replay n Env _ Q);apply Y3M;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End CreditRoot.
Module TightStateRoot.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations Ast GasLimit HostMemory Submission QG QMT QaH Qay.
Import QN QT QQ Qaj QBz QMd Qb0 Qjw Qbj QhZ Qdn QEW Qam Qaw Qgi Qgl Qqf QvI QQe Qa5 Qdx QdG.
Import QQj QJ Qaa QQI QcR0 Qco2 QRR QhM Qml QLz QRX QczG Qh4 Q8C QcR2 QdgR Qa0K QbVK QcoM QcRu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qau QdC QcB QhM QcAG QdgS QdXj QbVO QiJ AlignedWalk AlignedRoot CreditRoot.
Definition state_at n:=low_root_calc n QcAZ.YbI0 rate root_paid(over sharper)Yf13.
Definition Ybzx:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Definition Ye8v n:bool:=match state_at n with Some k=>k=?Ybzx+rate*n|None=>false end.
Lemma YhGX:dead_cost replay<=Ybzx.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Example sizes:List.forallb(fun i=>Ye8v(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition bucket x:=(N.min(x+depth+100) (251658241+depth))/1048576+1.
Definition space x:=bucket x*1048576.
Lemma YkBn n:Ye8v n=true ->state_at n=Some(Ybzx+rate*n).
Proof. unfold Ye8v;generalize(state_at n) (Ybzx+rate*n);intros[k|]v H;[apply N.eqb_eq in H;now subst|discriminate]. Qed.
Lemma Ylke x:state_at(space x)=Some(Ybzx+rate*space x).
Proof.
assert(L:bucket x<=256).
{ unfold bucket;pose proof(N.Div0.div_le_mono _ _ 1048576(N.le_min_r(x+depth+100)(251658241+depth)))as A.
change((251658241+depth)/1048576)with 241 in A;lia. }
pose proof sizes as S;rewrite List.forallb_forall in S.
specialize(S(N.to_nat(bucket x))ltac:(apply List.in_seq;lia));rewrite N2Nat.id in S.
exact(YkBn _ S).
Qed.
Definition Yc67:N:=9500000000000.
Definition root_base:=Ybzx+Yc67*(depth+100+1048576).
Definition Yb9J s:=root_base+Yc67*(QiJ.room(s:state 64 HostMemory.HostMemory)).
Lemma YhPA x:N.min(x+depth+100) (251658241+depth)<=space x<=x+depth+100+1048576.
Proof.
unfold space,bucket;pose proof(N.div_mod(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate)).
pose proof(N.mod_lt(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate));lia.
Qed.
Lemma rate_covers:witness_rate<=rate.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Local Opaque low_root_calc rate root_paid over Yf13 Ybzx sharper.
Theorem state_root_low:covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YO8 s -> mapped s ->has_heap s -> Ycj YO8 s replay(Yb9J s)).
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh) (YaI _ _ YicK(YaI _ _ Ylbf(YaI _ _(funded_mpt _ rate_covers)root_heap_paid))))).
intros input ctxt s0 k((D&Facts)&Counts&Env&Fund&Rootp)s Site Ms H en r t j At0 M E Good Work.
pose proof(Yn _ _ _ _ _ _ Site At0)as At.
set(x:=QiJ.room s);destruct(YhPA x)as[Lo Hi].
assert(Price:Ybzx+rate*space x<=Yb9J s)by(unfold Yb9J,root_base;change rate with Yc67;unfold Yc67,x in *;lia).
refine(N.le_trans _ _ _ _ Price).
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)(N.le_trans _ _ _ YhGX(N.le_add_r _ _))).
- refine(funded_root_paid replay en QcAZ.YbI0 rate root_paid(space x) (over sharper)_(Counts en At _)_ _ _ _ _ _ _ _(Ylke x)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ vm_cast_no_check(eq_refl(Some 84)).
+ vm_cast_no_check(eq_refl(Some 10000)).
+ intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+ intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+ unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites))as(Un&P).
intros p t0 Rt O;exact(EncodingSite.at_entry _ M0 B Un P p t0(Yn _ _ _ _ _ _ At Rt)O).
+ intros s1 As;refine(N.le_trans _ _ _ _ Lo);apply N.min_glb.
{ pose proof(QdXl.tail_blocks s s1 Ms H(Yn _ _ _ _ _ _ At0 As))as Bound.
unfold Qa0K.room,lift,x,QiJ.room in *;destruct(N.ltb _ _);lia. }
apply YfzU.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites))as(Un&P).
exact(YfzP _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
Qed.
End TightStateRoot.
Module ReceiptSpace.
Import QaO3 alist Base Classical words lemmas string finite_map extra option mlstring panLang panSem panProps Ast Qak Qaa QN QT QU QaB QQ.
Import Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk Parameters Qagp QaKx Qaeb QaY QMr Q2I QaKa QaLF Qex QaC QaD4 QaLG.
Import QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak ast Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi QaYE QlM.
Import Qah Qjr QaZP Qne Qavt QaU9 QaWF QaD4 Qbq0 QbCA Qbe QqR QRH QbLl QazQ QaEN Qaww QaKp Qcm QasQ.
Lemma base_cost {F}(s:state 64 F)data n:64*n<=YNa s data n.
Proof.
induction n as[|i IH]using N.peano_ind;[lia|].
rewrite <-N.add_1_r,YbbV;unfold Yayc;lia.
Qed.
Theorem reserve {F}(s t:state 64 F)hp st pad front ret logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "logs")logs ->YCP s logs(YrF front hp) ->
evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top /\ w2n hp+64*YmO s logs<=w2n top.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Bound&Alloc&->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "logs_encoded_bound")ltac:(vm_cast_no_check(eq_refl true))vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(YP _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_cast_no_check(eq_refl(Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One))))).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YZM s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YcrN entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YasU=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YasU;cbn[eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(Yber b last(strlit "buf")YasU _(receipt_budget s logs+400)hp ret Mb Hb Fit Small Sz Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&Final&Gc).
match type of Body with evaluate(?q,c)=_ =>
destruct(Yhk q c fin (w2n hp+(receipt_budget s logs+400)) ret(proj1 Mc)
 ltac:(vm_cast_no_check(eq_refl true)) ltac:(vm_cast_no_check(eq_refl true))
 ltac:(vm_cast_no_check(eq_refl true)) (ex_intro _ _ (conj Hc(conj Room Top)))Body)
 as(lastptr&Ptr&Low&_)end.
exists lastptr;split.
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord lastptr));rewrite Final;exact Ptr.
- unfold receipt_budget in Low;pose proof(base_cost s(Yn6 s logs)(YmO s logs));lia.
Qed.
End ReceiptSpace.
Module ReceiptEntry.
Import alist Base Classical words lemmas finite_map extra string mlstring asm panLang panSem panProps Ast QN QT QU QaC Qat QQ Qag Qcv.
Import QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qbl QkH QbJ Qg0 Qai QbG QG Q4I Qg7 QfO Qcg QeZ QY QMl QdC Qana QaP QlA QjZ Qjm alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU QjH Qbt Qam QeM QiH QxU Qde.
Import Qdv Qab QJa QrA QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI.
Import ProtectedGlobal QaN Qdg Qlb QfC QarF QCv QRH QMN Qjr Qah QbY Qan Qiw QaL Qzn QaCf Qbkh Qaww QazQ QTt Qbz.
Import Qbi Qax Qbki Qkg QbN QbEe Qarq Qay3 Qjl QbAQ QAG QOq QWU QLK QU7 QNt QPQ Qb5D QaEN QbA Qro Qcdd.
Import QbP7 QaZf QasQ Qaa Qc8V Qc8U QbiJ QaG4.
Lemma after_stores {F}(s z:state 64 F)logs:Ya s(strlit "logs")logs ->caller_path Ysc Ya8Y z YbgQ s ->
Ya z(strlit "nl")(theWord(memory s(logs+n2w 8)%w)) /\Ya z(strlit "lp")(theWord(memory s(logs+n2w 0)%w)) /\
Ya z(strlit "i")(n2w 0) /\memory z=memory s /\ globals z=globals s.
Proof.
intros L Path;unfold YbgQ in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(n&Read&R).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc s _ _(n2w 8)L)(QbA.loaded_word _ _)Read)as ->.
set(s1:=set_var(strlit "nl")(ValWord(theWord(memory s(logs+n2w 8)%w)))s)in *.
assert(L1:Ya s1(strlit "logs")logs)by(unfold s1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(lp&ReadP&Q).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc s1 _ _(n2w 0)L1)(QbA.loaded_word _ _)ReadP)as ->.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(b&Zero&Last).
pose proof(YTA _ _ _ _ Last eq_refl)as ->.
destruct(YcU _ _ _ _ Zero)as(w&Ew&->).
cbn in Ew;injection Ew as <-.
unfold s1,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
Import QdRZ.
Theorem receipt_entry {F}(s z:state 64 F)out Kp:
mapped s ->YjF(Ykk(w2n out+96))s ->YaxP s out ->w2n YF<=w2n Yy ->
(forall en,reached YbZ s(Yh guestFn_encode_receipt)en ->Ybjp en) ->
Ye85 s Kp ->reached YbZ s Ya8Y z ->
exists u v hp,caller_path Yaka Y5X u YbZ s /\caller_path YbM4 YaDm v Y5X u /\
Yo v hp /\w2n out+96<=w2n hp /\w2n hp<=w2n Yy /\
forall logs,Ya v(strlit "logs")logs ->YCP v logs(YrF YF hp) /\
(forall a,YrF YF hp a ->Kp a ->memory z a=memory v a) /\
(forall hz,Yo z hz -> w2n out+64*YmO v logs<=w2n hz) /\
(Kp(logs+n2w 0)%w ->Kp(logs+n2w 8)%w ->
Ya z(strlit "lp")(Yn6 v logs) /\Ya z(strlit "nl")(n2w(YmO v logs)) /\Ya z(strlit "i")(n2w 0)).
Proof.
intros M Floor Sponge FrontCap Inputs Slots At.
destruct(YgZB s z M At)as(u&v&U&V&Path).
pose proof(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ U)(cut_path_reaches _ _ _ _ _ V))as Rc.
pose proof(path_mapped _ _ _ _ M Rc)as Mv;pose proof(proj1 Mv)as Cv.
destruct(YfTN v z Cv Path)as(ls&rt&rv&t&Enter&Run&Shape&Result&Post).
rewrite YdOT,YeVI in Rc.
set(en:=set_locals ls(dec_clock v))in *.
assert(Re:reached YbZ s(Yh guestFn_encode_receipt)en).
{ eapply reached_child;[exact Rc|eapply bound_run;exact Enter]. }
set(x:=set_var(strlit "rc")rv(set_locals(locals v)t))in *.
assert(Rx:reached YbZ s(YbNu YbgQ)x).
{ eapply reached_child;[exact Rc|eapply continuation_run;[exact Enter|exact Run|exact Shape|exact Result]]. }
destruct(YbGa s out M Floor en Re)as(hp&H&Low&Hi).
pose proof(YaNG s M en Re(proj2 Sponge))as Actual.
exists u,v,hp;split;[exact U|split;[exact V|split;[exact H|split;[exact Low|split;[exact Hi|]]]]].
intros logs L.
pose proof(YdQb v logs ls rt Cv L Enter)as Le.
destruct(Inputs en Re hp H Hi)as(logs1&L1&Lay).
assert(logs1=logs)by(unfold Ya in Le,L1;fold en in Le;rewrite Le in L1;now injection L1);subst logs1.
split;[exact Lay|].
pose proof(Yfxv en t hp _ _ _ rv logs(path_mapped _ _ _ _ M Re)H Hi Actual Le Lay Run)as Keep.
assert(Lx:Ya x(strlit "logs")logs)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
unfold YbNu in Post,Rx.
destruct(path_seq _ _ _ _ _ _ Post eq_refl)as(a&A&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&B&Rest).
destruct(Yg8n s x a false Kp(proj1 M)Slots(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))A)as(La&Ka).
pose proof(reached_child _ _ _ _ _ _ Rx(seq_right_run _ _ _ _ A))as Next.
destruct(Yg8n s a b true Kp(proj1 M)Slots(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))B)as(Lb&Kb).
assert(Lob:Ya b(strlit "logs")logs)by(unfold Ya;rewrite Lb,La;exact Lx).
destruct(after_stores b z logs Lob Rest)as(Nl&Lp&Iz&Mz&Gz).
assert(All:forall c,YrF YF hp c ->Kp c ->memory b c=memory v c).
{ intros c Sc Kc;rewrite(Kb c Kc),(Ka c Kc);exact(Keep c Sc). }
split;[intros c Sc Kc;rewrite Mz;exact(All c Sc Kc)|].
split.
{ intros hz Hz.
destruct(ReceiptSpace.reserve en t hp _ _ _ rv logs(path_mapped _ _ _ _ M Re)H Hi Actual Le Lay Run)
 as(endp&Hp&Sp).
assert(Ge:globals z=globals t).
{ rewrite Gz,(proj2(Ybi _ _ _ _ B)),(proj2(Ybi _ _ _ _ A));reflexivity. }
unfold Yo in Hz,Hp;rewrite Ge,Hp in Hz;injection Hz as <-.
change(w2n hp+64*YmO v logs<=w2n endp)in Sp;lia. }
intros K0 K8;destruct Lay as(S0&S8&_).
rewrite(All _ S0 K0)in Lp;rewrite(All _ S8 K8)in Nl.
split;[exact Lp|split;[|exact Iz]].
unfold YmO,Y8;rewrite n2w_w2n;exact Nl.
Qed.
End ReceiptEntry.
Module ReceiptSource.
Import QmF QAc QbW Qar Qcb QdL Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang alignment SourceSemantics HostMemory asm extra.
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5.
Import QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM Qabu Qabl QcX.
Import Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5.
Import Q9H Qag Qig QDP Qac QYI Qbx Qam Qbw Qao QPQ QfC Qf1 Qcu QbO QgF Qbz Qbi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90.
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN Qdg QaF Qac.
Import QaJ Qax Qzn QU7 QLK QOq QJa QaG4 QVw QTt QU6 Qd9 QbY Qak QXf QAG QXY QRH Qti QaM Qkg QcI.
Import QadJ Qatg Qbmf QCv Qaww QazQ QaV QMN Qabg QbxK QbUy QbZR Qbv Qao Qauw QbAQ Qdf QaZM Qd1 Qbg Qaq6 QbP7.
Import QbEe QaZf QbiJ Qbki QaY QNt QaW Qapw Qai5 Qcde QaYd QmF QAc QbW Qar Qcb QdL Base Classical words finite_map string.
Import mlstring panSem panProps Ast lemmas panLang alignment SourceSemantics HostMemory asm extra Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY.
Import QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG.
Import QaR QKO QN Qaq QG Qad Qvr Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos.
Import QeR QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM QaA QaT Qng Qgr Qae Q9H Qag QDP Qac QYI Qbx Qax.
Import Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm.
Import QaS Qacx Q90 Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN.
Import QadJ QaaG Q6S QbY QaW Qapw QaM Qkg Qai5 QfR Qh5 Q0h Qi4 QrX QtB Qf3 Qk2 QauJ QavD QgK QdY Qeu.
Import QmF QAc QbW Qar Qcb QdL Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang alignment SourceSemantics HostMemory asm extra.
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5.
Import QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos.
Import QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qnu Q9H Qig QDP QYI.
Import Qbx Qax Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ.
Import Qcm QaS Qacx Q90 Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV.
Import QajN QadJ QaaG QbY QaW Qapw QaM Qkg Q6S Qai5 QfR Qh5 Q0h QaR Qi4 QrX QtB Qf3 Qk2 QauJ QNj Qac.
Import QlV alist Base Classical words lemmas finite_map extra string mlstring asm panLang panSem panProps Ast QN QT QU QaC Qat QQ Qag.
Import Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qbl QkH QbJ Qg0 Qai QbG QG Q4I Qg7 QfO Qcg QeZ QY QMl QdC Qana QaP QlA QjZ Qjm alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU QjH Qbt Qam QeM QiH QxU Qde.
Import Qdv Qab QJa QrA QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI.
Import ProtectedGlobal QaN Qdg Qlb QfC QarF QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL Qzn QaCf Qbkh QTt QOq Qbz.
Import Qbi Qax Qbki Qkg QbEe Qarq Qay3 QaEN QasQ QaKp Qaww QazQ Qfe QbN Qjl Qbhc Q7y QavD QwR QbAQ QbZR QbUy.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guestAst Yi.
Import Qb5D QNt Qa4B Qc8X QbP7 QbxK QaZf QdcF QdRZ Qcd9.
Local Opaque evaluate guestAst Yi.
Section Source.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname * struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yex caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Hypothesis Writes:forall b len,YiZ bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Hypothesis After:w2n tx<=w2n out.
Hypothesis Own:YZ caller bs tx msg fence first(fun p l=>p=out /\l=96).
Hypothesis Sponge:YaxP caller out.
Hypothesis Front:w2n YF<=w2n bo.
Hypothesis BoRcs:w2n bo+88<=w2n rcs.
Hypothesis RowEnd:w2n rcs+16*(j+1)+16<=w2n out.
Hypothesis Inputs:forall en,reached YbZ caller(Yh guestFn_encode_receipt)en ->Ybjp en.
Hypothesis NoTable:del=n2w 0 ->Yj caller out 16=panSem.Word(n2w 0).
Hypothesis Table:del<>n2w 0 ->Yb9k caller out.
Local Abbreviation Steady0:=(steady O bs log(YAD bo rcs j)).
Local Abbreviation Before:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Let Dst:=fun h:bool=>(rcs+n2w(16*j+(if h then 8 else 0)))%w.
Let Kp:=fun a:word 64=>forall h,a<>Dst h.
Lemma YdYj:YjF(Ykk(w2n out+96))caller /\w2n out+96<=w2n Yy.
Proof.
pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(proj2(proj2(Fit out 96(conj eq_refl eq_refl)))).
split;[exists h;split;[exact Hh|split;[assumption|exact Lh]]|lia].
Qed.
Lemma YfSd h:w2n(Dst h)=w2n rcs+16*j+(if h then 8 else 0).
Proof. pose proof(proj2 YdYj);pose proof(w2n_lt Yy);unfold Dst;rewrite Yq;destruct h;lia. Qed.
Lemma Ylf5:Ye85 caller Kp.
Proof.
intros high u dst At Ad a A.
pose proof(path_mapped _ _ _ _ M0 Root)as M;pose proof(proj1 M)as C.
pose proof Storage as(_&_&(Bo&_&_&Id&(Init&St32)&_)&_).
destruct YdYj as(Floor&Fit).
pose proof(w2n_lt Yy)as Top.
assert(Create:forall p args,YJ p(strlit "create_ether")args ->YcC YbZ caller(field_word bo rcs)p(strlit "create_ether")args).
{ intros p args Here w b ls rt r t Aw Same Enter E Finish;unfold field_word in *;rewrite<-Same.
pose proof Storage as(Scr&_&Early0&_).
exact(credit_memory O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr
(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends)
be0 rcs skey fee j(YaAV O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0
(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends)
P p args Here _(or_introl St32)w b ls rt r t Aw Enter E Finish). }
assert(Iw:Ya u(strlit "index")(n2w j))by(unfold Ya;rewrite(QalD.Yc3Q high caller u C At);exact Id).
pose proof(QaG4.Yes3 caller bo rcs out j(j+1)C Bo Id ltac:(lia)BoRcs RowEnd)as Dest.
pose proof(Yetd caller bo rcs out M Bo ltac:(lia)ltac:(lia)Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(Yb8b high u j dst Iw Ad)as(b&p&Bu&Read&->).
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in Bu.
injection Bu as <-;unfold Yj in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as <-.
exact(A high).
Qed.
Lemma YfLx a:Qauw.credit_address O bs bo log caller rcs j a ->Kp a.
Proof.
intros[(_&Off)|(Hi&_)]h Eq;subst a.
- pose proof(Off(Dst h)8 ltac:(split;[reflexivity|right;exists h;reflexivity]))as[B|B];lia.
- rewrite YfSd in Hi;pose proof(proj2 YdYj);destruct h;lia.
Qed.
Theorem supply hc z:Yo caller hc ->Before z ->(del<>n2w 0 ->held caller z) ->reached YbZ caller Yti z ->
exists lp c0,Ya z(strlit "lp")lp /\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\c0<=4294967296 /\(forall hz,Yo z hz ->w2n tx+64*c0<=w2n hz) /\
forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(Steady0 a /\w2n out<=w2n a \/Yql a) /\
exists w,Yj z lp(i*8)=Word w /\w2n YF<=w2n w /\w2n w+40<=w2n hc.
Proof.
intros Hc Inv Hz At.
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct YdYj as(Floor&Room).
assert(Bound:w2n Yy+64<dimword 64)by(apply N.ltb_lt;vm_cast_no_check(eq_refl true)).
pose proof Storage as(Scr&_&Early0&_&(Out&_)&Pub).
destruct(ReceiptEntry.receipt_entry caller z out Kp Mc Floor Sponge ltac:(lia)Inputs Ylf5 At)as(u&v&hp&Up&V&Hv&Low&Hi&All).
pose proof(path_mapped _ _ _ _ Mc(cut_path_reaches _ _ _ _ _ Up))as Mu.
destruct(classic(del=n2w 0))as[Zero|Nz].
- assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(path_local _ _ _ _ _ _ Up(proj1 Ycgn));exact Out).
destruct(Yo8 Yaka YbZ caller u Y5X _(proj2 Ycgn)
(proj1 Mc)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Up)eq_refl)as(hq&Hq&Lowq&Hiq).
assert(Su:Yj u out 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite(Yg8i O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Storage P Ends Writes After Own u Up);exact(NoTable Zero). }
destruct(YhsX u v out hq Mu Ou Su Hq Hiq V)as(Lv&_&C8&_).
destruct(All hq Lv)as(_&_&Cost&R).
assert(Miss:forall q,q<=8 ->Kp(hq+n2w q)%w).
{ intros q Q h Eq;apply(f_equal w2n)in Eq;rewrite YfSd,Yq in Eq by lia;destruct h;lia. }
destruct(R(Miss 0 ltac:(lia))(Miss 8 ltac:(lia)))as(Lp&Nl&Iz).
assert(Count:YmO v hq=0).
{ unfold YmO,QbA.Y8;unfold Yj in C8;rewrite C8;reflexivity. }
rewrite Count in Nl,Cost.
exists(Yn6 v hq),0;split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[lia|split;[intros hz Hzh;specialize(Cost hz Hzh);lia|intros i I;lia]]]]].
- destruct(Pub Nz)as(logs&h0&Slot&Nonzero&High&H0&Fit&Data&_&_&_&Cells).
pose proof(YfLs O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr
(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends)
be0 rcs skey fee j(YaAV O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0
(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends)
out logs h0 P Out Slot H0 Fit Front BoRcs RowEnd Cells)as Carry.
destruct(Carry u Up)as(Ou&Su&_&Keep).
destruct(YdH2 u v out logs Ou Su Nonzero V)as(Lv&Mem&_).
destruct(All logs Lv)as(_&_&Cost&R).
destruct(R(YfLx _(Cells _(or_intror(or_introl eq_refl))))(YfLx _(Cells _(or_intror(or_intror(or_introl eq_refl))))))as(Lp&Nl&Iz).
assert(Ed:Yn6 v logs=Yn6 caller logs).
{ unfold Yn6,QbA.Y8;rewrite Mem,(Keep _(or_introl eq_refl));reflexivity. }
assert(En:YmO v logs=YmO caller logs).
{ unfold YmO,QbA.Y8;rewrite Mem,(Keep _(or_intror(or_introl eq_refl)));reflexivity. }
rewrite Ed in Lp;rewrite En in Nl,Cost.
exists(Yn6 caller logs),(YmO caller logs).
split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact(proj1(proj1(proj2(proj2 Data))))|split;[intros hz Hzh;specialize(Cost hz Hzh);lia|]]]]].
intros i I a.
destruct(Table Nz logs Slot)as(h1&H1&(LowD&EndD)&Rows).
assert(h1=hc)by(unfold Yo in H1,Hc;rewrite Hc in H1;now injection H1);subst h1.
assert(Ca:Qauw.credit_address O bs bo log caller rcs j a).
{ apply Cells;right;right;right;exists i;split;[exact I|left;reflexivity]. }
split.
+ destruct Ca as[St|(Ha&_)];[left;split;[exact St|]|right;exact Ha].
unfold a;pose proof(w2n_lt logs);rewrite Yq by lia;lia.
+ destruct(Rows i I)as(R1&R2);exists(Yu2 caller(Yn6 caller logs)i);split;[|exact(conj R1 R2)].
unfold Yj;change((Yn6 caller logs+n2w(i*8))%w)with a.
rewrite(Qauw.YbXd O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z a(conj Inv(Hz Nz))Ca).
exact(QbA.loaded_word _ _).
Qed.
End Source.
End ReceiptSource.
Module LedgerPush.
Import extra asm Qkr Qa7 alignment list lemmas Base Classical words finite_map string mlstring panLang panSem panProps Ast SourceSemantics Qaf Qaj Qcw QQc.
Import QdP Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa QdC QcB Qae Qad QeS QRn Qch Qax QY QgF Qah.
Import QZ QaL Qb0 Qam Qab Qei QOM QcG Qct QPw QOi QNy QaM Qac QSt Qtr QEY Qbd QOl QLD QfB QOq.
Import Qqq QQh QM6 QaI Qol QaY QcJ QbN QNt QIY QW3 QdRX QbkR Qa0x Qiu Qak QaF QaJ Qdu Qat QaC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YbZX {F}(Good:word 64->Prop)(s:state 64 F)(d:word 64)(n:N):=
forall i,i<n ->exists w,Yj s d(8*i)=Word w /\Good w.
(* Each unused row carries 64 bytes of receipt space into the push loop.
   A doubling from c to 2*c consumes 16*c additional bytes. *)
Definition funded (l hp:word 64)n c remaining:=
 w2n l+64*(n+remaining)+16*c<=w2n hp+128.
Lemma advance l x y n c d k:w2n x<=w2n y ->funded l x n c d ->k<=d ->funded l y n c k.
Proof. unfold funded;lia. Qed.
Definition Ycrq {F}(Good:word 64->Prop)(s:state 64 F)(l:word 64)(reserve:N):=exists hp d n c,
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\YfF s l d n c /\0<c /\n<=c /\
w2n l+24<=w2n d /\w2n d+8*c<=w2n hp /\((n=0 \/aligned 3 d) /\funded l hp n c reserve) /\YbZX Good s d n.
Lemma YleB(base:word 64)n:w2n base+n*8<dimword 64 ->aligned 3(base+n2w n*n2w 8)%w ->aligned 3 base.
Proof.
intros Fit A;apply aligned_w2n in A;apply aligned_w2n.
rewrite word_mul_n2w,Yq in A by exact Fit.
change(2^3)with 8 in *;rewrite N.Div0.mod_add in A;exact A.
Qed.
Theorem YklB {F}(s z t:state 64 F)(Good:word 64->Prop)l key e rv value j c0:j<c0 ->
mapped s ->Ycrq Good s l (c0-j) ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->Good value ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
Ycrq Good t l (c0-(j+1)).
Proof.
intros More M(hp&data&n&cap&Heap&AlH&Limit&Words&Pos&Size&Header&End&(AlD&Budget)&Rows)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
destruct(YbiO(YR9 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
assert(Old:forall i,i<n ->Yj z(if n<?cap then data else hp)(8*i)=Yj s data(8*i)).
{ intros i I;destruct(n<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w n:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(Ycbj(YR9 s l)z l data(n2w n) (n2w cap) (n2w 8)rv eq_refl eq_refl B Len K Lt Run)as(_&_&Keep).
unfold Yj;rewrite Keep;[reflexivity|].
intro Clash;apply(f_equal w2n)in Clash;pose proof(w2n_lt hp);rewrite !Yq in Clash by lia;lia.
- apply N.ltb_ge in Room;assert(Eq:cap=n)by lia;subst cap.
destruct AlD as[Z|AlD];[lia|].
rewrite(N.mul_comm 8 i).
refine(YiTG(YR9 s l)z l hp n rv M Heap Limit Fit eq_refl eq_refl Len K data B AlD AlH(or_introl End)_ _ Pos Run i I);pose proof(w2n_lt hp);lia. }
destruct(YbMN s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(->&New&Span).
intros writer Val Gv Write.
destruct(YbE writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(Dom&At&Keep).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
set(stop:=if n<?cap then hp else Yaa hp(n2w(8*cap*2)))in *.
assert(AlSlot:aligned 3(base+n2w n*n2w 8)%w).
{ apply Yb3p;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dz.
change(memaddrs writer)with(memaddrs z)in Dom;rewrite Dz in Dom.
change(memaddrs(YR9 s l))with(memaddrs s)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
assert(AlStop:aligned 3 stop)by(unfold stop;destruct(n<?cap);[exact AlH|exact(Ymq _ _)]).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n stop /\w2n stop<=w2n Yy).
{ unfold base,capacity,stop in *;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos'&Size'&Head'&End'&Lim').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).
exists stop,base,(n+1),capacity;split.
{ unfold Yo;rewrite(proj2(Ybi _ _ _ _ Write));exact Frontier. }
split;[exact AlStop|split;[exact Lim'|split]].
{ destruct New as(B'&N'&K');unfold YfF,Yj in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia. }
split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[exact End'|split]]]].
{ split;[right;apply(YleB base n);[lia|exact AlSlot]|].
  unfold funded in *;unfold stop,capacity in *;destruct(n<?cap);lia. }
intros i I;destruct(N.eq_dec i n)as[->|Ne].
- exists value;split;[|exact Gv].
unfold Yj;rewrite<-At;f_equal;rewrite word_mul_n2w,N.mul_comm;reflexivity.
- destruct(Rows i ltac:(lia))as(w&Cell&G);exists w;split;[|exact G].
rewrite<-Cell,<-(Old i ltac:(lia));unfold Yj;apply Keep.
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia.
Qed.
Lemma Yjv6 {F}(s:state 64 F)e p w:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some(ValWord w) ->memory s p=Word w.
Proof.
intros E R;cbn[eval]in R;rewrite E in R;cbn[ValWord mem_load mem_load_f is_wf_shape]in R.
destruct(classical_dec _)in R;[|discriminate R];injection R as R;destruct(memory s p);congruence.
Qed.
Section Loop.
Context {F:Type}(Good:word 64->Prop)(P:footprint)(s0:state 64 F)(bo l lp:word 64)(c0:N).
Let Kept_word:=fun a:word 64=>P a \/Qbmf.Yql a.
Hypothesis Source:forall i,i<c0 ->Kept_word(lp+n2w(i*8))%w /\exists w,Yj s0 lp(i*8)=Word w /\Good w.
Hypothesis Small:c0<4611686018427387904.
Hypothesis Cell:P(bo+n2w 40)%w.
Definition loop_inv(u:state 64 F):=mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yaj u bo 40 l /\YC1 u l P /\(forall a,Kept_word a ->memory u a=memory s0 a) /\
Ya u(strlit "lp")lp /\Ya u(strlit "nl")(n2w c0) /\exists j,j<=c0 /\Ya u(strlit "i")(n2w j) /\ Ycrq Good u l(c0-j).
Lemma loop_row u t w:loop_inv u ->eval u(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))=Some(ValWord w) ->w<>n2w 0 ->
evaluate(YwG,u)=(None,t) ->loop_inv t.
Proof.
intros(M&Bo&Slot&Live&Old&Lp&Nl&j&Jc&Ij&State)Test Nz Run.
assert(Lt:j<c0).
{ pose proof(YctD u _ _ _ _ _ Ij Nl Test Nz)as L.
rewrite small_less,!w2n_n2w,!N.mod_small in L by(rewrite ?w2n_n2w,?N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply N.ltb_lt in L;exact L. }
destruct(YbM2 u t bo l P M Bo Slot Live Run)as(LiveT&Kept0).
assert(Kept:forall a,Kept_word a ->memory t a=memory u a).
{ intros a[A|A];[exact(Kept0 a A)|exact(Qbmf.YgKW u t bo l P a M Bo Slot Live Run A)]. }
assert(Locals:forall k,Qcw.keeps_local k YwG=true ->FLOOKUP(locals t)k=FLOOKUP(locals u)k)
by(intros k K;exact(Qcw.YeV k(YwG,u)K _ _ Run(or_introl eq_refl))).
pose proof(YP _ _ _ _ Run M)as Mt.
assert(BoT:FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yao _ _(proj1 block_output_name_checked) (_,u) (proj1 M) (eq_refl:keeps_key(strlit "bo")YnH YwG=true)_ _ Run);exact Bo. }
assert(SlotT:Yaj t bo 40 l).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj;rewrite Kept by(left;exact Cell);exact(proj2 Slot)]. }
assert(LpT:Ya t(strlit "lp")lp)by(unfold Ya;rewrite Locals by(vm_cast_no_check(eq_refl true));exact Lp).
assert(NlT:Ya t(strlit "nl")(n2w c0))by(unfold Ya;rewrite Locals by(vm_cast_no_check(eq_refl true));exact Nl).
enough(Ycrq Good t l(c0-(j+1)) /\Ya t(strlit "i")(n2w(j+1)))as(StateT&It).
{ split;[exact Mt|split;[exact BoT|split;[exact SlotT|split;[exact LiveT|split;[intros a A;rewrite Kept by exact A;exact(Old a A)|
split;[exact LpT|split;[exact NlT|exists(j+1);split;[lia|split;[exact It|exact StateT]]]]]]]]]. }
clear Locals LpT NlT SlotT BoT Mt LiveT Kept Kept0.
destruct Slot as(Dom&Ptr).
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&x&Args&Look&Call&Tail&->).
assert(Enter:QJ.entry_call u(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yuk _ _ _ _ Store)as(v&Val).
destruct(Yhm _ _ _ Val)as[r ->].
destruct(YaxN false u pc ls rt(proj1 M)Enter)as(actual&Operand&->&Eq).
pose proof(YNt u _ _ _(Ydy u _ _ _ Bo)Dom Ptr)as Read.
change(eval u(Ya7(strlit "bo")(YR8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
set(writer:=set_var(YM8 false)rv(set_locals(locals u)z))in *.
assert(Lw:Ya writer(strlit "lp")lp)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lp).
assert(Iw:Ya writer(strlit "i")(n2w j))by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ij).
assert(Addr:eval writer(YaIh(strlit "lp"))=Some(ValWord(lp+n2w(j*8))%w)).
{ exact(YbgW writer _ _ _ Lw Iw). }
pose proof(Yjv6 writer _ _ r Addr Val)as Here.
destruct(Source j Lt)as(Pj&g&Cg&Gg).
assert(Gr:Good r).
{ enough(E:Word r=(Word g:word_lab 64))by(injection E as ->;exact Gg).
rewrite<-Here,<-Cg;change(memory writer)with(memory z);unfold Yj;rewrite<-(Old _ Pj).
destruct Live as(hp&data&n&cap&Heap&Words&Pos&Size&Header&(End&Limit)&Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YaDO u l Kept_word).
{ apply(YaWR u l data hp n cap Kept_word M Heap Limit Fit Size B Len K).
- intros Spare a[A|A][E|E];[destruct(Sep a A)as(_&Head&Buffer)|destruct(Sep a A)as(_&Head&Buffer)|unfold Qbmf.Yql in A..];apply(f_equal w2n)in E.
+ rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a[A|A][(off&In&E)|(Over&Up)].
+ destruct(Sep a A)as(Low&Head&_).
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ destruct(Sep a A)as(Low&Head&_);lia.
+ unfold Qbmf.Yql in A;destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ unfold Qbmf.Yql in A;lia. }
destruct(Protected z rv Call)as(slot&_&Other);exact(proj2(Other _ Pj)). }
pose proof(YklB u z mid Good l(YM8 false)(YakO false)rv r j c0 Lt M State Call Val Gr Store)as After.
destruct(YcU _ _ _ _ Step)as(value&Inc&->).
split;[exact After|].
assert(Im:Ya mid(strlit "i")(n2w j))by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Store));exact Iw).
pose proof(Ybc mid(strlit "i")_(n2w 1)Im)as V.
rewrite V in Inc;injection Inc as <-.
rewrite word_add_n2w;unfold Ya,YcP;cbn[set_locals set_var locals res_var].
destruct(FLOOKUP(locals u)(YM8 false));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM].
all:reflexivity.
Qed.
Theorem YkqC s t:loop_inv s ->evaluate(YtP,s)=(None,t) ->loop_inv t.
Proof.
intros I Run.
refine(proj1(YbHD loop_inv _ YwG eq_refl _ _ _ s t I Run)).
- intros u A;exact A.
- reflexivity.
- intros u z w A;exact(loop_row u z w A).
Qed.
End Loop.
End LedgerPush.
Module LedgerLoop.
Import Qar Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah.
Import QU Qan Qaj QQ Qab Qaf QJ Qnu Qaa QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qnt Qar Qae Qnu Q9H Qag Qig Qac Qao Qqa QaI Qf1 QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ Qdg Qac.
Import QaJ Qax Qzn QU7 QNt QOq QTt QU6 QaM Qkg QW3 QIY QfB QaC QaY QbEd Qct QXw Qbmf Qatg QbUz QaaG.
Import QaNF Qbg QYn QaOi LedgerPush.
Local Opaque evaluate guestAst Yi.
Definition rows_state {F}(Good:word 64->Prop)(s:state 64 F)(raw stb:word 64):=Ycrq Good s raw 0 /\
forall d n c d2 n2 c2,YfF s raw d n c ->YfF s stb d2 n2 c2 ->8*c<=w2n Yy ->8*c2<=w2n Yy ->
YS d(8*c)d2(8*c2).
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YAD bo rcs j).
Local Abbreviation Inv0:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation YiZ:=(QaaG.YiZ bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log YiZ).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first YiZ caller).
Hypothesis Free:YN7 O item bs arr tx msg YiZ.
Hypothesis Facts:QaaG.Yayd O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YS raw 24 sd(8*sc).
Hypothesis Apart:YS rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:YbZX Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->Steady0(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\funded raw tx rn rc 0.
Definition Yg8X(z:S):=exists hz lp c0,Yo z hz /\Ya z(strlit "lp")lp /\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\
c0<=4294967296 /\w2n tx+64*c0<=w2n hz /\forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(w2n a+8<=w2n hz /\outside YiZ a \/Yql a) /\
exists w,Yj z lp(i*8)=Word w /\Good w.
Definition vectors_after(z w:S):=exists hz,Yo z hz /\
(Y4J hz raw rd rc w /\Y4J hz stb sd sc w) /\YjF(YRx(w2n hz))w /\
(forall k,List.In k(strlit "bs"::strlit "ts"::YZR) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z /\be w=be z /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hz ->outside YiZ a ->memory w a=memory z a.
Theorem YkWB z t:Yg8X z ->Inv0 z ->reached YbZ caller Yti z ->evaluate(Yti,z)=(None,t) ->
exists w u,rows_state Good w raw stb /\vectors_after z w /\reached YbZ caller YBF w /\Carry w /\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(YBF,w)=(None,u) /\
Yx t=Yx u /\memaddrs t=memaddrs u /\be t=be u /\
(forall q y,reached Yti z q y ->YVp q=true ->reached YBF w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Source Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz)&Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(Yaml O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached YbZ caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YaVs YbZ p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
assert(Oct:forall o,List.In o[0;8;16] ->o<=16)by(intros o Io;cbn in Io;clear -Io;intuition lia).
destruct(Ybzi[strlit "out"]store_leaf YsL(fun f _=>YaWL f)Yti z
(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))
ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])
ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybi _ _ _ _ Ev));exact E|rewrite(proj2(Ybi _ _ _ _ Ev));exact G])
ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(Ya5S u0 t0 f args b ls rt v(YN _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])
Yti stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path&(Out&Ptr)&Push&D1&D2&D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YtP,z)=(None,?m),B:caller_path _ _ _ YEr ?m |- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YP _ _ _ _ Loop Mz)as M1.
set(P1:=fun a=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);pose proof(Oct o Io);lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);pose proof(Oct o Io);lia. }
assert(Below:forall b len,YiZ b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_&(hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit)&_).
pose proof(Yc7 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2)&_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:YiZ raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:YiZ rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:YiZ stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:YiZ sd(8*sc))by(right;right;right;split;reflexivity).
destruct(QaaG.Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi&[Free1|(o&Io&->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YS in Hdr,Data;pose proof(Oct o Io);lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YbwR z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,YfF z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->YiZ d(8*cap) ->off=0 ->Y4J hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,YfF caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->YfF z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold YfF,Yj in *;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(YgKV z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2)&A3).
pose proof(YbxV YtP z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2)&A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1&(Grow1&Lim1)&Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct Source as(hs&lp&c0&Hs&Lp&Nl&Iz&C0&Debit&Src).
pose proof(Yc7 z hp hs H Hs)as Ehs;subst hs.
assert(Capped:w2n hp<=w2n Yy)by exact Lim.
assert(QState:Ycrq Good z raw(c0-0)).
{ exists hp,rd,rn,rc;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact(Wz _ _ _ _ VRaw WRaw)|split;[exact PosRaw|split;[exact SizeRaw|split;[exact HdRaw|split;[exact(Below _ _ Rrd)|split;[split;[exact(proj1 AlRd)|destruct AlRd as(_&Budget);unfold funded in *;lia]|]]]]]]]]].
intros i I;destruct(RowsC i I)as(w&Cw&Gw);exists w;split;[|exact Gw].
unfold Yj in *;rewrite(Sz _(RdIn i ltac:(lia)));exact Cw. }
assert(QInv:loop_inv Good P1 z bo raw lp c0 z).
{ split;[exact Mz|split;[exact Bz|split;[exact Slot1|split;[exact Live1|split;[reflexivity|split;[exact Lp|split;[exact Nl|exists 0;split;[lia|split;[exact Iz|exact QState]]]]]]]]]. }
assert(QSrc:forall i,i<c0 ->(P1(lp+n2w(i*8))%w \/Yql(lp+n2w(i*8))%w) /\exists w,Yj z lp(i*8)=Word w /\Good w).
{ intros i I;destruct(Src i I)as([(A&B)|A]&R);(split;[|exact R]);[left;split;[exact A|left;exact B]|right;exact A]. }
destruct(YkqC Good P1 z bo raw lp c0 QSrc ltac:(lia)Slot40 z u1 QInv Loop)as(_&_&_&_&_&_&_&jFinal&_&_&(qh&qd&qn&qc&Qh&_&_&Qw&Qpos&Qsize&Qhd&Qend&Qal&Qrows)).
pose proof(Yc7 u1 hp1 qh H1 Qh)as Eqh;subst qh.
assert(QPlace:(qd=rd /\qc=rc) \/w2n hp<=w2n qd).
{ destruct MovedRaw1 as(h2&d2&n2&c2&Hh2&(_&Lh2)&Vq&_&_&_&_&Eq2&Pl).
destruct(BloomLoop.YbmO u1 raw qd qn qc d2 n2 c2 Qw Vq ltac:(lia)ltac:(lia))as(->&->);exact Pl. }
clear Src QSrc QInv QState.
destruct(Yblh u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(Yatd YsL stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YEr u1 p s ->YJ p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
pose proof(YaZE YEr u1(w2n hp)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx&(Growx&Limx)&_).
destruct(QaaG.Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72)&(hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd&(End&_)&Sep)).
{ intros a(Hi&[Free1|(o&Io&->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YS in Hdr,Headers;pose proof(Oct o Io);lia. }
pose proof(Yc7 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yaj x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite <-(proj2 Mz);exact Dom72|unfold Yj in *;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
set(P3:=fun a=>P2 a \/(w2n qd<=w2n a /\w2n a+8<=w2n qd+8*qc)).
assert(Growx1:w2n hp1<=w2n hx).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as(h3&Hh3&(G3&_)&_).
pose proof(Yc7 x hx h3 Hx Hh3)as Eh3;(rewrite Eh3 in G3||rewrite<-Eh3 in G3);exact G3. }
assert(Edz:dz=sd /\cz=sc).
{ pose proof(Below _ _ Rsd);exact(BloomLoop.YbmO z stb dz nz cz sd sn sc Vz(Wz _ _ _ _ VStb WStb)ltac:(lia)ltac:(lia)). }
destruct Edz as(->&->).
assert(Live2:YC1 x stb P3).
{ exists hx,sd,nz,sc;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vz.
- intros a[I|(I1&I2)];[destruct(Sep a I);split;[lia|assumption]|].
pose proof(Below _ _ Rstb);pose proof(Below _ _ Rsd);split;[lia|].
destruct QPlace as[(->&->)|Far];[|lia].
unfold YS in Hdr,Data,Apart;lia. }
assert(StbX:Y4J hx stb sd sc x).
{ exists hx,sd,sn,sc;split;[exact Hx|split;[lia|split;[|split;[exact PosStb|split;[exact SizeStb|split;[lia|split;[exact HdStb|split;[pose proof(Below _ _ Rsd);lia|left;auto]]]]]]]].
assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vq. }
assert(MovedStb:Y4J hp stb sd sc x).
{ refine(Yd38 hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite <-(Yc7 z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
destruct(YgIT caller x t1 bo stb P3 hx sd sc Mc Atx Mx Bx Slot72x Live2 StbX Push)as(w&u&MovedWX&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3&(Pw&Sw)&Edge&Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
pose proof(BloomLoop.YjJX hx hp stb sd sc w Growx MovedWX)as MovedW.
assert(MovedRaw:Y4J hp raw rd rc w).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw&(Groww&Limw)&_).
refine(Yd38 hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite <-(Yc7 u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YZR) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z /\be w=be z /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->outside YiZ a ->memory w a=memory z a).
{ split;[|split;[|split]].
+ intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+ rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+ rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+ intros a _ Hi Free1;rewrite Kw by(left;exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
assert(Extra:rows_state Good w raw stb).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw&(Groww&Limw)&Alw).
assert(Same:forall o,List.In o[0;8;16] ->memory w(raw+n2w o)%w=memory u1(raw+n2w o)%w).
{ intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Vw:YfF w raw qd qn qc)by(unfold YfF,Yj in *;rewrite !Same by(cbn;auto);exact Qw).
split.
- exists hw,qd,qn,qc;split;[exact Hw|split;[exact Alw|split;[exact Limw|split;[exact Vw|split;[exact Qpos|split;[exact Qsize|split;[exact Qhd|split;[lia|split;[split;[exact(proj1 Qal)|exact(advance _ _ _ _ _ _ _ Groww (proj2 Qal)(N.le_0_l _))]|]]]]]]]]].
intros i I;destruct(Qrows i I)as(v&Cv&Gv);exists v;split;[|exact Gv].
assert(Ei:w2n(qd+n2w(8*i))%w=w2n qd+8*i)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hp1);lia]).
unfold Yj in *;rewrite Kw by(right;rewrite Ei;lia);rewrite Keep2 by(rewrite Ei;lia);exact Cv.
- intros dA nA cA dB nB cB V V2 Lc Lc2.
destruct(BloomLoop.YbmO w raw dA nA cA qd qn qc V Vw Lc ltac:(lia))as(->&->).
destruct MovedWX as(h3&d3&n3&c3&Hh3&(_&Lh3)&V3&_&_&_&_&Eq3&Pl).
destruct(BloomLoop.YbmO w stb dB nB cB d3 n3 c3 V2 V3 Lc2 ltac:(lia))as(->&->).
pose proof(Below _ _ Rsd).
destruct Pl as[(->&->)|Far];[|left;lia].
destruct QPlace as[(->&->)|Far];[exact Apart|right;lia]. }
exists w,u;split;[exact Extra|];split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(YbDI O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early YiZ Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y5q YsL YVp late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(Yb52 _ _ _ _ _ _ _ Path Pv)as(_&<-).
exact(Sites q y Inside Mark).
-
intros c Nl0 Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(Qcw.YeV(strlit "nl")(YtP,z)YbOX _ _ Loop(or_introl eq_refl));exact Nl0).
rewrite(Sw a Hi).
rewrite(YcCd u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit
(cut_path_reaches _ _ _ _ _(Yatd YsL stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Ycxh z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End LedgerLoop.
Module LedgerPrefix.
Import QbO Qcu QfC Q73 Qauw Qar Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm.
Import extra Qig QY QT Qah QU Qan Qaj QQ Qab Qai Qaf QJ Qcn Qnu Qaa QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qnt Qaz QaD Qar Qae Qnu Q9H Qag Qig Qac Qax Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg.
Import QavY QaY Qapw QaM Qkg Q6S Qai5 QavD Qqa QfB Qac QaOi QaOR QaPA LedgerPush LedgerLoop.
Local Opaque evaluate guestAst Yi.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YiZ bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yex caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Storage:YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(YbZ,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YS raw 24 sd(8*sc).
Hypothesis Caps:3<=rc /\3<=sc.
Hypothesis Apart:YS rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:YbZX Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->steady O bs log(YAD bo rcs j)(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\funded raw tx rn rc 0.
Hypothesis Source:forall z,YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->
reached YbZ caller Yti z ->Yg8X bo tx rcs j raw rd stb sd rc sc Good z.
Theorem prefix_rows:rows_state Good u raw stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YcwI O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YeSr O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YkWB O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers Apart Good RowsC RdIn AlRd z t(Source z Inv Hz At)Inv At Tail)
as(w&v&RowsW&(hz&H&(Mraw&Mstb)&Ptr&Nm&Dm&Bt&Wr)&Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YaZP O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(YaHH caller z w(Hz Nz)_)].
destruct(Yc7q z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(Yf1I O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=Yd5m O hz stop)in *.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(YcVU O ws item bs pl rows n bo arr tx log buf fence first Layout Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)
by(intros s q A1 A2 A3 A4;exact(Yaz9 Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(Yg1E O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(Yego Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(YcF5 Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(Ydl2 Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(YaAZ bs tx log msg fence first x y ls Kt)). }
assert(F1:Yx u=Yx cut)by exact(f_equal(@Yx HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
destruct Rows as(Raw&Stb&_).
assert(Hw:Yo w stop)by exact Stop.
assert(HSame:forall off l d count cap,YaCe O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->
forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros off l d count cap(_&_&_&_&_&_&Head)o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
pose proof(HSame 40 raw rd rn rc Raw)as SameR;pose proof(HSame 72 stb sd sn sc Stb)as SameS.
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc7 z hz h H Hh)as E;subst h.
destruct(proj1(proj2(proj1 Ju)))as(top&_&_&_&Htop&Altop&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
destruct RowsW as((hw&d&n1&c&Hhw&Alw&Lw&Vw&Pos&Size&Hd&End&AlD&RowsD)&ApartW).
pose proof(Yc7 w stop hw Hw Hhw)as E;subst hw.
assert(Up:w2n stop<=w2n top).
{ pose proof(path_mapped _ _ _ _ Mc Atw)as Mw.
destruct(YbxV YBF w v(w2n stop)None(proj1 Mw)
 ltac:(vm_cast_no_check(eq_refl true)) ltac:(vm_cast_no_check(eq_refl true))
 ltac:(vm_cast_no_check(eq_refl true))
 (ex_intro _ stop(conj Hw(conj(conj(N.le_refl _)Lw)Alw)))Last Logic.I)
 as(hv&Hv&(FloorV&_)&_).
assert(Gv:globals u=globals v)by exact(f_equal (@snd _ _) (eq_trans F1(eq_trans D1 E1))).
unfold Yo in Htop;rewrite Gv,Hv in Htop;injection Htop as <-;exact FloorV. }
assert(Place:((d=rd /\c=rc) \/w2n hz<=w2n d) /\rc<=c).
{ destruct Mraw as(h2&d2&n2&c2&Hh2&(_&Lh2)&V2&_&_&C2&_&Eq2&Pl).
destruct(BloomLoop.YbmO w raw d n1 c d2 n2 c2 Vw V2 ltac:(lia)ltac:(lia))as(->&->);split;[exact Pl|exact C2]. }
destruct Place as(Place&Three).
assert(Low:w2n log+YH<=w2n hz /\w2n(YE bs)+64<=w2n hz).
{ destruct Raw as(_&_&_&_&_&_&Head).
destruct(proj1(Head 0 ltac:(cbn;auto)))as(b&len&Ob&L1&L2&_);pose proof(Bounds b len Ob);lia. }
assert(EndU:w2n d+8*c<=w2n top).
{ destruct Place as[(->&->)|Far].
- destruct(Free rd(8*rc)(or_intror(or_introl(or_intror(conj eq_refl eq_refl)))))as((B&L&I&Fit)&_);pose proof(BoundY B L(Inc _ _ I));lia.
- assert(I:Y d(8*c))by(right;lia);pose proof(BoundY d(8*c)I);lia. }
assert(DSame:forall i,i<n1 ->memory u(d+n2w(8*i))%w=memory w(d+n2w(8*i))%w).
{ intros i I;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct Place as[(->&->)|Far].
- destruct(proj1(RdIn i ltac:(lia)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest).
- exists d,(8*c);split;[right;lia|split;[lia|split;[lia|]]].
unfold YA;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
split.
- exists top,d,n1,c;split;[exact Htop|split;[exact Altop|split;[exact Max|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[exact EndU|split;[split;[exact(proj1 AlD)|exact(advance _ _ _ _ _ _ _ Up(proj2 AlD)(N.le_0_l _))]|]]]]]]]]].
+ unfold YfF,Yj in *;rewrite !SameR by(cbn;auto);exact Vw.
+ intros i I;destruct(RowsD i I)as(g&Cg&Gg);exists g;split;[|exact Gg];unfold Yj in *;rewrite(DSame i I);exact Cg.
- intros d1 m c1 d2 m2 c2 V1 V2 L1 L2;refine(ApartW d1 m c1 d2 m2 c2 _ _ L1 L2);unfold YfF,Yj in *.
+ rewrite <-!SameR by(cbn;auto);exact V1.
+ rewrite <-!SameS by(cbn;auto);exact V2.
Qed.
End Exit.
End LedgerPrefix.
Module LedgerTx.
Import Qauw Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah.
Import QU Qan Qaj QQ Qai Qaf QJ Qcn Qaa QaR QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qaz QaD Qae Qh5 Q9H Qig Qac Qax Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg.
Import QavY QaY Qapw QaM Q6S Qai5 QavD Qqa QaR Qac QaOi QaOR Qau QaPA QgA QfR Qait Qt8 QxB QxS Qtb QSb.
Import QKB QLL QlT QN Qad Qako QCv QbiJ QbsP Qcd9 LedgerPush LedgerLoop LedgerPrefix QdR0 FunctionalExtensionality.
Local Opaque evaluate guestAst Yi.
Definition Ya8V(hc w:word 64):=w2n YF<=w2n w /\w2n w+40<=w2n hc.
Lemma YkWG O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)
input ctxt s0 k lower(caller cut u:S)(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yex caller ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YbZ,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yo caller hc ->
Yba start ws ->YrO O ws item bs pl rows n bo arr tx log buf fence first ->
YWm O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->
Ype O ws item bs pl rows n bo arr tx log buf msg fence first caller ->
(forall b len,YiZ bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->
YZ caller bs tx msg fence first(fun p l=>p=packet /\l=96) ->YaxP caller packet ->
w2n YF<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->
w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->
YS rdata(8*rcap)sdata(8*scap) ->((rn=0 \/aligned 3 rdata) /\funded raw tx rn rcap 0) ->YbZX(Ya8V hc)caller rdata rn ->
O rdata(8*rcap) ->w2n log+YH<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
(forall en,reached YbZ caller(Yh guestFn_encode_receipt)en ->Ybjp en) ->
(del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yb9k caller packet) ->
rows_state(Ya8V hc)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC RdO LogRd KeyRd Logs NoTable Table.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart
(Ya8V hc)RowsC _ AlRd _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yq;lia).
split.
+ exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YA;lia]]].
+ intros b len(->&[(c1&C1&->)|(h1&->)]);right.
* assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
* assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yq by lia;lia.
- intros z Inv Hz Az.
destruct(ReceiptSource.supply O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table hc z Hc0 Inv Hz Az)
as(lp&c0&Lp&Nl&Iz&Small0&Debit&Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz&_&_&_&Hhz&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|split;[exact(Debit hz Hhz)|]]]]]].
intros i I a;destruct(Cells i I)as(Place&w&Hw&Good);split;[|exists w;exact(conj Hw Good)].
destruct Place as[(((b&len&Ob&_&_&Fit)&_)&Up)|Sc];[left|right;exact Sc].
split.
+ pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+ intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem YkWs input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner
c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yex caller ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YbZ,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->
Yo caller hc ->Ya caller(strlit "out")packet ->
Yae5 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->Ybx caller msg ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->
3<=rcap ->3<=scap ->w2n raw+24<=w2n stable ->
(forall b len,Yi3 raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
YZ caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->
Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->
w2n YF<=w2n bo ->w2n log+YH<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
YS rdata(8*rcap)sdata(8*scap) ->((rn=0 \/aligned 3 rdata) /\funded raw tx rn rcap 0) ->YbZX(Ya8V hc)caller rdata rn ->
Ycx4 caller(fun _=>True) ->
(Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) ->
(Yj caller packet 24<>Word(n2w 0) ->Yb9k caller packet) ->
rows_state(Ya8V hc)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)
WarmC((_&hp&_&VA&_)&(Rt1&_)&_&(hp2&H2&OwnL)&_)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd RowsC Inputs NoTable Table.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
set(V:=Yi3 raw rdata rcap stable sdata scap)in *.
pose proof VA as(Hh&_&(_&Sraw)&(_&Sstb)&((Vr1&Vr2&Vr3)&PosR&SzR&HdR&EdR)&((Vs1&Vs2&Vs3)&PosS&SzS&HdS&EdS)&_&_&(Low88&_)&_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc7 caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_&(((_&Tr)&_&(Wr1&Wr2&Wr3)&Pr&Zr&Hr&_)&((_&Ts)&_&(Ws1&Ws2&Ws3)&Ps&Zs&Hs&_)&_)&_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,YiZ bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit)&_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo /\len=Yc5 bo arr)).
assert(OwnV:YZ caller bs tx msg1 fence1 first1 VL).
{ refine(Yd4 caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(->&->)];[exact(Vtx b len I)|unfold Yc5;lia]. }
pose proof(YQ4 caller bs tx msg fence first O VL X(Ye3S caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in *.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YcCC O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(YcVU O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):Ype O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
pose proof Stor1 as(_&_&(_&_&_&Index0&(Rcs1&_)&_)&_&(Out0&DelC&_)&_).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(BloomTx.Yll5 O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,YiZ bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)
by(intros b len I;apply Older;rewrite(BloomTx.YgFr bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:YZ caller bs tx msg fence first(fun p l=>p=packet /\l=96)).
{ refine(Yg0b caller bs tx msg fence first X _ RtX _);intros b len(->&->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
subst rn0.
destruct Inputs as(o&Oo&_&Sponge&Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(YkWG O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC
ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re)
(fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End LedgerTx.
Module LedgerRows.
Import Q3d Q2c QYS QYJ QUD Qaf7 QLg Q7e QaqZ Qasn QZu Qar9 QZl Q0S Qei QKU Qcq Qd8 Qct QeZ ProtectedGlobal Qfa.
Import QbO QcS Qef QdR Qat QcN Qgy Qaw Qd5 QLR QaC QaP Qh3 Qi5 QiE Qls Qd0 Qjd Qa0 QKt QeH Qdf.
Import Q0e Qb0 Qcw Qdc QX3 QazP Qaxd QazO QaAW QaQa QaBc QaoG QaB6 QasE QaqD QaCT QawV Qaso QpX QbUC Qauw Q0y.
Import Qch Qiw Qabu Qabl Q9H Qbz Q6y ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qacx Qadq Qabm QafH QadY QafU QafI Qafn Qag3 Qag4 Qahx Qaga.
Import Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY QaY Qapw Q6S Qai5 QavD QfB QaOi QaOR QaPA QSb Qauc.
Import QaDD QasD Qaid QarZ QRj Qaaa Qag2 Qar0 QWs QKM QhO QNu Qye QOs Qyo QOd QJp Qax QaZ Qahh QWD QU8.
Import QT5 QWq QKL QUF QSF QW5 Qbb QXs QPO Q3V QqJ Q0u QajM Qait QaGJ Q7y Qaj5 Qant alist QT QU Qan.
Import Qad Qaq Qbu Qae Qaf alignment Ql7 Qtr Q92 Q6j QUG Qn2 QqZ Qr6 QsT QuY Qnw Qde QQa Q9u QT6 QSx.
Import Qxb Qbk QaU Qba Qah Qig Qaq0 QapP QgF Qdv QZ QTP Qaq1 QarA Qaqb QVe QamB QalA QMR Qaa Base Classical.
Import words lemmas finite_map extra string mlstring asm Lia Ast HostMemory SourceSemantics Parameters panLang panSem panProps QG QN Qai QQ QY QaM Qb2.
Import Qb7 Qam Qa8 Qbt QJ Qac QCA QagS QG8 Q1A Qafb QtG Qaj Qab Qaiu QaoH QNC QRA QXx Qk1 Qvq QfG.
Import Q1y Qzn QDN Qat2 QSa Qafo Qago Qaiv QabD Q6J QabR Qab9 Qahy QKB QCn Qtb Qt8 QxB QxS QLL Qly QKP.
Import Qn7 Qahz Qaig QaFb QaHL QavF QaNH QbEH QcdM Qbkw Qari QbLA Qako Qasp Qans QcG QI5 QaOk QaUS Qcd9 Qddm QcPL.
Import QbsP LedgerPush LedgerLoop Qddn Qddo LedgerTx Qbvk Qddl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition block_rows(raw stable:word 64)(s:S):=exists hp d n c d2 n2 c2,
Yo s hp /\w2n hp<=w2n Yy /\
YfF s raw d n c /\0<c /\n<=c /\w2n raw+24<=w2n d /\w2n d+8*c<=w2n hp /\((n=0 \/aligned 3 d) /\funded raw hp n c 0) /\YbZX(Ya8V hp)s d n /\
YfF s stable d2 n2 c2 /\w2n stable+24<=w2n d2 /\w2n d2+8*c2<=w2n hp /\YS d(8*c)d2(8*c2).
Lemma YibG(a b0:N):(n2w a:word 64)=n2w b0 ->8*a<=w2n Yy ->8*b0<=w2n Yy ->a=b0.
Proof. exact(BloomLoop.YfzS a b0). Qed.
Lemma Ye3l(hp top w:word 64):w2n hp<=w2n top ->Ya8V hp w ->Ya8V top w.
Proof. unfold Ya8V;lia. Qed.
Lemma YhLV raw stable(s t:S)hp top:Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
(forall a,w2n raw<=w2n a \/w2n stable<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->block_rows raw stable s ->block_rows raw stable t.
Proof.
intros H T Span Keep(h0&d&n&c&d2&n2&c2&H0&_&(A1&A2&A3)&Pos&Fit&Hd&Ed&Al&Good&(B1&B2&B3)&Hd2&Ed2&Apart).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
pose proof(w2n_lt hp)as Small.
exists top,d,n,c,d2,n2,c2.
assert(K:forall(l:word 64)o,w2n raw<=w2n l \/w2n stable<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yq;lia).
apply Keep;rewrite Eo;[destruct L;[left|right];lia|lia]. }
split;[exact T|split;[exact(proj2 Span)|split;[|split;[exact Pos|split;[exact Fit|split;[exact Hd|split;[lia|split;[split;[exact(proj1 Al)|exact(advance _ _ _ _ _ _ _(proj1 Span)(proj2 Al)(N.le_0_l _))]|split;[|split;[|split;[exact Hd2|split;[lia|exact Apart]]]]]]]]]]]].
- unfold YfF,Yj in *;rewrite !K by(first[left;exact(N.le_refl _)|lia]);auto.
- intros i I;destruct(Good i I)as(w&Hw&Bw);exists w;split;[|exact(Ye3l hp top w(proj1 Span)Bw)].
unfold Yj in *;rewrite K by(first[left;lia|lia]);exact Hw.
- unfold YfF,Yj in *;rewrite !K by(first[right;exact(N.le_refl _)|lia]);auto.
Qed.
Lemma YhLW(s:S)bo raw stable:Yj s bo 40=Word raw ->w2n YF<=w2n raw ->block_rows raw stable s ->
exists data m cap,m<=3145728 /\YbbN s bo raw data m cap.
Proof.
intros Slot Low(hp&d&n&c&d2&n2&c2&H&Lim&Words&Pos&Fit&Hd&Ed&(_&Space)&Good&_).
exists d,n,c;split.
{ unfold funded in Space.
  change(w2n Yy)with 2952790016 in Lim.
  change(w2n YF)with 2701132496 in Low;lia. }
exists hp;split;[exact H|split;[exact Slot|split;[exact Low|split]]].
- exact(conj Words(conj Pos(conj Fit(conj Hd(conj Ed Lim))))).
- exact Good.
Qed.
Theorem YkWR input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymr start bo pl bs cell ->reached QG.entry_call start YaW first ->
YbO first bo arr pl rows n bs cell ->
Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->
reached QG.entry_call start Yar en ->
evaluate(Yar,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
YCR start bo arr pl rows n bs cell raw stable rcs en ->
YaSk en fin rv lower site ls mid val caller z u mark ->
Yha0 start lower en caller u fin bo arr pl rows n bs cell raw stable rcs ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->
Yemt start low ->message_rows start low ->YcY6 start low ->YeBb start(low+13) ->
(forall caller,reached QG.entry_call start Yex caller ->Ycx4 caller(fun _=>True)) ->
block_rows raw stable en ->block_rows raw stable fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Lists Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top &
Pt&(RCap&SCap)&VecE&World&(LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front)&Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_&((R1&R2&R3)&RPos&RSz&RHd&REd&RCapU)&((S1&S2&S3)&SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=Yi3 raw rdata1 rcap1 stable sdata1 scap1)in *.
assert(HdRS:w2n raw+24<=w2n rdata /\w2n rdata+8*rcap<=w2n tx /\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(?&_&_&_&(_&_&_&?&_)&_);auto. }
destruct HdRS as(HdR&EdR&EdS).
pose proof(Yn _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YCf _ _ _(YN _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)
by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State
(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))
as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3)&_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_ &
_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yo in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_&(Jc&_)&_).
assert(log3=log1).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YN _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yo in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_&(_&SlE40)&(_&SlE72)&(VWr&_&FRn&_&(EdR1&_))&(VWs&_&_&_&(EdS1&_))).
destruct(BloomLoop.YbmO en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(->&->).
destruct(BloomLoop.YbmO en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(->&->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(YibG nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_)&_)&_).
pose proof CatEn as(_&(idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_)&_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(YN _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))
as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC&(HcC&_)&_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yo in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:YbZX(Ya8V hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(Ye3l tx hC w _ Bw);lia].
unfold Yj in *;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YA;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yb9k caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:Ybbo(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q&[]&_)]. }
assert(RowsU:rows_state(Ya8V hC)u raw stable).
{ refine(YkWs input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs
log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC
D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3
(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU)&ApartU).
assert(hU=topU)by(unfold Yo in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(BloomLoop.YbmO u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(->&->).
pose proof(YdoP caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YA;rewrite Yq by lia;lia. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[split;[exact(proj1 AlU)|exact(advance _ _ _ _ _ _ _ RiseU(proj2 AlU)(N.le_0_l _))]|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold YfF,Yj in *.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(Ye3l hC top w _ Bw);lia].
unfold Yj in *;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold YfF,Yj in *;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End LedgerRows.
Module LedgerExit.
Import QaH Qay Qaw Qct Qa5 QaZ Qcw Qb0 Q49 Qc2 QYs QfT Qi5 QA5 Qt2 QcQ Qap Qft QaDF Qa8d QaZT Qa8c.
Import QaC Qat QcG QeZ Qana QaP QlA Qbe Qyb Qd1 Qbw QaS2 Qaq7 Qei Qs1 QbK ProtectedGlobal Qa9r QDI Qarn QaYd Qdj.
Import Qcs Q0y Qch Qabu Qabl Q9H Qax Qbz Q6y ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qacx Qadq Qabm QafH QadY QafU QafI Qafn Qag3 Qag4.
Import Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S Qapw Qai5 QavD Q7y QPG QRG QawW QbBc QaUS QbcB.
Import Qa1t Qb6i Qddj Qcd9 Qb0c alist QT QU Qbu Qae Qaf alignment Ql7 Qtr Q92 Q6j QI5 QUG Qn2 QqZ Qr6 QsT.
Import QuY Qnw Qde QQa Q9u QT6 QSx Qxb Qbk QaU Qah Qig Qaq0 QapP QgF QTP Qaq1 QarA Qaqb QVe QamB QalA.
Import QMR Qcx Qaa Base Classical words lemmas finite_map extra string mlstring asm Lia Ast HostMemory SourceSemantics panLang panSem panProps QG QN Qai.
Import QQ QaM Qb2 Qec Qam Qa8 QJ Qac QCA QagS QG8 Q1A Qafb QtG Qau Qaj Qaiu QaoH QNC QRA QXx Qk1.
Import QfG Q1y Qzn QDN Qat2 QSa Qago Qaiv QabD Qari Q6J QabR Qahy QKB QCn Qtb Qt8 QxB QxS Qako QLL Qly.
Import QKP Qn7 Qms QRw QaKV QaIx QaKW Qafo Qab9 QaMv QayF QmW Qdv QaL8 QaOl QX6 Qad9 Qajl Qawf QaL7 QaOm QaL9.
Import QaOo QavF QaM9 Qaz9 Qwr Qazw QaBs QbEz QCB QjQ QaBL QaNH QaLA Qasp Qahz QcyU QdC QcB Qgi QC8 Qbvk LedgerTx.
Import Qddl LedgerRows Qddn Qddo Qddm QcPL QbsP QcnG QbiU Qddq Qddr QdR4 QaUe Qa84 Qczo QJV Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YcrX(start:S)(lower:N):=
forall b last,reached QG.entry_call start YaW b ->reached YaW b Ygg last ->lower<=clock last ->
exists bo arr pl rows n bs c raw stable rcs nib data m cap,
YaFR start bo arr pl rows n bs c raw stable rcs /\
Ya last(strlit "pl")pl /\
FLOOKUP(globals last)YaD=Some(ValWord nib) /\FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) /\
w2n nib+64<=w2n c /\w2n nib+64<=w2n pl /\
QaMx.Yai8 start last bo arr pl rows n bs c /\
YCR start bo arr pl rows n bs c raw stable rcs last /\
Qbhh.Yacd last bo arr /\m<=3145728 /\YbbN last bo raw data m cap.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YlS d s0 k ->YcrX(set_clock k s0)(1+1)).
Lemma fresh_rows bo arr raw stable(t:S):YbrS bo arr raw stable t ->block_rows raw stable t.
Proof.
intros(rdata&sdata&(hp&H&_&_&(WR&_&_&HdR&(EdR&Lim))&(WS&_&_&HdS&(EdS&_)))&Ra&As).
exists hp,rdata,0,16,sdata,0,16.
split;[exact H|split;[exact Lim|split;[exact WR|split;[lia|split;[lia|split;[exact HdR|split;[exact EdR|split;[split;[left;reflexivity|unfold LedgerPush.funded;lia]|split;[|split;[exact WS|split;[exact HdS|split;[exact EdS|]]]]]]]]]]]].
- intros i I;exfalso;lia.
- left;lia.
Qed.
Definition rows_ready(start:S)(low:N):=
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) /\
Yemt start low /\message_rows start low /\YcY6 start low /\YeBb start(low+13) /\
(forall caller,reached QG.entry_call start Yex caller ->Ycx4 caller(fun _=>True)).
Theorem YkWw input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YhD start(high+1) ->Ygd start(high+1) ->
Y7q start(high+1) ->YanX start(high+1) ->rows_ready start high ->
YaFR start bo arr pl rows n bs c raw stable rcs ->
YbJI start(high+1)bo arr pl rows n bs c raw stable rcs(block_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(YcH _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YNB start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs Rs.
destruct(Yb7Z start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_&((rdata&rn&rcap&sdata&sn&scap&_&_&(_&h9&_&(_&_&_&_&_&_&_&_&(Hi&_)&_)&_))&_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
refine(YhLV raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
exact(fresh_rows bo arr raw stable t(YhkJ input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)).
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(Yczz start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
refine(YkWR input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark
D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers Ys).
refine(YlA2 input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la
D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+ intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+ exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+ exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
Theorem YiF2 input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ypg start ->YOA start ->low+17<=clock start ->
YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->YcrX start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(YcH _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts)&_);destruct(Facts ltac:(lia))as((Seeds&(_&_&Rest&_)&_)&_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Ya9c input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(BloomExit.YkWN input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(YiF1 input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>block_rows raw stable)D U P Seeds Rest Txs Scans Writes
(fun bo arr pl rows n bs c raw stable rcs At=>YkWw input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)
b last Rb Rl Tl)
as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
assert(Log:exists data m cap,m<=3145728 /\YbbN last bo raw data m cap).
{ pose proof(proj1 At)as Places;destruct Places as(b0&_&_&_&_&Sp&Cb&_&_&BoLo).
pose proof Loop as((rdata&rn&rcap&sdata&sn&scap&_&_&Rdy)&_).
pose proof(YaoC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rdy)as(_&_&(_&Slot)&_).
destruct Rdy as(_&h9&_&(_&_&_&_&_&_&_&_&(Hi&_)&_)&_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
exact(YhLW last bo raw stable Slot ltac:(lia)Rows). }
destruct Log as(data&m&cap&Log).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Log))))))))).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YcMI:covered_exit_facts_late 17.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Yf7))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U&P).
destruct(YcH _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)
by(intros p s r t A Q;exact(Ya5H 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(YiF2 input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End LedgerExit.
Module LedgerBody.
Import alist Base Classical words lemmas string finite_map extra option mlstring panLang panSem panProps Ast Qaa QN QT QU QaB QQ QXD Qat.
Import Qmo Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qik Parameters QaY QaC QaD4 ast Qad Qae QbY Qa0 Qah Qne QaEN Qaww QasQ Qbal Qex Qb3 Qiu QaP Qd3.
Import Qdf Qay QaH QM9 Qdx Qyy QNp Qi2 QbEQ EndLogs Qcy9.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
YP7 s hp out st pad front ->Ya s(strlit "logs")logs ->YaFJ s logs(YrF front out) ->
YmO s logs<=3145728 ->
Qdx.YbV s(Yh guestFn_logs_bloom)156000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=156000000000000000000-2000000).
assert(Q:Qdx.YbV s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yze;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(apply N.ltb_lt;vm_cast_no_check(eq_refl true)).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(apply N.ltb_lt;vm_cast_no_check(eq_refl true))ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YaFJ u logs(YrF front out)).
{ refine(YcI5 s u _ _ Data _);intros a(_&[Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:YmO u logs<=3145728).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_&(_&[Lo|Lo])&_);apply Keep;[left;exact Lo|right;lia]. }
unfold YmO,QbA.Y8 in Count|-*;rewrite Q;exact Count. }
apply YVM;intros n Nv p Pv i[= <-].
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc u _ _(n2w 8)Lu)(QbA.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc d _ _(n2w 0)Ld)(QbA.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yn6 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yn6 u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(YmO u logs)(YmO u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:YbY u st pad front)by(unfold YbY;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YmO;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yze Qavt.bloom_rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI Qavt.bloom_rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
End LedgerBody.
Module LedgerBloom.
Import QazS QaCV QaXl Q3d Q2c QYJ Qaf7 QLg Q7e QaqZ Qasn Qar9 Q0S QazP Qaxd QazO QaAW QaQa QaoG QasE QaqD QaCT.
Import QaB6 QaBc QZu QYS QUD Qahu QZl Q8z Q5X pan_commonProps QaZa QZC Qauw Q0y Qabu Qabl Q9H Q6y ReceiptHistoryCoveredTransfer Qacx Qadq Qabm.
Import QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Qapw.
Import Q6S Qai5 QavD QaOi QaOR QaPA QaDD QasD Qaid QarZ QRj Qaaa Qag2 Qar0 QWs QKM QNu Qye QOs Qyo QJp Qahh.
Import QWD QU8 QT5 QWq QKL QUF QSF QW5 QXs QPO Q3V Q0u QajM Qait QaGJ Q7y Qaj5 Qant Q92 Q6j QI5 QUG.
Import QqZ Qr6 QuY QQa Q9u QT6 QSx Qig Qaq0 QapP QTP Qaq1 QarA Qaqb QamB QalA QMR Lia QCA QagS Q1A Qafb.
Import Qaiu QaoH QNC QRA QXx Q1y Qat2 QSa Qaiv Qari Qako QaI2 QaKn QVe QhO QKU QNs QdF Qcq Qgy Qbc Qnw.
Import QLR QaP Qh3 Qi5 QiE Qls Qd0 Qjd extra option asm list ffi QKt Q0e QX3 Qn2 Qaz8 Qdc QfG Qyb lemmas.
Import Base Classical words finite_map string mlstring panSem panProps Ast SourceSemantics Qcw QQc QdP Ql7 QeS QRn Qch Qei QOM QOi QNy QSt.
Import Qtr QEY QOq QQh QaY QbN QWU QTt QU6 QXw Qbu Qa2 HostMemory QYn Qaq QDN QZD QDp QCT QIr QYd Qc2.
Import Qnu Q1Y Q0i ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QP5 Q1q QSb Q2F QPN Q2g Q2u QA9 Qzn Qd1 Qbe Qbw QKB QZ7 QDf alignment Q2Z.
Import Qs2 Q3l Qcx Qof QK9 QRz Qiu QG8 QWt Qxb alist Qd5 QMw panLang Qago Qauc Qtb Qafo Qab9 QaKU QCn QLL.
Import Qvq QKP Qa7y QabD QaUP Qasp QaKT QaAt Q6J QabR Qali Qt8 Qai6 Qab7 QaVH Qa2k QbdX Qa3t Qa2h Qahy QxB QRG.
Import QYf QxS Qahz Qaig QaFb QaHL QavF QaNH QaM Qah QeZ Qde Qdv ProtectedGlobal Qbz Qa8 Qae QbO Qef QdR QZ Qab.
Import Qam QcN QasI Qase Qad QcE QaC Qan QiB Qdf Qapi QaFt Qec Qfa QgF QaZo QawV QpX QiO Qdj Qa0 QtG.
Import QsT Q1K QqJ QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP Qat QaMx QaLA QaD3 Qb0 QN8 Qbk QaU Qbvk.
Import Qa84 Qjb QbV QOd Qax QcG Qd8 Qct QTe Qaf Qhn QAd Qa5 Qcz Qap QaZ Qao QU Qac QaYD Qau QdC.
Import Qaw Qbj Qji Qlg Qai QbK Qjw QQ QG QT QN QJ Qaj QcB QnM QkF QtE QeP Qb2 QzD QaTI QaMN.
Import QlP Qgi Qgl QO1 QhM QkJ QmQ QC8 QaN Qaa Qa3 QbSc QbR9 Qa7O QasQ Qbal Qb0B Qb0C Qb0D QaH Qay QdX7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdX8.
Theorem Ye3D input ctxt s0 k high b last e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YcFK start(high+1) ->
Ygw start ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YagU) ->
(forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YaNN start entry) ->
Yd6W start ->LedgerExit.YcrX start(high+1) ->
reached QG.entry_call start YaW b ->reached YaW b Ygg last ->
lreach Ygg last YB8 e ->high+1<=clock e ->
exists bo raw data m cap he,reached QG.entry_call start YB8 e /\Yo e he /\w2n he<=w2n Yy /\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\m<=3145728 /\YbbN e bo raw data m cap.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(YaH _ _ _ _(Yac _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Small&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)
as(z&Rz&Wz&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo&((V0&V8&V16)&Pos&Fit&Room&Lim)&Each).
assert(Hz:exists hz,Yo z hz).
{ destruct(Yb3c _ _ _ _ _ _ _ _ _ _ _ z Lz)as(?&?&?&?&?&?&h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(YgTA input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae&(he&He&_&Le)&Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(Yo8 bloom_binding Ygg last e YB8(w2n hl)bloom_binding_writers(proj1 Ml)Yd1B _(Yac _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_cast_no_check(eq_refl true). }
destruct Floor as(h1&H1&Lo&_);unfold Yo in He;rewrite He in H1;injection H1 as <-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_&(_&(_&(idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj&(B&_)&_)&_)&_)&_)&_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
exists bo,raw,data,m,cap,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)Ygg last YB8 e(proj1 Ml)ltac:(vm_cast_no_check(eq_refl true))(Yac _ _ _ _ Way)));exact BoL. }
assert(Big:w2n Yy+4096<dimword 64)by(apply N.ltb_lt;vm_cast_no_check(eq_refl true)).
destruct(Yb3c _ _ _ _ _ _ _ _ _ _ _ last Loop)as(d1&n1&k1&e1&m1&q1&B1).
destruct(Yb3c _ _ _ _ _ _ _ _ _ _ _ z Lz)as(d2&n2&k2&e2&m2&q2&B2).
assert(Same:d1=data /\k1=cap).
{ pose proof B1 as(h&_&_&_&((A0&_&A16)&_&_&P2&P3)&_).
rewrite V0 in A0;rewrite V16 in A16;split;[congruence|].
assert(X:n2w cap=(n2w k1:word 64))by congruence.
apply(f_equal w2n)in X;rewrite !w2n_n2w,!N.mod_small in X by lia;now symmetry. }
destruct Same as(->&->).
assert(Keep:forall b len a,Yu8 last bo b len ->YA b len a ->memory e a=memory last a).
{ intros b0 len a J W;refine(eq_trans(Area b0 len a _ W)(Kz b0 len a J W)).
exact(proj1(Yd4d _ _ _ _ _ _ _ _ _ _ _ last z Loop Step b0 len)J). }
assert(Raws:Yu8 last bo raw 24)by exact(proj2(Ys6 last _ _ _ _ _ _ _ _ _ raw 24 B1)(or_introl(conj eq_refl eq_refl))).
assert(Datas:Yu8 last bo data(8*cap))by exact(proj2(Ys6 last _ _ _ _ _ _ _ _ _ data(8*cap)B1)(or_intror(or_introl(conj eq_refl eq_refl)))).
assert(RawHi:w2n raw+24<=w2n Yy)by lia.
split;[exact Small|].
refine(YhLF last e bo raw data m cap hl he Hl He(conj Lo Le)_ _ _ Rows).
- destruct B1 as(_&_&(_&E1)&_);destruct B2 as(_&_&(_&E2)&_).
refine(eq_trans _(eq_trans E2(eq_sym E1))).
assert(BoH:w2n bo+88<=w2n Yy)by(pose proof(proj1(YdFa start bo arr pl rows n bs c raw stable rcs last hl Loop Hl raw 24 Raws));lia).
apply Rec;rewrite Yq by lia;lia.
- intros q Q;apply(Keep raw 24 _ Raws);unfold YA;rewrite Yq by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia.
- intros i I;apply(Keep data(8*cap)_ Datas);unfold YA;rewrite Yq by lia;lia.
Qed.
Definition bloom_price:N:=156000000000000000000.
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI YyD+bloom_price.
Lemma call_quote:Qb6.normal_quote_using(fun _ _=>None)bloom_only YyD=Some bloom_call_price.
Proof. vm_cast_no_check(eq_refl(Some bloom_call_price)). Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qdx.YbV s YyD bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YbcU(at_call s)YCB _(fun _ _=>None)bloom_only _ YyD bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(->&->)|(ls&rt&En&->)]Step.
+ right;unfold YyD,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+ exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(false=true)in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as <-|discriminate Q].
destruct V as[(->&->)|(ls&rt&En&->)].
+ exfalso.
pose proof(no_bloom_body f ps YyD sh D)as X;change(true=false)in X;discriminate X.
+ exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_cast_no_check(eq_refl true)|exact I].
Qed.
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start YB8 e ->reached QG.entry_call start YyD s ->
Yo e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->YbbN e bo raw data m cap ->m<=3145728 ->
lreach YB8 e YyD s ->Qdx.YbV s YyD bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows Small R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdOX start s YyD M Base ltac:(vm_cast_no_check(eq_refl true))As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z&(vs&Args&Look&_)&Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Me),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit&->&Mem&Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as <-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in * end.
assert(Sb:s=b).
{ destruct(Qd9.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(Qd9.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qcr.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);change(false=true)in Y;discriminate Y. }
rewrite Sb in *;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e |+(strlit "heap_ptr",ValWord(Yaa he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h&_&X&_);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs&Vals&Look&_).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as <-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qdx.YbV ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yaa he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yaa he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YP7 entry(Yaa he(n2w 256))he Yc3 Yc2 YF).
{ unfold YP7;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_cast_no_check(eq_refl true). }
destruct(YedC e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(LedgerBody.priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
exact Small.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YlS d s0 k ->LedgerExit.YcrX(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjj YyD bloom_call_price.
Proof.
intros Two Exits;refine(YcjK d _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ YaIa(YaI _ _ Yf7 Exits)))).
intros input ctxt s0 k(D&(Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout)&(Meter&_)&Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(Ycfp input ctxt s0 k D Sites Entries)as Inputs.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U&P).
destruct(YcH QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside)&_);destruct(Inside(N.le_0_l _))as((Seeds&_)&_).
destruct(YedP start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ya5H d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaH _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Ye3D input ctxt s0 k 1 b last e D U1 P1 Seeds(Yde3 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>YdEc start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Small Rest r t j E Ok W).
Qed.
Theorem covered:Yjj YyD bloom_call_price.
Proof. exact(covered_bloom_call_late 17 ltac:(lia)(LedgerExit.YcMI QhM.Ydh QkJ.Yf7)). Qed.
End LedgerBloom.
Module TightMarks.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps SourceSemantics Ast Qdx Qa5 QhQ QU QaH QdG.
Import Qay Qdt QT QN QQ Qb3 Qiz Qi2 QtJ Qa0 Qyy QNP QNp Qo9 Qaq2 Qb6 Qaxk Qdn Qb0 Qxn Qu1 QJ.
Import QUn QBx QhZ Qgi Qgl Qqf QLz QaUV Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU Qa84 Qa7O Qbvz Qh4 Qb0 Qaa QcSh QcA5 Qcfi QcSi.
Definition others(p:prog 64):option N:=if YCB p then Some LedgerBloom.bloom_call_price else if YaFN p then Some YbHF else None.
Definition wd_site(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Global _;panLang.Load _ _;Var Local _]=>bool_decide(f=EndIndexed.build)
|_=>false end.
Definition tx_site(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Local _;Var Local n;Var Local _]=>bool_decide(f=EndIndexed.build /\ n=strlit "ntx")
|_=>false end.
Lemma withdrawals:YeS wd_site QG.entry_call=[EndWD.call].
Proof. vm_cast_no_check(eq_refl [EndWD.call]). Qed.
Definition pair:=[EndIndexed.site(strlit "txs")(strlit "txroot");EndIndexed.site(strlit "rcs")(strlit "rroot")].
Lemma transactions:YeS tx_site QG.entry_call=pair.
Proof. vm_cast_no_check(eq_refl pair). Qed.
Definition YbX9(p:prog 64):option N:=if wd_site p then Some(YI p+EndWD.price)else
 if tx_site p then Some(YI p+EndIndexed.price)else others p.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->EndIndexed.both base ->Ycj QG.entry_call base EndWD.call(YI EndWD.call+EndWD.price) ->Ycj root start Y41 YbHF ->Ycj root start YyD LedgerBloom.bloom_call_price ->
Yafd root start cost ->forall p n,
region_quote YbX9 silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Both WD Hash Bloom Calls p0 n0 Quote.
refine(Yabo YbX9 silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YbX9 in Q.
destruct(wd_site q)eqn:D.
{ injection Q as <-;pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 wd_site _ _ _ _(proj1 M)Site D)as Is;change(List.In q(YeS wd_site QG.entry_call))in Is;rewrite withdrawals in Is;destruct Is as[<-|[]].
exact(WD s r t k Site Ms E Ok W). }
destruct(tx_site q)eqn:T.
{ injection Q as <-;pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 tx_site _ _ _ _(proj1 M)Site T)as Is;change(List.In q(YeS tx_site QG.entry_call))in Is;rewrite transactions in Is;unfold pair in Is;destruct Is as[<-|[<-|[]]];exact(Both _ _ s r t k Site Ms E Ok W). }
unfold others in Q;destruct(YCB q)eqn:Mk.
2:{ destruct(YaFN q)eqn:Hq;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YaFN _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeS YaFN QG.entry_call))in Is;rewrite YhLt in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as <-.
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End TightMarks.
Module TightEnd.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps SourceSemantics Ast Qdx Qa5 QhQ QU QaH QdG.
Import Qay Qdt QT QN QQ Qb3 Qiz Qi2 QtJ Qa0 Qyy QNP QNp Qo9 Qaq2 Qb6 Qaxk Qdn Qb0 Qxn Qu1 QJ.
Import QUn QBx QhZ Qgi Qgl Qqf QLz QaUV Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU Qa84 Qa7O Qbvz QbVO Qb7H Qaa Qh4 QiJ QdXX QcA5 TightMarks.
Definition base_fixed:N:=156000107300782718191.
Definition YbGJ:N:=Eval vm_compute in base_fixed+2*EndIndexed.price+EndWD.price.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root"].
Lemma YiKx:marked_open YbX9(fun _ _=>None)known_symbol YO8=Some(YbGJ,final_sites).
Proof. vm_cast_no_check(eq_refl(Some(YbGJ,final_sites))). Qed.
Theorem Yetm cost:region_quote YbX9 silent(known_env cost)YO8=Some(open_value cost(YbGJ,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ YiKx).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply Yaew].
Qed.
Definition end_rate_floor:=TightStateRoot.Yc67.
Definition end_allowance c:=open_value(YdRA c (c Yffz) TightStateRoot.root_base)(YbGJ,final_sites).
Lemma YlqW c n m:open_value(YdRA c n m)(YbGJ,final_sites)=
YbGJ+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+0))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Both:EndIndexed.both start.
Hypothesis Hash:Ycj root start Qcfi.Y41 QcSi.YbHF.
Hypothesis Bloom:Ycj root start YyD LedgerBloom.bloom_call_price.
Hypothesis Calls:Yafd root start c.
Hypothesis WD:Ycj root start EndWD.call(YI EndWD.call+EndWD.price).
Hypothesis Z:forall s,reached root start YO8 s->mapped s->has_heap s->Ycj YO8 s(Yh guestFn_compute_state_root)(TightStateRoot.Yb9J s).
Definition local_fee s:=YdRA c (c Yffz) (TightStateRoot.Yb9J s).
Lemma priced_calls s:reached root start YO8 s ->mapped s ->has_heap s ->Yafd YO8 s(local_fee s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold local_fee,YdRA.
destruct(bool_decide(f=Yffz))eqn:H.
- apply bool_decide_spec in H;subst f;exact(YcWA start s Site _ _(Calls _ _ _ _ In Decl)).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+ apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by
(vm_cast_no_check(eq_refl(Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One))))).
rewrite D in Decl;injection Decl as _ <- _;exact(Z s Site Map Heap).
+ exact(YcWA start s Site _ _(Calls _ _ _ _ In Decl)).
Qed.
Theorem finish_paid C:end_rate_floor<=C ->Qco6.finish_paid C root start YO8(end_allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(TightMarks.priced_local start YO8 s(local_fee s)At M Both WD(YcWA start s At _ _ Hash)(YcWA start s At _ _ Bloom)
 (priced_calls s At Map H)_ _(Yetm(local_fee s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold end_rate_floor in Big;unfold end_allowance,local_fee;rewrite !YlqW;unfold TightStateRoot.Yb9J.
pose proof(N.mul_le_mono_r _ _ (room s) Big);lia.
Qed.
End EndPrice.
Theorem covered_finish C:end_rate_floor<=C ->
 covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
 forall c,Yafd QG.entry_call start c ->
 Qco6.finish_paid C QG.entry_call start YO8(end_allowance c)).
Proof.
intro Big.
refine(Yb9 _ _ _(YaI _ _ QhM.Ydh(YaI _ _
 (QdX2.YicF 17 ltac:(lia)(Qb6F.YcMI QhM.Ydh QkJ.Yf7))
 (YaI _ _ LedgerBloom.covered(YaI _ _ EndWD.covered (YaI _ _ TightStateRoot.state_root_low EndIndexed.covered)))))).
intros input ctxt s0 k(Facts&Hash&Bloom&WD&RootPrice&Both)start c Calls.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(finish_paid start c M Both Hash Bloom Calls WD RootPrice C Big).
Qed.
Definition fixed_intercept:=Eval vm_compute in
 YbGJ+TightStateRoot.root_base.
Lemma intercept_expansion:fixed_intercept=
 184962529302141078596+TightStateRoot.Ybzx+3*EndDigest.price+3948721*Qb7E.set_price.
Proof. vm_cast_no_check(eq_refl fixed_intercept). Qed.
Lemma allowance_split c:end_allowance c=fixed_intercept+
 (c(strlit "build_block_access_list_rlp")+c(strlit "validate_block_access_list_gas_limit")).
Proof.
assert(F:fixed_intercept=YbGJ+TightStateRoot.root_base)by(vm_cast_no_check(eq_refl fixed_intercept)).
unfold end_allowance;rewrite YlqW,F;lia.
Qed.
End TightEnd.
